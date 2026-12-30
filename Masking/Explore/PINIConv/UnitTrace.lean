/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DepthTree

/-!
# Depth certificates with unit gate weights

Use the identifier environment of the nonlinear calculation. Each emitted line
now increases the maximum depth of its arguments by one.
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Cslib.Circuits
open Depth (Env)

variable {k N a b d : ℕ} {α β : Type} {e : Env k N}

/-- A prefix of an accepted unit depth trace. -/
structure Good (e : Env k N) (s : Word.State k N) : Prop where
  /-- The builder accepts the prefix. -/
  ok : s.ok = true
  /-- The random inputs fit. -/
  room : e.base + s.nextRand ≤ N
  /-- Each identifier has its depth in the program. -/
  trace : ∀ w, e.v (Wire.toId w) = s.program.trace (depthInterpretation (fun _ => 1))
    (fun i => e.v i.val) w

/-- A fragment preserves the trace of earlier identifiers. -/
class Back (f : BuildM (wordSignature k) N α) : Prop where
  /-- Restrict the trace to the earlier program. -/
  old : ∀ (e : Env k N) s, Good e (f s).2 → Good e s

variable {f : BuildM (wordSignature k) N α} {p q : α → Prop}

/-- A pure result preserves the prefix. -/
instance (x : α) : Back (pure x : BuildM (wordSignature k) N α) := ⟨fun _ _ h => h⟩

/-- Restrict a composed trace through both actions. -/
instance {g : α → BuildM (wordSignature k) N β} [Back f] [∀ x, Back (g x)] :
    Back (f >>= g) :=
  ⟨fun e s h => Back.old (f := f) e s (Back.old (f := g (f s).1) e _ h)⟩

/-- Restrict through a list of independent actions. -/
instance (g : α → BuildM (wordSignature k) N β) [∀ x, Back (g x)] (l : List α) :
    Back (l.mapM g) := by
  induction l with
  | nil => rw [List.mapM_nil]; infer_instance
  | cons a l ih => rw [List.mapM_cons]; infer_instance

/-- Restrict through a left fold of dependent actions. -/
instance (g : β → α → BuildM (wordSignature k) N β) [∀ x y, Back (g x y)] (l : List α)
    (x : β) : Back (l.foldlM g x) := by
  induction l generalizing x with
  | nil => rw [List.foldlM_nil]; infer_instance
  | cons a l ih => rw [List.foldlM_cons]; infer_instance

/-- The prefix before one random read uses a shorter tape. -/
instance (base : ℕ) : Back (freshRand (σ := wordSignature k) (inputCount := N) base) :=
  ⟨fun _ _ h => ⟨h.ok, le_trans (Nat.le_succ _) h.room, h.trace⟩⟩

/-- A block of random reads leaves the program unchanged. -/
instance (base m : ℕ) : Back (freshRands (σ := wordSignature k) (inputCount := N) base m) :=
  ⟨fun _ _ h => ⟨h.ok, le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) h.room,
    h.trace⟩⟩

/-- A successful lookup preserves the prefix. -/
instance (xs : List WireId) (i : ℕ) :
    Back (getWire (σ := wordSignature k) (inputCount := N) xs i) := by
  constructor
  intro e s h
  unfold getWire at h
  split at h
  · exact h
  · exact Bool.false_ne_true h.ok |>.elim

private theorem old_line (e : Env k N) (s : Word.State k N) (l : Line (wordSignature k) N s.size)
    (h : Good e ⟨s.size + 1, s.program.gate l, s.ok, s.nextRand⟩) : Good e s := by
  refine ⟨h.ok, h.room, fun w => ?_⟩
  have hw := h.trace w.castSucc
  change e.v (Wire.toId w.castSucc) = (s.program.gate l).trace _ _ w.castSucc at hw
  rw [Program.trace_gate_castSucc] at hw
  rwa [show Wire.toId w = Wire.toId w.castSucc by cases w <;> rfl]

/-- Remove one emitted gate from a valid trace. -/
instance (op : WordOp k) (args : List WireId) :
    Back (emitL (σ := wordSignature k) (inputCount := N) op args) := by
  constructor
  intro e s h
  unfold emitL at h
  split at h
  · unfold emit at h
    split at h
    · exact old_line _ s _ h
    · exact Bool.false_ne_true h.ok |>.elim
  · exact Bool.false_ne_true h.ok |>.elim

/-- Restrict through one XOR gate. -/
instance (x y : WireId) : Back (Word.xor (k := k) (inputCount := N) x y) := by
  unfold Word.xor; infer_instance

/-- Restrict through one AND gate. -/
instance (x y : WireId) : Back (Word.and (k := k) (inputCount := N) x y) := by
  unfold Word.and; infer_instance

/-- Restrict through a subtraction. -/
instance (x y : WireId) : Back (Word.sub (k := k) (inputCount := N) x y) := by
  unfold Word.sub; infer_instance

/-- Restrict through one shift. -/
instance (x y : WireId) : Back (Word.shl (k := k) (inputCount := N) x y) := by
  unfold Word.shl; infer_instance

/-- Restrict through a constant gate. -/
instance (x : BitVec k) : Back (Word.const (inputCount := N) x) := by
  unfold Word.const; infer_instance

/-- All emitted gates are below the given bound and the output satisfies the predicate. -/
def Check (e : Env k N) (d : ℕ) (f : BuildM (wordSignature k) N α) (p : α → Prop) : Prop :=
  ∀ s, Good e (f s).2 → Good e s ∧ s.size ≤ (f s).2.size ∧
    (∀ i, N + s.size ≤ i → i < N + (f s).2.size → e.v i ≤ d) ∧ p (f s).1

/-- Return an existing value. -/
theorem ret {x : α} (h : p x) : Check e d (pure x) p :=
  fun _ hs => ⟨hs, le_rfl, fun _ h l => absurd h (not_le_of_gt l), h⟩

/-- Compose two checks. -/
theorem Check.bind {g : α → BuildM (wordSignature k) N β} {u : β → Prop}
    [∀ x, Back (g x)] (h : Check e d f p) (l : ∀ x, p x → Check e d (g x) u) :
    Check e d (f >>= g) u := by
  intro s hg
  obtain ⟨hs, a, b, c⟩ := h s (Back.old (f := g (f s).1) e (f s).2 hg)
  obtain ⟨_, i, j, k⟩ := l _ c (f s).2 hg
  refine ⟨hs, a.trans i, fun w hw hw' => ?_, k⟩
  rcases lt_or_ge w (N + (f s).2.size) with h | h
  · exact b w hw h
  exact j w h hw'

/-- Weaken the postcondition. -/
theorem Check.post (h : Check e d f p) (l : ∀ x, p x → q x) : Check e d f q := by
  intro s hg
  obtain ⟨a, b, c, i⟩ := h s hg
  exact ⟨a, b, c, l _ i⟩

/-- Increase the common upper bound. -/
theorem Check.raise (h : Check e a f p) (l : a ≤ b) : Check e b f p := by
  intro s hg
  obtain ⟨u, v, w, z⟩ := h s hg
  exact ⟨u, v, fun i h₁ h₂ => (w i h₁ h₂).trans l, z⟩

private theorem line (e : Env k N) (op : WordOp k) (l : List WireId)
    (hl : l.length = (wordSignature k).Arity op)
    (h : depthInterpretation (σ := wordSignature k) (fun _ => 1) op
      (fun i => e.v (l.getD i.val 0)) = a) (ha : a ≤ d) :
    Check e d (emitL op l) (fun w => e.v w = a) := by
  intro s hg
  have hs := Back.old (f := emitL op l) e s hg
  simp only [emitL, hl, ↓reduceIte] at hg ⊢
  let args := fun i : Fin ((wordSignature k).Arity op) => l.getD i.val 0
  have hv : ∀ i, (resolve N s.size (args i)).isSome := by
    by_contra he
    change Good e (emit op args s).2 at hg
    rw [emit, dite_eq_right he] at hg
    exact Bool.false_ne_true hg.ok
  choose w hw using fun i => Option.isSome_iff_exists.mp (hv i)
  obtain ⟨v, hv', eq⟩ := emit_trace_new (depthInterpretation (fun _ => 1)) op args s
    (fun i => e.v i.val) w hw
  have eq' : (fun i => s.program.trace (depthInterpretation (fun _ => 1))
      (fun j => e.v j.val) (w i)) = fun i => e.v (args i) := by
    funext i
    rw [← hs.trace, toId_of_resolve (hw i)]
  rw [eq', ← hg.trace, toId_of_resolve hv'] at eq
  have last := eq.trans h
  obtain ⟨sz, _, wid⟩ := emit_size_of_wellFormed op args s
    (fun i => (resolve_isSome_iff _ _ _).mp (hv i))
  refine ⟨hs, sz.ge.trans' (Nat.le_succ _), fun i hi hj => ?_, last⟩
  change i < N + (emit op args s).2.size at hj
  rw [sz] at hj
  rw [show i = (emit op args s).1 by rw [wid]; omega, last]
  exact ha

/-- A binary XOR costs one stage. -/
theorem xor (e : Env k N) (x y : WireId) (hd : max (e.v x) (e.v y) + 1 ≤ d) :
    Check e d (Word.xor x y) (fun z => e.v z = max (e.v x) (e.v y) + 1) :=
  line e .xor [x,y] rfl (by change max (max 0 (e.v x)) (e.v y) + 1 = _; simp) hd

/-- A binary AND costs one stage. -/
theorem and (e : Env k N) (x y : WireId) (hd : max (e.v x) (e.v y) + 1 ≤ d) :
    Check e d (Word.and x y) (fun z => e.v z = max (e.v x) (e.v y) + 1) :=
  line e .and [x,y] rfl (by change max (max 0 (e.v x)) (e.v y) + 1 = _; simp) hd

/-- A shift costs one stage. -/
theorem shl (e : Env k N) (x m : ℕ) (hd : e.v x + 1 ≤ d) :
    Check e d (Word.shl x m) (fun z => e.v z = e.v x + 1) :=
  line e (.shl m) [x] rfl (by change max 0 (e.v x) + 1 = _; simp) hd

/-- Mask negation includes the constant zero and the subtraction. -/
theorem neg {x y : WireId} (hx : e.v x = 1) (hy : e.v y = 0) (hd : 2 ≤ d) :
    Check e d (Word.sub x y) (fun z => e.v z = 2) :=
  line e .sub [x,y] rfl (by
    change max (max 0 (e.v x)) (e.v y) + 1 = 2
    rw [hx,hy]; decide) hd

/-- A constant has depth one. -/
theorem const (e : Env k N) (x : BitVec k) (hd : 1 ≤ d) :
    Check e d (Word.const x) (fun z => e.v z = 1) :=
  line e (.const x) [] rfl rfl hd

/-- A random input has depth zero. -/
theorem fresh (e : Env k N) :
    Check e d (freshRand e.base) (fun z => e.v z = 0) :=
  fun s h => ⟨Back.old e s h, le_rfl, fun _ l u => absurd l (not_le_of_gt u),
    e.rand _ (Nat.le_add_right _ _) h.room⟩

/-- Read one valid list entry. -/
theorem get (e : Env k N) (xs : List WireId) (i : ℕ) (hi : i < xs.length) :
    Check e d (getWire xs i) (fun x => x = xs[i]) := by
  have h : (getWire xs i : BuildM (wordSignature k) N _) = pure xs[i] := by
    funext s; simp [getWire, hi]; rfl
  rw [h]
  exact ret rfl

end Masking.PINIConv.UnitDepth
