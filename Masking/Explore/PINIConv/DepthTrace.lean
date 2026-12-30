/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.ExactDepth
public import Masking.Explore.PINIConv.DirectPrice

/-!
# Certificates for nonlinear depth

Fix the depths of all identifiers in a completed program. Check each
fragment backwards from its accepted final state. A certificate bounds
every new gate and records a property of the returned identifiers.
-/

@[expose] public section

namespace Masking.PINIConv.Depth

open Cslib.Circuits

variable {k N n m d a b : ℕ} {α β : Type}

/-- Wire depths and the start of the random inputs. -/
structure Env (k N : ℕ) where
  /-- Depth of an identifier in the surrounding program. -/
  v : WireId → ℕ
  /-- First random input. -/
  base : ℕ
  /-- Fresh random inputs have zero depth. -/
  rand : ∀ i, base ≤ i → i < N → v i = 0

variable {e : Env k N}

/-- An accepted prefix with the same wire depths as the full program. -/
structure Good (e : Env k N) (s : Word.State k N) : Prop where
  /-- The builder accepts this prefix. -/
  ok : s.ok = true
  /-- The tape fits. -/
  room : e.base + s.nextRand ≤ N
  /-- Wire labels compute the CSLib depth interpretation. -/
  trace : ∀ w, e.v (Wire.toId w) = s.program.trace (depthInterpretation nonlinearCost)
    (fun i => e.v i.val) w

/-- A bound on the gates of the fragment and a property of its result. -/
def Check (e : Env k N) (d : ℕ) (f : BuildM (wordSignature k) N α) (p : α → Prop) : Prop :=
  ∀ s, Good e (f s).2 → Good e s ∧ s.size ≤ (f s).2.size ∧
    (∀ i, N + s.size ≤ i → i < N + (f s).2.size → e.v i ≤ d) ∧ p (f s).1

variable {f : BuildM (wordSignature k) N α} {p q : α → Prop}

/-- Return an existing identifier or list. -/
theorem ret {x : α} (h : p x) : Check e d (pure x) p :=
  fun _ hs => ⟨hs, le_rfl, fun _ h l => absurd h (not_le_of_gt l), h⟩

/-- Accepted suffixes preserve the depth table of their prefix. -/
class Back (f : BuildM (wordSignature k) N α) : Prop where
  /-- Read the trace before the fragment. -/
  old : ∀ (e : Env k N) s, Good e (f s).2 → Good e s

instance (x : α) : Back (pure x : BuildM (wordSignature k) N α) := ⟨fun _ _ h => h⟩

instance {g : α → BuildM (wordSignature k) N β} [Back f] [∀ x, Back (g x)] :
    Back (f >>= g) :=
  ⟨fun e s h => Back.old (f := f) e s (Back.old (f := g (f s).1) e _ h)⟩

instance (g : α → BuildM (wordSignature k) N β) [∀ x, Back (g x)] (l : List α) :
    Back (l.mapM g) := by
  induction l with
  | nil => rw [List.mapM_nil]; infer_instance
  | cons a l ih => rw [List.mapM_cons]; infer_instance

instance (g : β → α → BuildM (wordSignature k) N β) [∀ x y, Back (g x y)] (l : List α)
    (x : β) : Back (l.foldlM g x) := by
  induction l generalizing x with
  | nil => rw [List.foldlM_nil]; infer_instance
  | cons a l ih => rw [List.foldlM_cons]; infer_instance

instance (base : ℕ) : Back (freshRand (σ := wordSignature k) (inputCount := N) base) :=
  ⟨fun _ _ h => ⟨h.ok, le_trans (Nat.le_succ _) h.room, h.trace⟩⟩

instance (base m : ℕ) : Back (freshRands (σ := wordSignature k) (inputCount := N) base m) :=
  ⟨fun _ _ h => ⟨h.ok, le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) h.room,
    h.trace⟩⟩

instance (xs : List WireId) (i : ℕ) :
    Back (getWire (σ := wordSignature k) (inputCount := N) xs i) := by
  constructor
  intro e s h
  unfold getWire at h
  split at h
  · exact h
  · exact Bool.false_ne_true h.ok |>.elim

private theorem gate_old (e : Env k N) (s : Word.State k N) (l : Line (wordSignature k) N s.size)
    (h : Good e ⟨s.size + 1, s.program.gate l, s.ok, s.nextRand⟩) : Good e s := by
  refine ⟨h.ok, h.room, fun w => ?_⟩
  have hw := h.trace w.castSucc
  change e.v (Wire.toId w.castSucc) = (s.program.gate l).trace _ _ w.castSucc at hw
  rw [Program.trace_gate_castSucc] at hw
  rwa [show Wire.toId w = Wire.toId w.castSucc by cases w <;> rfl]

instance (op : WordOp k) (args : List WireId) :
    Back (emitL (σ := wordSignature k) (inputCount := N) op args) := by
  constructor
  intro e s h
  unfold emitL at h
  split at h
  · unfold emit at h
    split at h
    · exact gate_old _ s _ h
    · exact Bool.false_ne_true h.ok |>.elim
  · exact Bool.false_ne_true h.ok |>.elim

instance (x y : WireId) : Back (Word.xor (k := k) (inputCount := N) x y) := by
  unfold Word.xor; infer_instance
instance (x y : WireId) : Back (Word.and (k := k) (inputCount := N) x y) := by
  unfold Word.and; infer_instance
instance (x y : WireId) : Back (Word.sub (k := k) (inputCount := N) x y) := by
  unfold Word.sub; infer_instance
instance (x y : WireId) : Back (Word.shl (k := k) (inputCount := N) x y) := by
  unfold Word.shl; infer_instance
instance (x : BitVec k) : Back (Word.const (inputCount := N) x) := by
  unfold Word.const; infer_instance

/-- Compose bounds for consecutive fragments. -/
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

/-- Change the result property. -/
theorem Check.post (h : Check e d f p) (l : ∀ x, p x → q x) : Check e d f q := by
  intro s hg
  obtain ⟨a, b, c, i⟩ := h s hg
  exact ⟨a, b, c, l _ i⟩

/-- Increase the ambient bound. -/
theorem Check.raise (h : Check e a f p) (l : a ≤ b) : Check e b f p := by
  intro s hg
  obtain ⟨u, v, w, z⟩ := h s hg
  exact ⟨u, v, fun i h₁ h₂ => (w i h₁ h₂).trans l, z⟩

private theorem emit_depth (e : Env k N) (op : WordOp k) (l : List WireId)
    (hl : l.length = (wordSignature k).Arity op)
    (h : depthInterpretation (σ := wordSignature k) nonlinearCost op
      (fun i => e.v (l.getD i.val 0)) = a) (ha : a ≤ d) :
    Check e d (emitL op l) (fun w => e.v w = a) := by
  intro s hg
  have hs := Back.old (f := emitL op l) e s hg
  let args := fun i : Fin ((wordSignature k).Arity op) => l.getD i.val 0
  change Good e (emitL op l s).2 at hg
  simp only [emitL, hl, ↓reduceIte] at hg ⊢
  have hv : ∀ i, (resolve N s.size (args i)).isSome := by
    by_contra he
    change Good e (emit op args s).2 at hg
    rw [emit, dite_eq_right he] at hg
    exact Bool.false_ne_true hg.ok
  choose w hw using fun i => Option.isSome_iff_exists.mp (hv i)
  obtain ⟨v, hv', eq⟩ := emit_trace_new (depthInterpretation nonlinearCost) op args s
    (fun i => e.v i.val) w hw
  have eq' : (fun i => s.program.trace (depthInterpretation nonlinearCost)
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

/-- Bitwise XOR takes the larger depth. -/
theorem xor (e : Env k N) (x y : WireId) (hd : max (e.v x) (e.v y) ≤ d) :
    Check e d (Word.xor x y) (fun z => e.v z = max (e.v x) (e.v y)) :=
  emit_depth e .xor [x,y] rfl (by
    change max (max 0 (e.v x)) (e.v y) + 0 = _
    simp) hd

/-- Bitwise AND increases the larger depth by one. -/
theorem and (e : Env k N) (x y : WireId) (hd : max (e.v x) (e.v y) + 1 ≤ d) :
    Check e d (Word.and x y) (fun z => e.v z = max (e.v x) (e.v y) + 1) :=
  emit_depth e .and [x,y] rfl (by
    change max (max 0 (e.v x)) (e.v y) + 1 = _
    simp) hd

/-- A shift preserves the depth. -/
theorem shl (e : Env k N) (x m : ℕ) (hd : e.v x ≤ d) :
    Check e d (Word.shl x m) (fun z => e.v z = e.v x) :=
  emit_depth e (.shl m) [x] rfl (by change max 0 (e.v x) + 0 = _; simp) hd

/-- Subtracting one input of depth zero from another costs one. -/
theorem sub {x y : WireId} (hx : e.v x = 0) (hy : e.v y = 0) (hd : 1 ≤ d) :
    Check e d (Word.sub x y) (fun z => e.v z = 1) :=
  emit_depth e .sub [x,y] rfl (by
    change max (max 0 (e.v x)) (e.v y) + 1 = _
    simp [hx,hy]) hd

/-- A constant has depth zero. -/
theorem const (e : Env k N) (x : BitVec k) :
    Check e d (Word.const x) (fun z => e.v z = 0) :=
  emit_depth e (.const x) [] rfl rfl (Nat.zero_le _)

/-- Fresh input ports have depth zero. -/
theorem fresh (e : Env k N) :
    Check e d (freshRand e.base) (fun z => e.v z = 0) :=
  fun s h => ⟨Back.old e s h, le_rfl, fun _ l u => absurd l (not_le_of_gt u),
    e.rand _ (Nat.le_add_right _ _) h.room⟩

end Masking.PINIConv.Depth
