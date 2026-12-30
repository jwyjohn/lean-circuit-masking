/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitTree

/-!
# Equality at fixed values of operands and fresh words

Two evaluations may differ on unrelated wires of the earlier program.
The checks below prove equality on all newly computed wires.
-/

@[expose] public section

namespace Masking.PINIConv.Fixed

open Cslib.Circuits Word BCZ
open UnitDepth (Back)

variable {k N base : ℕ} {α β : Type} {x y : Words N k} {s t u : Word.State k N}

/-- A valid wire with the same value in two evaluations. -/
def EqAt (x y : Words N k) (s : Word.State k N) (i : WireId) :=
  i < N+s.size ∧ valAt s x i = valAt s y i

/-- The two evaluations agree on each wire of the list. -/
def Equal (x y : Words N k) (s : Word.State k N) (xs : List WireId) :=
  ∀ i ∈ xs, EqAt x y s i

/-- A builder step with equal values at all new gates. -/
structure Pass (x y : Words N k) (s t : Word.State k N) : Prop where
  /-- Extension of the old program. -/
  step : ∃ g r d, Step s t g r d
  /-- All gates in this extension agree. -/
  gates : ∀ i, N+s.size ≤ i → i < N+t.size → valAt t x i = valAt t y i

/-- The empty extension. -/
theorem refl (s : Word.State k N) : Pass x y s s :=
  ⟨⟨_,_,_,Step.refl _⟩,fun _ l h => (not_lt_of_ge l h).elim⟩

/-- Earlier equalities remain true. -/
theorem Pass.keep (h : Pass x y s t) {i} (hi : EqAt x y s i) : EqAt x y t i := by
  obtain ⟨_,_,_,p⟩ := h.step
  exact ⟨p.valid hi.1,(p.old x i hi.1).trans (hi.2.trans (p.old y i hi.1).symm)⟩

/-- Preserve a list of equalities. -/
theorem Pass.list (h : Pass x y s t) {xs} (hx : Equal x y s xs) : Equal x y t xs :=
  fun i hi => h.keep (hx i hi)

/-- Join two consecutive extensions. -/
theorem Pass.trans (h : Pass x y s t) (l : Pass x y t u) : Pass x y s u := by
  obtain ⟨_,_,_,p⟩ := h.step
  obtain ⟨_,_,_,q⟩ := l.step
  refine ⟨⟨_,_,_,p.trans q⟩,fun i lo hi => ?_⟩
  rcases lt_or_ge i (N+t.size) with a|a
  · exact (l.keep ⟨a,h.gates i lo a⟩).2
  exact l.gates i a hi

/-- The random inputs of this fragment agree. -/
def Tail (base : ℕ) (x y : Words N k) (s t : Word.State k N) :=
  ∀ i : Fin N, base+s.nextRand ≤ i.val → i.val < base+t.nextRand → x i = y i

variable {f : BuildM (wordSignature k) N α} {p : Word.State k N → α → Prop}

/-- A successful run with an equal fresh tape computes equal wires. -/
def Check (base : ℕ) (x y : Words N k) (s : Word.State k N)
    (f : BuildM (wordSignature k) N α) (p : Word.State k N → α → Prop) :=
  (f s).2.ok = true → base+(f s).2.nextRand ≤ N → Tail base x y s (f s).2 →
    Pass x y s (f s).2 ∧ p (f s).2 (f s).1

/-- Successful suffixes have accepted prefixes. -/
theorem before (f : BuildM (wordSignature k) N α) [Back f] (s : Word.State k N)
    (h : (f s).2.ok = true) (b : base+(f s).2.nextRand ≤ N) :
    s.ok = true ∧ base+s.nextRand ≤ N := by
  let t := (f s).2
  let v := fun i => (resolve N t.size i).elim 0
    (t.program.trace (depthInterpretation (fun _ => 1)) (fun _ => 0))
  have z (i : Fin N) : v i.val = 0 := by
    unfold v
    rw [show resolve N t.size i.val = some (.input i) from resolve_toId (.input i)]
    rfl
  let e : Depth.Env k N := ⟨v,base,fun i _ hi => z ⟨i,hi⟩⟩
  have g : UnitDepth.Good e t := by
    refine ⟨h,b,fun w => ?_⟩
    change v (Wire.toId w) = t.program.trace _ (fun i => v i.val) w
    rw [funext z]
    unfold v
    rw [resolve_toId]
    rfl
  have a := Back.old (f := f) e s g
  exact ⟨a.ok,a.room⟩

/-- Check a return value. -/
theorem ret {a : α} (h : p s a) : Check base x y s (pure a) p :=
  fun _ _ _ => ⟨refl _,h⟩

/-- Check consecutive computations in program order. -/
theorem Check.bind {g : α → BuildM (wordSignature k) N β} [∀ a, Back (g a)]
    {q : Word.State k N → β → Prop} (h : Check base x y s f p)
    (l : ∀ a t, Pass x y s t → p t a → Check base x y t (g a) q) :
    Check base x y s (f >>= g) q := by
  intro ok room tail
  let t := (f s).2
  let u := (g (f s).1 t).2
  change base+u.nextRand ≤ N at room
  change Tail base x y s u at tail
  have v := before (g (f s).1) t (base := N-u.nextRand) ok (by
    change N-u.nextRand+u.nextRand ≤ N
    omega)
  have le : t.nextRand ≤ u.nextRand := by omega
  obtain ⟨ok',room'⟩ := before (g (f s).1) (f s).2 ok room
  obtain ⟨v,r⟩ := h ok' room' (fun i hi hu =>
    tail i hi (hu.trans_le (Nat.add_le_add_left le _)))
  obtain ⟨_,_,_,p⟩ := v.step
  obtain ⟨w,u⟩ := l _ _ v r ok room (fun i hi =>
    tail i (by rw [p.rand] at hi; omega))
  exact ⟨v.trans w,u⟩

/-- Read a wire from a list. -/
theorem get {xs} (h : Equal x y s xs) (i : ℕ) :
    Check base x y s (getWire xs i) (EqAt x y) := by
  intro ok
  unfold getWire at ok ⊢
  split at ok
  · rename_i w hw
    exact fun _ _ => ⟨refl _,h _ (List.mem_of_getElem? hw)⟩
  exact Bool.false_ne_true ok |>.elim

/-- Read a fresh word. -/
theorem fresh (s : Word.State k N) : Check base x y s (freshRand base) (EqAt x y) := by
  intro _ room tail
  change base + s.nextRand.succ ≤ N at room
  have hi : base+s.nextRand < N := by omega
  refine ⟨⟨⟨0,1,0,rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩,fun _ lo up =>
    (not_lt_of_ge lo up).elim⟩,hi.trans_le (Nat.le_add_right _ _),?_⟩
  change valAt s x (base+s.nextRand) = valAt s y (base+s.nextRand)
  rw [valAt_input _ _ _ hi,valAt_input _ _ _ hi]
  exact tail _ le_rfl (Nat.lt_succ_self _)

private theorem emit {d} {g : BuildM (wordSignature k) N WireId}
    (e : g s = (N+s.size,t)) (h : Step s t 1 0 d)
    (v : valAt t x (N+s.size) = valAt t y (N+s.size)) :
    Check base x y s g (EqAt x y) := by
  unfold Check
  rw [e]
  refine fun _ _ _ => ⟨⟨⟨_,_,_,h⟩,fun i lo hi => ?_⟩,h.last,v⟩
  change i < N+t.size at hi
  rw [h.size] at hi
  rw [show i = N+s.size by omega]
  exact v

variable {i j : WireId}

/-- An XOR of two equal pairs stays equal. -/
theorem xor (a : EqAt x y s i) (b : EqAt x y s j) :
    Check base x y s (Word.xor i j) (EqAt x y) := by
  obtain ⟨_,e,h,v⟩ := run_xor s a.1 b.1
  exact emit e h (by rw [v,v,a.2,b.2])

/-- An AND of two equal pairs stays equal. -/
theorem and (a : EqAt x y s i) (b : EqAt x y s j) :
    Check base x y s (Word.and i j) (EqAt x y) := by
  obtain ⟨_,e,h,v⟩ := run_and s a.1 b.1
  exact emit e h (by rw [v,v,a.2,b.2])

/-- A shift preserves equality. -/
theorem shl (a : EqAt x y s i) (m : ℕ) :
    Check base x y s (Word.shl i m) (EqAt x y) := by
  obtain ⟨_,e,h,v⟩ := run_shl s a.1 m
  exact emit e h (by rw [v,v,a.2])

/-- Check a row of independent calls. -/
theorem map (xs : List α) (f : α → BuildM (wordSignature k) N WireId) [∀ i, Back (f i)]
    (h : ∀ i ∈ xs, ∀ t, Pass x y s t → Check base x y t (f i) (EqAt x y)) :
    Check base x y s (xs.mapM f) (Equal x y) := by
  induction xs generalizing s with
  | nil => rw [List.mapM_nil]; exact ret (by simp [Equal])
  | cons i xs ih =>
    rw [List.mapM_cons]
    refine (h i (by simp) _ (refl _)).bind fun w _ p hw => ?_
    refine (ih (fun j hj _ q => h j (by simp [hj]) _ (p.trans q))).bind fun ws _ q hws => ?_
    apply ret
    intro j hj
    rcases List.mem_cons.mp hj with rfl | l
    · exact q.keep hw
    · exact hws _ l

/-- Check a serial XOR fold. -/
theorem fold {xs} (a : EqAt x y s i) (b : Equal x y s xs) :
    Check base x y s (xs.foldlM (fun c r => Word.xor c r) i) (EqAt x y) := by
  induction xs generalizing s i with
  | nil => rw [List.foldlM_nil]; exact ret a
  | cons j xs ih =>
    rw [List.foldlM_cons]
    refine (xor a (b j (by simp))).bind fun _ _ p h => ?_
    exact ih h (p.list (fun _ hi => b _ (List.mem_cons_of_mem _ hi)))

end Masking.PINIConv.Fixed
