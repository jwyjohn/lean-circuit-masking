/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.RandomSpace

/-!
# Lower bounds for several sharings observed together

Group the values at a share index into one tuple. When one input share
changes, require a matching tape for all tuples at the other indices.
The condition only compares supports. It follows in particular from
equality of the joint laws. The tuple may include internal wires.
-/

@[expose] public section

namespace Masking.PINILimits.Joint

variable {n k : ℕ} {V R I A : Type} [AddCommGroup V]

/-- Changing one share preserves the possible observations away from its index. -/
def Matches (Y : (Fin n → BitVec k) → R → Fin n → V) : Prop :=
  ∀ (i : Fin n) x y, (∀ l, l ≠ i → x l = y l) → ∀ r, ∃ s, ∀ l, l ≠ i → Y y s l = Y x r l

/-- Only the two indicated input positions can be nonzero. -/
def pair (i j : Fin n) (a b : BitVec k) : Fin n → BitVec k :=
  Pi.single i a + Pi.single j b

/-- The mixed difference at the zero input. -/
def diff (D : (Fin n → BitVec k) → V) (i j : Fin n) (a b : BitVec k) : V :=
  (D (Pi.single i a) - D 0) + (D (Pi.single j b) - D (pair i j a b))

private theorem delta {u v : Fin n → V} {i : Fin n} (h : ∀ l, l ≠ i → v l = u l) :
    v i - u i = (∑ l, v l) - ∑ l, u l := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  exact fun l _ hl => sub_eq_zero.mpr (h l hl)

/-- A rectangle of four input changes translates one output tuple and
preserves every other tuple except the one at the pivot j. -/
theorem rectangle {D : (Fin n → BitVec k) → V} {Y : (Fin n → BitVec k) → R → Fin n → V}
    (h : Matches Y) (hd : ∀ x r, ∑ l, Y x r l = D x)
    {i j : Fin n} (hij : i ≠ j) (a b : BitVec k) (r : R) :
    ∃ s, Y 0 s i = Y 0 r i + diff D i j a b ∧
      ∀ l, l ≠ i → l ≠ j → Y 0 s l = Y 0 r l := by
  obtain ⟨u,hu⟩ := h i 0 (Pi.single i a) (by intro l hl; simp [hl]) r
  obtain ⟨v,hv⟩ := h j (Pi.single i a) (pair i j a b) (by intro l hl; simp [pair,hl]) u
  obtain ⟨w,hw⟩ := h i (pair i j a b) (Pi.single j b) (by intro l hl; simp [pair,hl]) v
  obtain ⟨s,hs⟩ := h j (Pi.single j b) 0 (by intro l hl; simp [hl]) w
  refine ⟨s,?_,fun l hi hj => (hs l hj).trans
    ((hw l hi).trans ((hv l hj).trans (hu l hi)))⟩
  have e := delta hu
  have f := delta hw
  rw [hd,hd] at e f
  rw [hs i hij, diff, ← e, ← f, hv i hij]
  abel

variable [DecidableEq I]

/-- Each attainable value remains attainable after this change of one entry. -/
def Move (f : R → I → V) (i : I) (v : V) : Prop :=
  ∀ r, ∃ s, f s = f r + Pi.single i v

/-- Compose two changes at one coordinate. -/
theorem Move.add {f : R → I → V} {i : I} {v w : V} (h : Move f i v) (g : Move f i w) :
    Move f i (v + w) := by
  intro r
  obtain ⟨s,hs⟩ := h r
  obtain ⟨t,ht⟩ := g s
  exact ⟨t,by rw [ht,hs,add_assoc,Pi.single_add]⟩

/-- Independent translations at all coordinates give a lower bound on the tape size. -/
theorem card_of_moves [Fintype I] [Fintype R] [Nonempty R] [Fintype A]
    (f : R → I → V) (e : A → V) (he : Function.Injective e)
    (h : ∀ i a, Move f i (e a)) : Fintype.card A ^ Fintype.card I ≤ Fintype.card R := by
  classical
  obtain ⟨r⟩ := ‹Nonempty R›
  have all (x : I → A) (S : Finset I) : ∃ s, f s = f r + ∑ i ∈ S, Pi.single i (e (x i)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨r,by simp⟩
    | insert i S hi ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨s,hs⟩ := h i (x i) u
      refine ⟨s,?_⟩
      rw [hs,hu,Finset.sum_insert hi,add_assoc,add_comm _ (Pi.single i _)]
  choose t ht using fun x => all x Finset.univ
  have inj : Function.Injective t := by
    intro x y hxy
    have eq := add_left_cancel ((ht x).symm.trans ((congrArg f hxy).trans (ht y)))
    funext i
    apply he
    simpa [Finset.sum_apply, Pi.single_apply] using congrFun eq i
  rw [← Fintype.card_fun]
  exact Fintype.card_le_of_injective t inj

/-- A rectangle translates the tail of a joint output with the first position omitted. -/
theorem tail_move {D : (Fin (n+1) → BitVec k) → V}
    {Y : (Fin (n+1) → BitVec k) → R → Fin (n+1) → V}
    (h : Matches Y) (hd : ∀ x r, ∑ l, Y x r l = D x)
    (i : Fin n) (a b : BitVec k) :
    Move (fun r (l : Fin n) => Y 0 r l.succ) i (diff D i.succ 0 a b) := by
  intro r
  obtain ⟨s,hs,ht⟩ := rectangle h hd i.succ_ne_zero a b r
  refine ⟨s,funext fun l => ?_⟩
  by_cases hl : l = i
  · subst l
    simpa using hs
  · simpa [hl] using ht l.succ (fun e => hl (Fin.succ_injective _ e)) l.succ_ne_zero

end Masking.PINILimits.Joint
