/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CarryBounds

/-!
# Two rows for a sum of Boolean operands

Each subtree uses all share indices. It has one compressor per removed
operand. Two rows wait at the shorter child. One row waits during the
first compression of each group of four.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.SumRows

open Prefix CSA
variable {n k m p l r a b c d e f g : ℕ}

/-- Number of single-stage whole-row waits outside the compressors. -/
def delays (p : ℕ) : ℕ :=
  if h : 4 ≤ p then
    delays (p/2) + delays (p-p/2) + 2*(levels (p-p/2) - levels (p/2)) + 2
  else 0
termination_by p
decreasing_by all_goals omega

/-- A resource with cost u per compressor and v per row wait. -/
def count (u v p : ℕ) := (p-2)*u + v*delays p

/-- The reduction uses two fewer compressors than operands. -/
theorem count_split (u v : ℕ) (h : 4 ≤ l+r) (hl : l = (l+r)/2) :
    count u v (l+r) = count u v l + 2*v*(levels r-levels l) + count u v r + (2*u+2*v) := by
  have he : l+r-2 = (l-2)+(r-2)+2 := by omega
  unfold count
  rw [delays.eq_def (l+r),dif_pos h,← hl,Nat.add_sub_cancel_left,he]
  ring

/-- A certified pair of full sharings on a list of input ports. -/
structure Rows (n k : ℕ) (idx : Fin p → Fin m) where
  /-- Decoded values of the two rows. -/
  val : (Fin m → BitVec k) → Fin 2 → BitVec k
  /-- Implementation including all balancing registers. -/
  box : Op n k m 2 val (count (gates n+10*n) n p)
    (count (regs n+4*n) n p) (count (Product.pairs n) 0 p) (levels p)
  /-- Decoding preserves the sum for every choice of operands. -/
  total : ∀ x, val x 0 + val x 1 = ∑ j, x (idx j)

/-- Fork two pairs with the child index changing fastest. -/
def four {v w : (Fin m → BitVec k) → Fin 2 → BitVec k}
    (L : Op n k m 2 v a b c d) (R : Op n k m 2 w e f g d) :
    Op n k m 4 (fun x => ![v x 0,w x 0,v x 1,w x 1]) (a+e) (b+f) (c+g) d := by
  let sel : Fin 4 → Fin 2 ⊕ Fin 2 := ![.inl 0,.inr 0,.inl 1,.inr 1]
  refine ⟨L.stage.fork R.stage sel (L.depth.trans R.depth.symm),?_,
    congrArg₂ (· + ·) L.gates R.gates,congrArg₂ (· + ·) L.regs R.regs,
    congrArg₂ (· + ·) L.words R.words,L.depth⟩
  intro x u i
  let z := splitTape L.stage.r R.stage.r u
  fin_cases i
  · exact L.correct x z.1 0
  · exact R.correct x z.2 0
  · exact L.correct x z.1 1
  · exact R.correct x z.2 1

/-- Only the fourth row needs an extra two-stage delay. -/
def mergeFour (n k : ℕ) : Op n k 4 2 reduceFour
    (2*(gates n+10*n)+2*n) (2*(regs n+4*n)+2*n) (2*Product.pairs n+2*0) 4 := by
  let A := triple (Box.select n k (0 : Fin 4) 1) (Box.delay n k (2 : Fin 4) 0)
  let B := triple (A.seq (compress n k)) (Box.delay n k (3 : Fin 4) 2)
  exact (B.seq (compress n k)).change (fun _ _ => rfl) (by ring) (by ring) (by ring) rfl

/-- Hold both rows for the same number of stages. -/
def hold {v : (Fin m → BitVec k) → Fin 2 → BitVec k}
    (L : Op n k m 2 v a b c d) (hd : d ≤ e) :
    Op n k m 2 v (a+2*n*(e-d)) (b+2*n*(e-d)) (c+2*0*(e-d)) e := by
  let D := (Box.delay n k (0 : Fin 2) (e-d)).pair (Box.delay n k 1 (e-d))
  exact (L.seq D).change (by intro _ i; fin_cases i <;> rfl)
    (by ring) (by ring) (by ring) (Nat.add_sub_of_le hd)

/-- Join two subtrees by wiring their four boolean operands to two compressors. -/
def join (idx : Fin (l+r) → Fin m) (h : 4 ≤ l+r) (hl : l = (l+r)/2)
    (L : Rows n k (idx ∘ Fin.castAdd r)) (R : Rows n k (idx ∘ Fin.natAdd l)) :
    Rows n k idx := by
  let B := four (hold L.box (levels_mono (by omega : l ≤ r))) R.box
  let v := fun x => reduceFour ![L.val x 0,R.val x 0,L.val x 1,R.val x 1]
  have hd := levels_split h
  rw [← hl,Nat.add_sub_cancel_left] at hd
  refine ⟨v,(B.seq (mergeFour n k)).change (fun _ _ => rfl)
    (count_split _ _ h hl).symm (count_split _ _ h hl).symm
    (count_split _ _ h hl).symm hd.symm,?_⟩
  intro x
  unfold v
  rw [four_sum,Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (L.total x) (R.total x)

/-- Reduce any nontrivial family of Boolean operands to two rows. -/
def build (n k : ℕ) (p : ℕ) (idx : Fin p → Fin m) (hp : 2 ≤ p) : Rows n k idx := by
  by_cases h : 4 ≤ p
  · have e : p/2 + (p-p/2) = p := by omega
    let z := idx ∘ Fin.cast e
    let L := build n k (p/2) (z ∘ Fin.castAdd (p-p/2)) (by omega)
    let R := build n k (p-p/2) (z ∘ Fin.natAdd (p/2)) (by omega)
    have eq : HEq z idx := by
      dsimp only [z]
      generalize p/2 + (p-p/2) = u at e ⊢
      subst u
      rfl
    exact (show ∀ {q : ℕ} (f : Fin q → Fin m), HEq f idx → q = p → Rows n k f → Rows n k idx
      from by rintro q f he rfl a; cases he; exact a) z eq e (join z (by omega) (by omega) L R)
  interval_cases p
  · refine ⟨fun x => ![x (idx 0),x (idx 1)],(Box.select n k (idx 0) (idx 1)).change
      (fun _ _ => rfl) ?_ ?_ ?_ (by decide),fun x => (Fin.sum_univ_two _).symm⟩
    all_goals simp [count,delays]
  · let A := triple (Box.select n k (idx 0) (idx 1)) (Box.delay n k (idx 2) 0)
    refine ⟨fun x => reduce ![x (idx 0),x (idx 1),x (idx 2)],
      (A.seq (compress n k)).change (fun _ _ => rfl) ?_ ?_ ?_ (by decide),?_⟩
    · simp [count,delays]
    · simp [count,delays]
    · simp [count,delays]
    · intro x
      rw [reduce_sum,Fin.sum_univ_succ,Fin.sum_univ_two,← add_assoc]
      rfl
termination_by p
decreasing_by all_goals omega

end Masking.PINIMixed.Pipeline.SumRows
