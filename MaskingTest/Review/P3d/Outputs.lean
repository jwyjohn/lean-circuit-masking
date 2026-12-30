/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecB2A
import Masking.Explore.PINIMixed.StageFacts

/-!
# Tape agreement in the B2A and refresh checks

Each circuit takes its own finite prefix of a stream of words.
-/

namespace MaskingTest.Review.P3d
open Masking Masking.PINIMixed Pipeline
open MaskedSum Recombine

variable {n k : ℕ}

private theorem value (F : Stage (n+1) k (Fin 2) (Fin 1)) (h : Adds F)
    (x : Data (n+1) k (Fin 1)) (r : ℕ → BitVec k) :
    (stage F h).run x (fun i => r i) 0 =
      Fin.cons (xorSum (x 0) + ∑ i : Fin n, r i) (fun i : Fin n => -(r i)) := by
  change Fin.cons (α := fun _ => BitVec k) (xorSum (F.run (input x (fun i => r i))
      (unpack F (fun i => r i)).2.1 0)) (fun i : Fin n => -(r i)) = _
  rw [h]
  change Fin.cons (α := fun _ => BitVec k) (xorSum (x 0) + ∑ j, mask (fun i : Fin n => r i) j) _ = _
  simp [mask,Fin.sum_univ_succ]

/-- Both B2A trees return the same shares exactly when the input XORs
and the initial arithmetic masks agree. -/
theorem output_iff (x y : Data n k (Fin 1)) (r s : ℕ → BitVec k) :
    ((robustRecB2A n k).toGadget (regInterp (wordInterp k))).output x (fun i => r i) 0 =
      ((robustKsB2A n k).toGadget (regInterp (wordInterp k))).output y (fun i => s i) 0 ↔
    xorSum (x 0) = xorSum (y 0) ∧ ∀ i : Fin (n-1), r i = s i := by
  cases n with
  | zero =>
    simp [Subsingleton.elim x y]
    exact Subsingleton.elim _ _
  | succ m =>
    have a := (intervalConversion (m+1) k).output x (fun i => r i) 0
    have b := (conversion (m+1) k).output y (fun i => s i) 0
    let f := intervalCore (m+1) k
    let g := core (m+1) k
    have ha := a.trans (value f.stage (fun u v => f.correct u v 0) x r)
    have hb := b.trans (value g.stage (fun u v => g.correct u v 0) y s)
    refine (Iff.of_eq (congrArg₂ Eq ha hb)).trans ?_
    constructor
    · intro eq
      have ht (i : Fin m) : r i = s i := by simpa using congrFun eq i.succ
      exact ⟨by simpa [ht] using congrFun eq 0, ht⟩
    rintro ⟨he,ht⟩
    simp [he,ht]

/-- A single matching pair already implies the full refresh criterion. -/
theorem pair_iff (S : Finset (Fin n)) (x y : Fin n → BitVec k) :
    (∃ a b : Tape k (Product.pairs n), (∀ i ∈ S, matrix a i = matrix b i) ∧
      fresh x a = fresh y b) ↔
    (∀ i ∈ S, x i = y i) ∧ xorSum x = xorSum y := by
  constructor
  · rintro ⟨a,b,hm,hf⟩
    refine ⟨fun i hi => ?_, (total x a).symm.trans ((congrArg xorSum hf).trans (total y b))⟩
    have h := congrFun hf i
    simp only [fresh,hm i hi] at h
    exact (BitVec.xor_left_inj _).mp h
  intro h
  obtain ⟨e,he⟩ := (couple_iff S x y).mpr h
  exact ⟨0,e 0,he 0⟩

end MaskingTest.Review.P3d
