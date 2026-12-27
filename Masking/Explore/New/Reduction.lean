/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.New.Conversions

/-!
# Reduction of B2A outputs to a smaller word width

Project each share separately. Full-order SNI gives the exact distribution
of the reduced tuple for each fixed input. The two converters may have
different sample spaces and different circuits.
-/

@[expose] public section

namespace Masking

variable {n m k j : ℕ}

/-- Changing the width of each Boolean share commutes with XOR decoding. -/
theorem xorSum_setWidth (x : Fin n → BitVec k) (j : ℕ) :
    xorSum (fun i => (x i).setWidth j) = (xorSum x).setWidth j := by
  induction n with
  | zero => simp
  | succ n ih => rw [xorSum_succ, xorSum_succ x, ih (fun i => x i.succ), BitVec.setWidth_xor]

/-- Reduction to a smaller width commutes with arithmetic decoding. -/
theorem sum_setWidth (hj : j ≤ k) (x : Fin n → BitVec k) :
    (∑ i, (x i).setWidth j) = (∑ i, x i).setWidth j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ x, ih (fun i => x i.succ), BitVec.setWidth_add _ _ hj]

/-- Each fixed wide input gives the uniform law on narrow arithmetic sharings
of the reduced secret after separate reduction of the outputs. -/
theorem IsSNI.b2a_setWidth {R W : Type*} [Fintype R] [Nonempty R] [DecidableEq W]
    {G : Gadget (Fin 1) (Fin 1) (m + 1) (n + 1) (BitVec k) R W}
    (h : IsSNI G n) (hc : Implements G (xorEncoding (m + 1) k)
      (addEncoding (n + 1) (BitVec k)) id) (hj : j ≤ k) (x : Fin 1 → Fin (m + 1) → BitVec k) :
    SameDist (fun r i => (G.output x r 0 i).setWidth j)
      (fun y : (addEncoding (n + 1) (BitVec j)).Sharing ((xorSum (x 0)).setWidth j) => y.val) := by
  refine IsSNI.uniform_output_map (G := G) h 0 (fun _ => BitVec.setWidth j)
    (addEncoding (n + 1) (BitVec j)) (fun z => (xorSum (z 0)).setWidth j) ?_ ?_ x
  · intro z r
    exact (sum_setWidth hj (G.output z r 0)).trans (congrArg (BitVec.setWidth j) (hc z r 0))
  · intro s
    obtain ⟨z, hz⟩ := xorEncoding_isSurjective m k (s.setWidth k)
    refine ⟨fun _ => z, ?_⟩
    change xorSum z = s.setWidth k at hz
    simp [hz, BitVec.setWidth_setWidth_of_le _ hj]

/-- Reducing BCZ outputs and converting reduced inputs with BCZ give the
same joint distribution. The input tuple is fixed in both experiments. -/
theorem bczB2A_setWidth (hj : j ≤ k) (x : Fin 1 → Fin (n + 1) → BitVec k) :
    SameDist (fun r i => (((bczB2A (n + 1) k).toGadget (wordInterp k)).output x r 0 i).setWidth j)
      (fun r => ((bczB2A (n + 1) j).toGadget (wordInterp j)).output
        (fun l i => (x l i).setWidth j) r 0) := by
  have h := (bczB2A_isSNI (n + 1) k (by omega)).b2a_setWidth
    (bczB2A_implements (n + 1) k (by omega)) hj x
  have g := bczB2A_uniform_fixed (n := n) (fun l i => (x l i).setWidth j)
  have ne : Nonempty ((addEncoding (n + 1) (BitVec j)).Sharing ((xorSum (x 0)).setWidth j)) :=
    ⟨(Conversion.addSharingEquiv n _).symm (fun _ => 0)⟩
  refine h.trans (SameDist.symm ?_)
  rw [← xorSum_setWidth (x 0) j]
  exact g

end Masking
