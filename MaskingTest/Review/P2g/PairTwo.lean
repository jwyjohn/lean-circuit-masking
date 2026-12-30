/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.PairB2A
import Masking.Explore.PINIConv.PairParity
import Masking.Explore.PINIConv.DirectOutput
import Masking.Tools.FastCheck.Decide

/-! Check the erased B2A from two shares on. -/

namespace MaskingTest.Review.P2g

open Masking Masking.PINIConv Masking.PINIMixed Masking.PINIMixed.Pipeline

#guard (pairRecB2A 2 2).randCount == 6
#guard fastIsSNI (pairRecB2A 2 1) 1

/-- Every proper output selection is independent of the Boolean input. -/
theorem free_outputs (n k : ℕ) :
    OutputsSimulatable ((pairRecB2A (n+1) k).toGadget (wordInterp k)) n := by
  let G := (pairRecB2A (n+1) k).toGadget (wordInterp k)
  have eq (x y) (h : ∀ i, (xorEncoding (n+1) k).decode (x i) =
      (xorEncoding (n+1) k).decode (y i)) (r) (l) : G.output x r l = G.output y r l := by
    have hc := pairRecB2A_implements (n+1) k
    refine MixedPINI.addEncoding_fixesShare (n+1) (BitVec k) 0 _ _
      ((hc x r l).trans ((h l).trans (hc y r l).symm)) ?_
    intro j hj
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    have output (z) : G.output z r l = (MaskedSum.intervalConversion (n+1) k).run z r l :=
      (congrFun (eraseRegisters_output (robustRecB2A (n+1) k) z r) l).trans
        ((MaskedSum.intervalConversion (n+1) k).output z r l)
    rw [output, output]
    simp only [MaskedSum.intervalConversion, MaskedSum.stage, MaskedSum.model,
      MaskedSum.result, Fin.cons_succ]
  intro O hO
  have hcard : (O.image Prod.snd).card ≤ n := Finset.card_image_le.trans hO
  obtain ⟨A, ha, pin⟩ := pairRecB2A_isPINI (n+1) k n ∅ (O.image Prod.snd) (by simpa)
  rw [show A = ∅ from Finset.card_eq_zero.mp (by simpa using ha),
    Finset.union_empty, Finset.empty_union] at pin
  have p : Simulatable (G.obs (G.outWires O)) (fun _ => O.image Prod.snd) :=
    pin.restrict_obs (Finset.image_mono _ (fun q hq =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hq⟩))
  apply p.empty_of_dec _ (xorEncoding_isPrivate n k) (xorEncoding_isSurjective n k) (fun _ => hcard)
  intro x y _ hd
  refine sameDist_of_equiv (Equiv.refl _) fun r => ?_
  funext w
  obtain ⟨⟨l,i⟩, _, hh⟩ := Finset.mem_image.mp w.property
  change G.wire w.val y r = G.wire w.val x r
  rw [← hh]
  exact congrFun (eq x y hd r l).symm i

/-- First-order SNI holds from two shares on, at every width. -/
theorem pair_one (n k : ℕ) :
    IsSNI ((pairRecB2A (n+2) k).toGadget (wordInterp k)) 1 :=
  (PINILimits.isSNI_one_iff_isPINI_and_outputsFree _).mpr
    ⟨pairRecB2A_isPINI _ _ _, fun O h => free_outputs (n+1) k O (by omega)⟩

example : IsSNI ((pairRecB2A 2 2).toGadget (wordInterp 2)) 1 := pair_one 0 2

end MaskingTest.Review.P2g
