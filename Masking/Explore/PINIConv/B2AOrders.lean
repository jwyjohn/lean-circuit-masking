/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PairB2A
public import Masking.Explore.PINIConv.DirectOutput
public import Masking.Explore.PINIConv.PairParity

/-!
# First-order strong non-interference of the interval B2A

The interval B2A has input-independent output projections of every proper
size. This gives first-order SNI from its PINI theorem.
-/

@[expose] public section

namespace Masking.PINIConv

open PINILimits PINIMixed PINIMixed.Pipeline

private theorem pairRecB2A_free_outputs (d k : ℕ) :
    OutputsSimulatable ((pairRecB2A (d+1) k).toGadget (wordInterp k)) d := by
  let G := (pairRecB2A (d+1) k).toGadget (wordInterp k)
  have eq (x y) (h : ∀ i, (xorEncoding (d+1) k).decode (x i) =
      (xorEncoding (d+1) k).decode (y i)) (r) (l) : G.output x r l = G.output y r l := by
    have hc := pairRecB2A_implements (d+1) k
    let zero : Fin (d+1) := ⟨0, by omega⟩
    refine MixedPINI.addEncoding_fixesShare (d+1) (BitVec k) zero _ _
      ((hc x r l).trans ((h l).trans (hc y r l).symm)) ?_
    intro j hj
    have hj0 : j ≠ 0 := by simpa [zero] using hj
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj0
    have output (z) : G.output z r l = (MaskedSum.intervalConversion (d+1) k).run z r l :=
      (congrFun (eraseRegisters_output (robustRecB2A (d+1) k) z r) l).trans
        ((MaskedSum.intervalConversion (d+1) k).output z r l)
    rw [output, output]
    simp only [MaskedSum.intervalConversion, MaskedSum.stage, MaskedSum.model,
      MaskedSum.result, Fin.cons_succ]
  intro O hO
  have hcard : (O.image Prod.snd).card ≤ d := Finset.card_image_le.trans hO
  obtain ⟨A, ha, pin⟩ := pairRecB2A_isPINI (d+1) k d ∅ (O.image Prod.snd) (by simpa)
  rw [show A = ∅ from Finset.card_eq_zero.mp (by simpa using ha),
    Finset.union_empty, Finset.empty_union] at pin
  have p : Simulatable (G.obs (G.outWires O)) (fun _ => O.image Prod.snd) :=
    pin.restrict_obs (Finset.image_mono _ (fun q hq =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hq⟩))
  have hpriv : (xorEncoding (d+1) k).IsPrivate d := xorEncoding_isPrivate d k
  have hsurj : (xorEncoding (d+1) k).IsSurjective := xorEncoding_isSurjective d k
  apply p.empty_of_dec _ hpriv hsurj (fun _ => hcard)
  intro x y _ hd
  refine sameDist_of_equiv (Equiv.refl _) fun r => ?_
  funext w
  obtain ⟨⟨l,i⟩, _, hh⟩ := Finset.mem_image.mp w.property
  change G.wire w.val y r = G.wire w.val x r
  rw [← hh]
  exact congrFun (eq x y hd r l).symm i

/-- The interval B2A is SNI at order one for every positive share count. -/
theorem pairRecB2A_isSNI_one (n k : ℕ) (hn : 2 ≤ n) :
    IsSNI ((pairRecB2A n k).toGadget (wordInterp k)) 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  apply (PINILimits.isSNI_one_iff_isPINI_and_outputsFree _).mpr
  refine ⟨pairRecB2A_isPINI (d+1) k 1, ?_⟩
  intro O hO
  exact pairRecB2A_free_outputs d k O (by omega)

/-- At two shares the interval B2A has exactly the orders below the share count,
for positive width. -/
theorem pairRecB2A_two_orders (k t : ℕ) (hk : 1 ≤ k) :
    IsSNI ((pairRecB2A 2 k).toGadget (wordInterp k)) t ↔ t < 2 := by
  constructor
  · intro h
    have hc := pairRecB2A_implements 2 k
    exact (h.lt_of_implements hc (xorEncoding_isSurjective 1 k) (s := fun _ => 0)
      (s' := fun _ => 1) (k := 0) (by
        intro e
        have f : (0 : BitVec k).getLsbD 0 = (1 : BitVec k).getLsbD 0 :=
          congrArg (·.getLsbD 0) e
        simp at f
        omega))
  intro ht
  by_cases ht0 : t = 0
  · subst t
    exact isSNI_zero _
  have : t = 1 := by omega
  subst t
  exact pairRecB2A_isSNI_one 2 k (by decide)

end Masking.PINIConv
