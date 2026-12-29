/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.Flat
import Masking.Explore.PINIJoined.CarryProof
import Masking.Explore.PINIJoined.EvenA2B

/-! # The conversion circuit in the two direct addition comparisons -/

open Masking Masking.PINIMixed Masking.PINIJoined

namespace MaskingTest.Review.P4

example {k : ℕ} (b : Body k) (h : ∀ p j, (MaskedCircuit.build 1 2 2 1 1 b).out p j = none) :
    OutputsKept b := by
  intro p j
  rw [h]
  simp

example : (piniAdd 2 1).size = 2 ∧ (carryAdd 2 1).size = 2 ∧
    (piniAdd 2 1).randCount = 0 ∧ (carryAdd 2 1).randCount = 0 :=
  ⟨(piniAdd_cost_small _ _ (.inl le_rfl)).1, (carryAdd_cost_small _ _ (.inl le_rfl)).1,
   (piniAdd_cost_small _ _ (.inl le_rfl)).2, (carryAdd_cost_small _ _ (.inl le_rfl)).2⟩

example : (refreshedAdd 2 1).size = 15 ∧ (refreshedAdd 2 1).randCount = 2 :=
  refreshedAdd_cost_pos 2 1 le_rfl

example : (cgvA2B 2 0).randCount - 1 = 2 := rfl

#guard (carryAdd 2 8).size == 88 && (carryAdd 2 8).randCount == 8 &&
  (piniAdd 2 8).size == 99 && (piniAdd 2 8).randCount == 9 &&
  (goubinAdder 8).gates == 61 && (goubinAdder 8).rands == 3

/-- At two shares the comparison depends on which conversions implement the addition. -/
theorem goubin_comparison (k : ℕ) (hk : 2 ≤ k) :
    ((carryAdd 2 k).size < (goubinAdder k).gates ↔ k ≤ 4) ∧
    ((piniAdd 2 k).size < (goubinAdder k).gates ↔ k = 2) ∧
    ((carryAdd 2 k).randCount < (goubinAdder k).rands ↔ k = 2) ∧
    ((piniAdd 2 k).randCount ≤ (goubinAdder k).rands ↔ k = 2) := by
  obtain ⟨hc,rc⟩ := carryAdd_cost 2 k le_rfl hk
  obtain ⟨hp,rp⟩ := piniAdd_cost 2 k le_rfl hk
  rw [hc, rc, hp, rp, goubinAdder_gates k (by omega), goubinAdder_rands]
  norm_num
  omega

/-- One circuit witnesses the output, tape, security and both comparisons at once. -/
theorem conversion_comparison (n k : ℕ) :
    ∃ c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n,
      c.WellFormed ∧
      (∃ e : (Fin c.randCount → BitVec k) ≃ (coronCgvAdder n k).toNetwork.Rand,
        ∀ x r, (c.toGadget (wordInterp k)).output x r =
          ((coronCgvAdder n k).gadget adderOut).output x (e r)) ∧
      (∀ t, IsPINI (c.toGadget (wordInterp k)) t) ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
        (fun s _ => s 0 + s 1) ∧
      c.size = (coronCgvAdder n k).gates ∧ c.randCount = (coronCgvAdder n k).rands ∧
      ∀ d ∈ [piniAdd n k, carryAdd n k], d.size < c.size ∧ d.randCount ≤ c.randCount ∧
        (d.randCount < c.randCount ↔ 2 ≤ n) := by
  have hr : (coronCgvAdder n k).Realizable adderOut :=
    convAdder_realizable (B := coronB2A n k) (A := cgvA2B n k)
      (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (coronB2A_buildOk n k))
      (MaskedCircuit.complete_build _ _ _ _ _ _)
      (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (cgvA2B_buildOk n k))
      (MaskedCircuit.complete_build _ _ _ _ _ _)
  obtain ⟨c,w,g,r,⟨e,ho⟩,hp⟩ := hr
  refine ⟨c,w,⟨e,ho⟩,fun t => hp t (convAdder_cells_isPINI (Conv.coron_isPINI n k t)
    (Conv.cgv_isPINI n k t)), ?_,g,r,?_⟩
  · intro x ρ i
    rw [ho]
    exact coronCgvAdder_implements n k x (e ρ) i
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    have hg := g.trans (coronCgvAdder_gates n k)
    have hw := r.trans (coronCgvAdder_rands n k)
    rcases hd with rfl | rfl
    · exact piniAdd_vs_conversion n k _ _ hg hw
    · exact carryAdd_vs_conversion n k _ _ hg hw

end MaskingTest.Review.P4
