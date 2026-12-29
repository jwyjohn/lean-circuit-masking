/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.SumCosts

/-!
# Scope of the mixed-network certificates
-/

namespace MaskingTest.Review.P3b

open Masking Masking.PINIMixed Masking.PINIJoined

variable {n k t g w : ℕ} {ι κ : Type}

/-- A circuit certificate for each cell justifies the network tape count. -/
theorem verified_tapes {N : MNet n k ι κ} (h : N.Verified t) :
    Fintype.card N.toNetwork.Rand = (2 ^ k) ^ N.rands := by
  apply N.card_rand
  intro C hc
  obtain ⟨a,b,q,d,e,F,rfl,_,_⟩ := (h C hc).circuit
  exact MCell.ofCircuit_randOk q d e F

/-- One circuit certified at full order works for all orders. The input encoding
gives probing privacy below the share count for this same circuit. -/
theorem common_circuit [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : (ι → BitVec k) → κ → BitVec k} (h : CircuitFor n k (n - 1) g w F) :
    ∃ c : MaskedCircuit (wordSignature k) ι κ n n,
      c.WellFormed ∧ c.size = g ∧ c.randCount = w ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k) F ∧
      (∀ t, IsPINI (c.toGadget (wordInterp k)) t) ∧
      ∀ t, t < n → IsProbingSecure (c.toGadget (wordInterp k)) (xorEncoding n k) t := by
  obtain ⟨c,hc,hg,hw,hp,hi⟩ := h
  exact ⟨c,hc,hg,hw,hi,hp.each_order,fun t ht => probing_bool ht (hp.each_order t)⟩

-- A Boolean identity has a valid certificate for its own predicate at width two.
example : Conv.Valid (a2bWires 2)
    (fun X => Implements X.gadget (xorEncoding 2 2) (xorEncoding 2 2) (fun s => s)) 0 0 ∧
    ¬ (Conv.ofCircuit (a2bWires 2)).IsB2A ∧ ¬ (Conv.ofCircuit (a2bWires 2)).IsA2B := by
  refine ⟨⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (a2bWires_buildOk 2),
    MaskedCircuit.complete_build _ _ _ _ _ _, ?_, wiring_isPINI 2, rfl, rfl⟩, ?_⟩
  · change Implements ((a2bWires 2).toGadget (wordInterp 2)) _ _ _
    unfold Implements
    decide +kernel
  · decide +kernel

end MaskingTest.Review.P3b
