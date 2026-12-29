/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.CompactProof
import Masking.Explore.Refresh4.Four
import Masking.LowerBounds.Refresh.Randomness

/-! # Randomness of the compact adder with a four-share operand refresh -/

open Masking Masking.PINIJoined

namespace MaskingTest.Review.P4b

/-- With the compact core fixed, the three-word refresh attains the least total
word count among complete, well-formed 3-SNI identity refreshes at four shares. -/
theorem compact_four_minimum (k : ℕ) (hk : 2 ≤ k) :
    let h : (fourRefresh k).WellFormed :=
      MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fourRefresh_buildOk k)
    let a := compactAfter (fourRefresh k) h
    a.WellFormed ∧ a.Complete ∧
    Implements (a.toGadget (wordInterp k)) (xorEncoding 4 k) (xorEncoding 4 k)
      (fun s _ => s 0 + s 1) ∧
    (∀ t, IsPINI (a.toGadget (wordInterp k)) t) ∧
    a.size = (compactAdd 4 k).size + 6 ∧ a.randCount + 3 = (compactAdd 4 k).randCount ∧
    IsLeast {r | ∃ (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4)
        (w : c.WellFormed), c.Complete ∧
        Implements (c.toGadget (wordInterp k)) (xorEncoding 4 k) (xorEncoding 4 k) (fun s => s) ∧
        IsSNI (c.toGadget (wordInterp k)) 3 ∧ (compactAfter c w).randCount = r} a.randCount := by
  intro h a
  have hc : (fourRefresh k).Complete := by
    unfold fourRefresh Netlist.circuit
    exact MaskedCircuit.complete_build _ _ _ _ _ _
  have hi : Implements ((fourRefresh k).toGadget (wordInterp k)) (xorEncoding 4 k)
      (xorEncoding 4 k) (fun s => s) := by
    intro x ρ i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact fourRefresh_implements k x ρ 0
  have hp := fourRefresh_isSNI k hk
  obtain ⟨w, c, i, p⟩ := compactAfter_spec (fourRefresh k) h hc hi hp
  refine ⟨w, c, i, p, ?_, ?_, ⟨_, h, hc, hi, hp, rfl⟩, ?_⟩
  · unfold a
    rw [compactAdd, ite_eq_right (show ¬ (k ≤ 1 ∨ 4 ≤ 1) by omega),
      (compactAfter_cost (fourRefresh k) h).1, (compactAfter_cost _ _).1,
      fourRefresh_size, fullRefresh_size]
    omega
  · rw [compactAdd, ite_eq_right (show ¬ (k ≤ 1 ∨ 4 ≤ 1) by omega)]
    change 3 + (compactCore 4 k).randCount + 3 = 6 + (compactCore 4 k).randCount
    omega
  · rintro _ ⟨b, hb, _, bi, bp, rfl⟩
    change 3 + (compactCore 4 k).randCount ≤ b.randCount + (compactCore 4 k).randCount
    exact Nat.add_le_add_right (b.le_randCount_of_xorRefresh (by omega) bp bi) _

private def costs (k : ℕ) : ℕ × ℕ :=
  let h := MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fourRefresh_buildOk k)
  let a := compactAfter (fourRefresh k) h
  (a.size, a.randCount)

#guard [2, 3, 4, 32].map costs == [(118, 15), (118, 15), (222, 33), (534, 87)]

end MaskingTest.Review.P4b
