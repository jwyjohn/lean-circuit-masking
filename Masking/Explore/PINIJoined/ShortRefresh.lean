/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.CompactProof
public import Masking.LowerBounds.Refresh.ThreeShares
public import Masking.Explore.Refresh4.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Random word savings for prefix addition at three to five shares

At widths of at least two bits, use the two-word refresh for three shares
and the ring refresh for four and five shares. The compact core stays the same.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv

private theorem ring_complete (n k : ℕ) : (ringRefresh n k).Complete := by
  unfold ringRefresh Netlist.circuit
  exact MaskedCircuit.complete_build _ _ _ _ _ _

private theorem ring_id {n k : ℕ}
    (h : Implements ((ringRefresh n k).toGadget (wordInterp k)) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => s 0)) :
    Implements ((ringRefresh n k).toGadget (wordInterp k)) (xorEncoding n k)
      (xorEncoding n k) (fun s => s) := by
  intro x ρ i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact h x ρ 0

private theorem short_refresh (n k : ℕ) (hn : 3 ≤ n) (hu : n ≤ 5) :
    let d := if n = 3 then 1 else if n = 4 then 2 else 5
    ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n,
      c.WellFormed ∧ c.Complete ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k) (fun s => s) ∧
      IsSNI (c.toGadget (wordInterp k)) (n - 1) ∧
      c.size + 2 * d = n * (n - 1) ∧ c.randCount + d = n * (n - 1) / 2 := by
  interval_cases n
  · exact ⟨refreshThree k, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (refreshThree_buildOk k),
      MaskedCircuit.complete_build 1 3 3 1 2 (refreshThreeBody k), refreshThree_implements k,
      refreshThree_isSNI k, rfl, rfl⟩
  · exact ⟨ringRefresh 4 k, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
      (ringRefresh_four_buildOk k), ring_complete 4 k, ring_id (ringRefresh_four_implements k),
      ringRefresh_four_isSNI k, by rw [ringRefresh_four_size]; rfl, rfl⟩
  · exact ⟨ringRefresh 5 k, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
      (ringRefresh_five_buildOk k), ring_complete 5 k, ring_id (ringRefresh_five_implements k),
      ringRefresh_five_isSNI k, by rw [ringRefresh_five_size]; rfl, rfl⟩

/-- For `k ≥ 2` there is an adder saving one, two or five words at three,
four or five shares respectively. It saves two gates per saved word and
satisfies PINI at every order. -/
theorem compactAdd_save_words (n k : ℕ) (hn : 3 ≤ n) (hu : n ≤ 5) (hk : 2 ≤ k) :
    let d := if n = 3 then 1 else if n = 4 then 2 else 5
    ∃ c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n,
      c.WellFormed ∧ c.Complete ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
        (fun s _ => s 0 + s 1) ∧
      (∀ t, IsPINI (c.toGadget (wordInterp k)) t) ∧
      c.size + 2 * d = (compactAdd n k).size ∧ c.randCount + d = (compactAdd n k).randCount := by
  dsimp only
  obtain ⟨a, hw, hc, hi, hp, hg, hr⟩ := short_refresh n k hn hu
  obtain ⟨w, c, i, p⟩ := compactAfter_spec a hw hc hi hp
  refine ⟨compactAfter a hw, w, c, i, p, ?_⟩
  rw [compactAdd, ite_eq_right (show ¬ (k ≤ 1 ∨ n ≤ 1) by omega),
    (compactAfter_cost a hw).1, (compactAfter_cost a hw).2,
    (compactAfter_cost _ (fullRefresh_wellFormed n k)).1,
    (compactAfter_cost _ (fullRefresh_wellFormed n k)).2, fullRefresh_size,
    show (fullRefresh n k).randCount = n * (n - 1) / 2 from rfl,
    Nat.add_right_comm a.size, Nat.add_right_comm a.randCount, hg, hr]
  exact ⟨rfl, rfl⟩

end Masking.PINIJoined
