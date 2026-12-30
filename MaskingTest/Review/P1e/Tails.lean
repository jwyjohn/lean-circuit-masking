/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.TailCounts
import Masking.Explore.PINILimits.CarryProof
import Masking.Explore.PINILimits.OverflowProof
import Masking.Explore.PINIConv.DirectB2ACost

/-! Check the five-tape hypothesis at every fixed input. -/

namespace MaskingTest.Review.P1e

open Masking Masking.PINILimits Masking.PINIConv

variable {k : ℕ}

/-- Five distinct tapes agree on both tail words at x. -/
def Five (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 3 3) (x : Fin 3 → BitVec k) :=
  ∃ t : Fin 5 → Fin c.randCount → BitVec k, Function.Injective t ∧
    ∀ i (j : Fin 2), (c.toGadget (wordInterp k)).output (fun _ => x) (t i) 0 j.succ =
      (c.toGadget (wordInterp k)).output (fun _ => x) (t 0) 0 j.succ

/-- The converse uses only the sizes of the two finite spaces. -/
theorem five_of_three (hk : 3 ≤ k) (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 3 3)
    (h : 3 ≤ c.randCount) (x : Fin 3 → BitVec k) : Five c x := by
  let f := fun r (j : Fin 2) => (c.toGadget (wordInterp k)).output (fun _ => x) r 0 j.succ
  have ex : ∃ u, 5 ≤ count f u := by
    by_contra! hn
    have le := Finset.sum_le_sum (s := Finset.univ)
      (fun u _ => Nat.le_of_lt_succ (hn u))
    rw [sum_count, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fun, card_word, Fintype.card_fin, Fintype.card_fin] at le
    have lt : (2^k)^2 * 4 < (2^k)^3 := by
      rw [pow_succ (2^k) 2]
      exact Nat.mul_lt_mul_of_pos_left ((by decide : 4 < 2^3).trans_le
        (Nat.pow_le_pow_right (by decide) hk)) (by positivity)
    exact lt.not_ge ((Nat.pow_le_pow_right (by positivity) h).trans le)
  obtain ⟨u,hu⟩ := ex
  let S := Finset.univ.filter fun r => f r = u
  have hs : Fintype.card (Fin 5) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hu
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  have he (i) : f (e i) = u := (Finset.mem_filter.mp (e i).property).2
  exact ⟨fun i => e i, fun _ _ h => e.injective (Subtype.ext h),
    fun i j => congrFun ((he i).trans (he 0).symm) j⟩

/-- The five-tape test is exact for either direction at every input. -/
theorem three_iff_five (hk : 3 ≤ k) (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 3 3)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 3 (BitVec k)) (xorEncoding 3 k) id ∨
      Implements (c.toGadget (wordInterp k)) (xorEncoding 3 k) (addEncoding 3 (BitVec k)) id)
    (hp : IsPINI (c.toGadget (wordInterp k)) 2) (x : Fin 3 → BitVec k) :
    3 ≤ c.randCount ↔ Five c x := by
  refine ⟨fun h => five_of_three hk c h x, ?_⟩
  rintro ⟨t,ht,he⟩
  exact TailCounts.three_le_of_five hk c hc hp x t ht he

example (hk : 3 ≤ k) (x : Fin 3 → BitVec k) :
    Five (piniRecA2B 3 k) x ∧ Five (piniRecB2A 3 k) x := by
  have h := one_le_ksRounds k
  constructor
  · apply (three_iff_five hk _ (.inl (piniRecA2B_implements _ _)) (piniRecA2B_isPINI _ _ _) x).mp
    rw [piniRecA2B_randCount_eq, show Direct.pairCount 3 = 4 by decide]
    omega
  · apply (three_iff_five hk _ (.inr (piniRecB2A_implements _ _)) (piniRecB2A_isPINI _ _ _) x).mp
    rw [piniRecB2A_randCount_eq _ _ (by decide)]
    omega

example (x : Fin 3 → BitVec 3) (y : Fin 3 → BitVec 4) :
    ¬ Five (cycleThree true) x ∧ ¬ Five (cycleThree false) x ∧
    ¬ Five (cycleFour true) y ∧ ¬ Five (cycleFour false) y := by
  rw [← three_iff_five (by decide) _ (.inl cycleThree_implements_a2b) (cycleThree_isPINI _),
    ← three_iff_five (by decide) _ (.inr cycleThree_implements_b2a) (cycleThree_isPINI _),
    ← three_iff_five (by decide) _ (.inl cycleFour_implements_a2b) (cycleFour_isPINI _),
    ← three_iff_five (by decide) _ (.inr cycleFour_implements_b2a) (cycleFour_isPINI _)]
  simp [cycleThree_randCount,cycleFour_randCount]

end MaskingTest.Review.P1e
