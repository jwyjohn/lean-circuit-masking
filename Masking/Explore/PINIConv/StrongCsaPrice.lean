/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.StrongCsa
public import Masking.Explore.PINIConv.StrongPair
public import Masking.Explore.PINIConv.PairB2A
public import Masking.Explore.PINIConv.MaskLift
public import Masking.Explore.PINIConv.TreeOrders
public import Masking.Explore.PINIConv.SparseA2B
public import Masking.Explore.PINIMixed.ErasedGates
public import Masking.Explore.PINIMixed.ErasedWords

/-!
# Cost comparisons for carry-save conversions

The refresh used by the strong carry-save A2B and by the strong interval
A2B has the same cost. Their strict comparisons therefore reduce to the
corresponding erased circuits. The pair comparison has a closed parameter
range. The sparse comparison is stated as an exact cost equivalence.
-/

@[expose] public section

namespace Masking.PINIConv

open PINIMixed

/-- Exact gate and random-word comparison with the strong interval A2B. -/
theorem strongCsaA2B_vs_strongPairA2B (n k : ℕ) :
    ((strongCsaA2B n k).size < (strongPairA2B n k).size ↔
      (n = 3 ∧ 4 ≤ k) ∨ (n = 4 ∧ 10 ≤ k) ∨ (5 ≤ n ∧ 6 ≤ k)) ∧
    ((strongPairA2B n k).size < (strongCsaA2B n k).size ↔
      n = 2 ∨ (n = 3 ∧ k ≤ 3) ∨ (4 ≤ n ∧ k ≤ 5)) ∧
    ((strongCsaA2B n k).randCount < (strongPairA2B n k).randCount ↔
      (n = 3 ∧ 4 ≤ k) ∨ (n = 4 ∧ 10 ≤ k) ∨ (5 ≤ n ∧ 6 ≤ k)) ∧
    ((strongPairA2B n k).randCount < (strongCsaA2B n k).randCount ↔
      (n = 3 ∧ k ≤ 3) ∨ (4 ≤ n ∧ k ≤ 5)) := by
  have hg := PINIMixed.erasedCsaA2B_pair_gates n k
  have hw := PINIMixed.erasedCsaA2B_pair_words n k
  rw [(strongCsaA2B_cost n k).1, (strongCsaA2B_cost n k).2,
    (strongPairA2B_cost n k).1, (strongPairA2B_cost n k).2]
  rw [(erasedCsaA2B_cost n k).1] at hg ⊢
  rw [(erasedCsaA2B_cost n k).2] at hw ⊢
  rw [(pairRecA2B_cost n k).1] at hg
  rw [(pairRecA2B_cost n k).2] at hw
  dsimp only at hg hw ⊢
  exact ⟨by simpa only [Nat.add_lt_add_iff_right] using hg.1,
    by simpa only [Nat.add_lt_add_iff_right] using hg.2,
    by simpa only [Nat.add_lt_add_iff_right] using hw.1,
    by simpa only [Nat.add_lt_add_iff_right] using hw.2⟩

/-- Exact gate comparison with the strong sparse A2B after equal refreshes. -/
theorem strongCsaA2B_vs_strongSparseA2B (n k : ℕ) :
    ((strongCsaA2B n k).size < (strongSparseA2B n k).size ↔
      (erasedCsaA2B n k).size < (sparseRecA2B n k).size) ∧
    ((strongSparseA2B n k).size < (strongCsaA2B n k).size ↔
      (sparseRecA2B n k).size < (erasedCsaA2B n k).size) ∧
    ((strongCsaA2B n k).randCount < (strongSparseA2B n k).randCount ↔
      (erasedCsaA2B n k).randCount < (sparseRecA2B n k).randCount) ∧
    ((strongSparseA2B n k).randCount < (strongCsaA2B n k).randCount ↔
      (sparseRecA2B n k).randCount < (erasedCsaA2B n k).randCount) := by
  rw [(strongCsaA2B_cost n k).1, (strongCsaA2B_cost n k).2,
    (strongSparseA2B_cost n k).1, (strongSparseA2B_cost n k).2]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Exact comparisons of the erased B2A with the two named B2A trees. -/
theorem erasedCsaB2A_vs_named (n k : ℕ) :
    ((erasedCsaB2A n k).size < (pairRecB2A n k).size ↔
      csaMaskGates n k - csaMaskRegs n k <
        20 * ksRounds k * (Direct.pairCount n + n * (n - 1) / 2) +
          7 * ksRounds k * (Direct.mass n + n) + 2 * n + 3 * (n - 1) + n ^ 2) ∧
    ((pairRecB2A n k).size < (erasedCsaB2A n k).size ↔
      20 * ksRounds k * (Direct.pairCount n + n * (n - 1) / 2) +
          7 * ksRounds k * (Direct.mass n + n) + 2 * n + 3 * (n - 1) + n ^ 2 <
        csaMaskGates n k - csaMaskRegs n k) ∧
    ((erasedCsaB2A n k).randCount < (pairRecB2A n k).randCount ↔
      csaMaskWords n k <
        2 * ksRounds k * (Direct.pairCount n + n * (n - 1) / 2) +
          (n - 1) + n * (n - 1) / 2) ∧
    ((pairRecB2A n k).randCount < (erasedCsaB2A n k).randCount ↔
      2 * ksRounds k * (Direct.pairCount n + n * (n - 1) / 2) +
          (n - 1) + n * (n - 1) / 2 < csaMaskWords n k) := by
  rw [(erasedCsaB2A_cost n k).1, (erasedCsaB2A_cost n k).2,
    (pairRecB2A_cost n k).1, (pairRecB2A_cost n k).2]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Strong B2A comparisons reduce to the exact erased costs and refresh price. -/
theorem strongCsaB2A_vs_strongPairB2A (n k : ℕ) :
    ((strongCsaB2A n k).size < (strongPairB2A n k).size ↔
      (erasedCsaB2A n k).size + n * (n - 1) < (strongPairB2A n k).size) ∧
    ((strongPairB2A n k).size < (strongCsaB2A n k).size ↔
      (strongPairB2A n k).size < (erasedCsaB2A n k).size + n * (n - 1)) ∧
    ((strongCsaB2A n k).randCount < (strongPairB2A n k).randCount ↔
      (erasedCsaB2A n k).randCount + n * (n - 1) / 2 <
        (strongPairB2A n k).randCount) ∧
    ((strongPairB2A n k).randCount < (strongCsaB2A n k).randCount ↔
      (strongPairB2A n k).randCount <
        (erasedCsaB2A n k).randCount + n * (n - 1) / 2) := by
  rw [(strongCsaB2A_cost n k).1, (strongCsaB2A_cost n k).2]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The same exact comparison against the full pair-tree B2A. -/
theorem strongCsaB2A_vs_pairRecB2A (n k : ℕ) :
    ((strongCsaB2A n k).size < (pairRecB2A n k).size ↔
      (erasedCsaB2A n k).size + n * (n - 1) < (pairRecB2A n k).size) ∧
    ((pairRecB2A n k).size < (strongCsaB2A n k).size ↔
      (pairRecB2A n k).size < (erasedCsaB2A n k).size + n * (n - 1)) ∧
    ((strongCsaB2A n k).randCount < (pairRecB2A n k).randCount ↔
      (erasedCsaB2A n k).randCount + n * (n - 1) / 2 <
        (pairRecB2A n k).randCount) ∧
    ((pairRecB2A n k).randCount < (strongCsaB2A n k).randCount ↔
      (pairRecB2A n k).randCount <
        (erasedCsaB2A n k).randCount + n * (n - 1) / 2) := by
  rw [(strongCsaB2A_cost n k).1, (strongCsaB2A_cost n k).2]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The strong carry-save B2A comparison with the direct SNI B2A. -/
theorem strongCsaB2A_vs_piniRecB2A (n k : ℕ) :
    ((strongCsaB2A n k).size < (piniRecB2A n k).size ↔
      (erasedCsaB2A n k).size + n * (n - 1) < (piniRecB2A n k).size) ∧
    ((piniRecB2A n k).size < (strongCsaB2A n k).size ↔
      (piniRecB2A n k).size < (erasedCsaB2A n k).size + n * (n - 1)) ∧
    ((strongCsaB2A n k).randCount < (piniRecB2A n k).randCount ↔
      (erasedCsaB2A n k).randCount + n * (n - 1) / 2 <
        (piniRecB2A n k).randCount) ∧
    ((piniRecB2A n k).randCount < (strongCsaB2A n k).randCount ↔
      (piniRecB2A n k).randCount <
        (erasedCsaB2A n k).randCount + n * (n - 1) / 2) := by
  rw [(strongCsaB2A_cost n k).1, (strongCsaB2A_cost n k).2]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- At positive share count and width, the refreshed carry-save A2B has
exactly the orders below the share count. -/
theorem strongCsaA2B_isSNI_iff (n k t : ℕ) (hn : 0 < n) (hk : 0 < k) :
    IsSNI ((strongCsaA2B n k).toGadget (wordInterp k)) t ↔ t < n := by
  exact strong_orders_iff (strongCsaA2B_implements n k) (strongCsaA2B_isSNI n k) t |>.trans
    (by simp [hn.ne', hk.ne'])

/-- At positive share count and width, the refreshed carry-save B2A has
exactly the orders below the share count. -/
theorem strongCsaB2A_isSNI_iff (n k t : ℕ) (hn : 0 < n) (hk : 0 < k) :
    IsSNI ((strongCsaB2A n k).toGadget (wordInterp k)) t ↔ t < n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  constructor
  · intro h
    exact h.lt_of_implements (strongCsaB2A_implements (d + 1) k)
      (xorEncoding_isSurjective d k) (s := fun _ => 0) (s' := fun _ => 1)
      (k := 0) (by
        intro e
        have f : (0 : BitVec k).getLsbD 0 = (1 : BitVec k).getLsbD 0 :=
          congrArg (·.getLsbD 0) e
        simp at f
        omega)
  · intro ht
    exact (strongCsaB2A_isSNI (d + 1) k).mono (by omega)

/-- The named PINI A2B family has its least random-word count at one of the
carry-chain or sparse-tree candidates. -/
theorem namedPINI_A2B_rand_minimum (n k : ℕ) :
    IsLeast {r : ℕ | ∃ c, Price.DirectA (n := n) (k := k) c ∧ c.randCount = r}
      (min (cgvA2B n k).randCount (sparseRecA2B n k).randCount) :=
  (Price.pini_minima n k).2

/-- The named full-order SNI A2B family has its least random-word count at
one of the carry-chain or refreshed sparse-tree candidates. -/
theorem namedSNI_A2B_rand_minimum (n k : ℕ) :
    IsLeast {r : ℕ | ∃ c, Price.Strong (n := n) (k := k) c ∧ c.randCount = r}
      (min (cgvA2B n k).randCount (strongSparseA2B n k).randCount) :=
  (Price.sni_minima n k).2

end Masking.PINIConv
