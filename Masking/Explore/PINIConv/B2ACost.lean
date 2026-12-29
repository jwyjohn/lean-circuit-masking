/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.B2AExecution
public import Masking.Explore.PINIConv.KSBounds

/-!
# Exact costs of the Boolean to arithmetic prefix conversion

The `n - 1` negations and the `n - 1` XOR gates in the final fold together
cost as many gates as the first resharing in the reverse conversion.
Each refresh before the fold uses two XOR gates per fresh word.
-/

@[expose] public section

namespace Masking.PINIConv

/-- Gate count including the initial zero. -/
theorem ksB2A_size (n k : ℕ) : (ksB2A n k).size = ksB2AGates n k + 1 := by
  obtain ⟨_, _, et, ht, _⟩ := B2A.run_body n k
  simp [ksB2A, MaskedCircuit.build, et, ht.size, BuildState.empty]

/-- Number of declared random words. -/
theorem ksB2A_randCount (n k : ℕ) : (ksB2A n k).randCount = ksB2ARand n k := rfl

/-- Count the mask subtractions and each AND gate inside the ISW products. -/
theorem ksB2A_xorNonlinearCount (n k : ℕ) :
    (ksB2A n k).xorNonlinearCount = (n - 1) + (n - 1) * ksAddAnds n (ksRounds k) := by
  obtain ⟨_, _, et, ht, _⟩ := B2A.run_body n k
  have h := congrArg (fun s : Word.State k (1 * n + ksB2ARand n k) =>
    countOps s.program (fun op => !op.IsXorAffine)) (congrArg Prod.snd et)
  exact h.trans (ht.cost.trans (Nat.zero_add _))

/-- Gate overhead relative to the reverse conversion. -/
theorem ksB2A_size_add (n k : ℕ) :
    (ksB2A n k).size = (ksCgvA2B n k).size + 2 * (ksB2ALayers n * (n - 1)) := by
  rw [ksB2A_size, ksCgvA2B_size, ksB2AGates, ksCgvGates]
  ring

/-- Gate count as a function of the share count and prefix round count. -/
theorem ksB2A_size_eq (n k : ℕ) :
    (ksB2A n k).size = (n - 1) * (6 * n ^ 2 + 3 * n + 1 + 2 * ksB2ALayers n +
      (ksRounds k - 1) * (9 * n ^ 2 - 3 * n)) + 1 := by
  rw [ksB2A_size_add, ksCgvA2B_size_eq]
  ring

/-- Exact number of random words, including the layers before recombination. -/
theorem ksB2A_randCount_eq (n k : ℕ) :
    (ksB2A n k).randCount =
      (n - 1) * (n + ksB2ALayers n + (3 * ksRounds k - 1) * (n * (n - 1) / 2)) := by
  rw [ksB2A_randCount, ksB2ARand, ksCgvRand_eq]
  ring

private theorem layers_le (n : ℕ) : ksB2ALayers n ≤ n := by
  unfold ksB2ALayers
  split <;> omega

/-- Uniform cubic and logarithmic upper bound on gates. -/
theorem ksB2A_size_le (n k : ℕ) :
    (ksB2A n k).size ≤ 13 * n ^ 3 * (Nat.clog 2 k + 1) + 1 := by
  have le : ksB2ALayers n * (n - 1) ≤ n ^ 3 * (Nat.clog 2 k + 1) := by
    refine (Nat.mul_le_mul (layers_le n) (Nat.sub_le n 1)).trans ?_
    rw [← pow_two]
    by_cases h : n = 0
    · simp [h]
    exact (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 3)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have h := ksCgvA2B_size_le n k
  rw [Nat.mul_assoc 11] at h
  rw [ksB2A_size_add, Nat.mul_assoc 13]
  omega

/-- Uniform cubic and logarithmic upper bound on the tape length. -/
theorem ksB2A_randCount_le (n k : ℕ) :
    (ksB2A n k).randCount ≤ 5 * n ^ 3 * (Nat.clog 2 k + 1) := by
  let l := Nat.clog 2 k + 1
  have h : ksRounds k ≤ l := by
    have := Nat.clog_mono_right 2 (Nat.sub_le k 1)
    unfold ksRounds l
    omega
  have hp : n * (n - 1) / 2 ≤ n ^ 2 :=
    (Nat.div_le_self _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le n 1))
  have hn : n ≤ n ^ 2 * l :=
    (Nat.le_self_pow (by decide) n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hm := Nat.mul_le_mul (show 3 * ksRounds k - 1 ≤ 3 * l by omega) hp
  rw [show 3 * l * n ^ 2 = 3 * (n ^ 2 * l) by ring] at hm
  have := layers_le n
  rw [ksB2A_randCount_eq]
  calc
    _ ≤ n * (5 * (n ^ 2 * l)) := Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    _ = 5 * n ^ 3 * l := by ring

private theorem growth_add {f : ℕ → ℕ} (h : IsThetaAtTop f (fun k => Nat.log 2 k)) (c : ℕ) :
    IsThetaAtTop (fun k => f k + c) (fun k => Nat.log 2 k) := by
  refine ⟨IsBigOAtTop.add h.1 ?_, IsBigOAtTop.trans h.2 (isBigOAtTop_of_le
    (fun k => Nat.le_add_right (f k) c))⟩
  refine (isBigOAtTop_iff _ _).mpr ⟨c, 2, fun k hk => Nat.le_mul_of_pos_right _ ?_⟩
  exact Nat.log_pos (by decide) hk

/-- At fixed share count at least two, gate cost grows as log k. -/
theorem ksB2A_size_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (ksB2A n k).size) (fun k => Nat.log 2 k) := by
  simp only [ksB2A_size_add]
  exact growth_add (ksCgvA2B_size_isThetaAtTop n hn) _

/-- At fixed share count at least two, tape length grows as log k. -/
theorem ksB2A_randCount_isThetaAtTop (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (ksB2A n k).randCount) (fun k => Nat.log 2 k) :=
  growth_add (ksCgvA2B_randCount_isThetaAtTop n hn) (ksB2ALayers n * (n - 1))

/-- At every fixed width, gate cost grows as the cube of the share count. -/
theorem ksB2A_size_cubic (k : ℕ) :
    IsThetaAtTop (fun n => (ksB2A n k).size) (fun n => n ^ 3) := by
  rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
  constructor
  · refine ⟨13 * (Nat.clog 2 k + 1) + 1, 1, fun n hn => (ksB2A_size_le n k).trans ?_⟩
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hn) _
  · refine ⟨1, 2, fun n hn => ?_⟩
    rw [ksB2A_size_eq, one_mul]
    calc
      _ ≤ (n - 1) * 6 * n ^ 2 := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        rw [Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)

/-- At every fixed width, tape length grows as the cube of the share count. -/
theorem ksB2A_randCount_cubic (k : ℕ) :
    IsThetaAtTop (fun n => (ksB2A n k).randCount) (fun n => n ^ 3) := by
  rw [isThetaAtTop_iff, isBigOAtTop_iff, isBigOAtTop_iff]
  constructor
  · refine ⟨5 * (Nat.clog 2 k + 1), 0, fun n _ => ?_⟩
    rw [Nat.mul_right_comm]
    exact ksB2A_randCount_le n k
  · refine ⟨4, 2, fun n hn => ?_⟩
    have hp := ISW.pairs_count n
    rw [CGV.pairs_length] at hp
    have h := one_le_ksRounds k
    have hn' : n ≤ 2 * (n - 1) := by omega
    rw [ksB2A_randCount_eq]
    calc
      _ = n * (n * n) := by ring
      _ ≤ 2 * (n - 1) * (n * (2 * (n - 1))) :=
        Nat.mul_le_mul hn' (Nat.mul_le_mul_left _ hn')
      _ = 4 * ((n - 1) * (n * (n - 1))) := by ring
      _ ≤ _ := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        conv_lhs => rw [← hp]
        exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ 3 * ksRounds k - 1)).trans
          (Nat.le_add_left _ _)

end Masking.PINIConv
