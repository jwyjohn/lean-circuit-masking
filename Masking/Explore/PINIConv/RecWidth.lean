/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecB2ACost
public import Masking.Explore.PINIConv.B2AComparison

/-!
# Width limits against BCZ and Coron

Each internal node pays for one addition. The B2A pays for one more
addition at the root. Summing their increments gives the cost of one
more prefix round for the entire circuit.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Rec

private theorem affine (f g h : ℕ → ℕ) (q : ℕ) (he : ∀ i, f i = g i + q * h i) (n : ℕ) :
    treeSum f n = treeSum g n + q * treeSum h n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [treeSum_split _ hn, treeSum_split g hn, treeSum_split h hn,
        ih (n / 2) (by omega), ih (n - n / 2) (by omega), he]
      ring
    · simp [treeSum_leaf _ (show n < 2 by omega)]

/-- Cost of one further round at every addition of the balanced B2A. -/
def step (cost : ℕ → ℕ) (n : ℕ) : ℕ :=
  if 2 ≤ n then treeSum cost n + cost n else 0

/-- Extra gates for one further round. -/
def gateStep := step (fun i => 9 * i ^ 2 - 3 * i)

/-- Extra random words for one further round. -/
def randStep := step (fun i => 3 * (i * (i - 1) / 2))

/-- Gate count as a function of the number of rounds after the first. -/
theorem gate_affine (n k : ℕ) :
    recB2AGates n k = recB2AGates n 1 + (ksRounds k - 1) * gateStep n := by
  by_cases hn : 2 ≤ n
  · have h (i : ℕ) : gates k i = gates 1 i + (ksRounds k - 1) * (9 * i ^ 2 - 3 * i) := by
      rw [gates, gates, ksAddGates_eq, ksAddGates_eq, show ksRounds 1 = 1 by decide]
      omega
    simp only [recB2AGates, ite_eq_left hn, recA2BGates, gateStep, step, ksAddGates_eq]
    rw [affine _ _ (fun i => 9 * i ^ 2 - 3 * i) _ h, show ksRounds 1 = 1 by decide,
      Nat.sub_self, zero_mul]
    ring
  · simp [recB2AGates, gateStep, step, hn]

/-- Tape length as a function of the number of rounds after the first. -/
theorem rand_affine (n k : ℕ) :
    recB2ARand n k = recB2ARand n 1 + (ksRounds k - 1) * randStep n := by
  by_cases hn : 2 ≤ n
  · have r := one_le_ksRounds k
    have h (i : ℕ) : words k i = words 1 i + (ksRounds k - 1) * (3 * (i * (i - 1) / 2)) := by
      rw [words_eq, words_eq, show ksRounds 1 = 1 by decide, ← Nat.mul_assoc, ← Nat.add_mul]
      congr 1
      omega
    simp only [recB2ARand, ite_eq_left hn, recA2BRand, randStep, step, ksAddRand_eq _ _ r,
      ksAddRand_eq _ _ (one_le_ksRounds 1)]
    rw [affine _ _ (fun i => 3 * (i * (i - 1) / 2)) _ h, show ksRounds 1 = 1 by decide,
      show 3 * ksRounds k - 1 = 2 + (ksRounds k - 1) * 3 by omega]
    ring
  · simp [recB2ARand, randStep, step, hn]

end Rec

/-- Exact gate saving condition against BCZ. -/
theorem recB2A_size_lt_bczB2A_iff (n k : ℕ) :
    (recB2A n k).size < (bczB2A n k).size ↔
      B2A.WidthFits (recB2AGates n 1) (Rec.gateStep n) (bczGates n + 1) k := by
  rw [recB2A_size, bczB2A_size, Rec.gate_affine, B2A.widthFits_iff]

/-- Exact gate saving condition against Coron. -/
theorem recB2A_size_lt_coronB2A_iff (n k : ℕ) :
    (recB2A n k).size < (coronB2A n k).size ↔
      B2A.WidthFits (recB2AGates n 1) (Rec.gateStep n) (coronGates n + 1) k := by
  rw [recB2A_size, coronB2A_size, Rec.gate_affine, B2A.widthFits_iff]

/-- Exact random word saving condition against BCZ. -/
theorem recB2A_randCount_lt_bczB2A_iff (n k : ℕ) :
    (recB2A n k).randCount < (bczB2A n k).randCount ↔
      B2A.WidthFits (recB2ARand n 1) (Rec.randStep n) (bczRand n) k := by
  rw [recB2A_randCount, bczB2A_randCount, Rec.rand_affine, B2A.widthFits_iff]

/-- Exact random word saving condition against Coron. -/
theorem recB2A_randCount_lt_coronB2A_iff (n k : ℕ) :
    (recB2A n k).randCount < (coronB2A n k).randCount ↔
      B2A.WidthFits (recB2ARand n 1) (Rec.randStep n) (coronRand n) k := by
  rw [recB2A_randCount, coronB2A_randCount, Rec.rand_affine, B2A.widthFits_iff]

end Masking.PINIConv
