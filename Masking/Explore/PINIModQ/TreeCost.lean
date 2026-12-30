/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RecA2B
public import Masking.Explore.PINIModQ.ConversionCosts
public import Masking.Explore.PINIConv.RecBounds

/-!
# Costs of the balanced residue conversion

Each node uses twice the tape of the corresponding word conversion.
The gate count includes one constant zero and one negative modulus.
-/

@[expose] public section

namespace Masking.PINIModQ

open PINIConv

/-- Local count including both expanded sharings. -/
theorem treeGates_eq (k q n : ℕ) :
    (treeAdder k q).nodeGates n = 18 * n ^ 2 + n + 2 +
      (ksRounds k - 1) * (2 * (7 * n ^ 2 - 2 * n)) := by
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  simp only [Rec.Adder.nodeGates, treeAdder, reduceGates_eq, prefixGates,
    Nat.mul_sub n n 1, Nat.mul_one, ← pow_two, Nat.mul_left_comm (ksRounds k - 1) 2]
  omega

/-- For `R = ksRounds k` the two refreshes use two blocks, the first prefix sum
uses `3*R - 1` blocks and the reduction uses `3*R + 1`. Each block has `n*(n-1)/2` words. -/
theorem treeWords_eq (k n : ℕ) :
    treeWords k n = (6 * ksRounds k + 2) * (n * (n - 1) / 2) := by
  have := one_le_ksRounds k
  rw [treeWords, reduceRand_eq, prefixRand, ksAddRand_eq _ _ (one_le_ksRounds k),
    ← Nat.add_mul, ← Nat.add_mul]
  congr 1
  omega

/-- The two subtrees and the modular merge account for every gate. -/
theorem recA2BQ_size_split (n k q : ℕ) (hn : 2 ≤ n) :
    (recA2BQ n k q).size = (recA2BQ (n / 2) k q).size +
      (recA2BQ (n - n / 2) k q).size + (18 * n ^ 2 + n + 2 +
        (ksRounds k - 1) * (2 * (7 * n ^ 2 - 2 * n))) := by
  rw [(recA2BQ_cost n k q).1, (recA2BQ_cost _ k q).1, (recA2BQ_cost _ k q).1,
    recA2BQGates, Rec.treeSum_split _ hn, treeGates_eq]
  rfl

/-- Each internal node allocates its own tape block. -/
theorem recA2BQ_randCount_split (n k q : ℕ) (hn : 2 ≤ n) :
    (recA2BQ n k q).randCount = (recA2BQ (n / 2) k q).randCount +
      (recA2BQ (n - n / 2) k q).randCount + (6 * ksRounds k + 2) * (n * (n - 1) / 2) := by
  rw [(recA2BQ_cost n k q).2, recA2BQRand, Rec.treeSum_split _ hn, treeWords_eq]
  rfl

/-- An additive identity at every split holds for the total costs. -/
theorem treeSum_plus {f g h : ℕ → ℕ} (e : ∀ i, f i = g i + h i) (n : ℕ) :
    Rec.treeSum f n = Rec.treeSum g n + Rec.treeSum h n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [Rec.treeSum_split f hn, Rec.treeSum_split g hn, Rec.treeSum_split h hn,
        ih (n / 2) (by omega), ih (n - n / 2) (by omega), e]
      omega
    · simp only [Rec.treeSum_leaf _ (show n < 2 by omega), Nat.add_zero]

/-- At every share count the modular tree takes exactly twice as many words. -/
theorem recA2BQ_randCount_double (n k q : ℕ) :
    (recA2BQ n k q).randCount = 2 * (recA2B n k).randCount := by
  rw [two_mul]
  exact treeSum_plus (f := treeWords k) (g := Rec.words k) (h := Rec.words k) (fun i => by
    rw [treeWords_eq, Rec.words_eq, ← Nat.add_mul]
    congr 1
    omega) n

/-- The sum of block lengths is the number of leaves times the height on a perfect tree. -/
theorem treeSum_id_pow (m : ℕ) : Rec.treeSum id (2 ^ m) = m * 2 ^ m := by
  induction m with
  | zero => simp [Rec.treeSum_leaf id (show 1 < 2 by decide)]
  | succ m ih =>
    have : 0 < 2 ^ m := by positivity
    rw [pow_succ, Rec.treeSum_split id (by omega), show 2 ^ m * 2 / 2 = 2 ^ m by omega,
      show 2 ^ m * 2 - 2 ^ m = 2 ^ m by omega, ih, id_eq]
    ring

/-- Closed gate count on powers of two. -/
theorem recA2BQ_size_pow (m k q : ℕ) :
    (recA2BQ (2 ^ m) k q).size =
      (18 + 14 * (ksRounds k - 1)) * (2 * 2 ^ m * (2 ^ m - 1)) + 2 * (2 ^ m - 1) +
        m * 2 ^ m - 4 * (ksRounds k - 1) * (m * 2 ^ m) := by
  let f (i : ℕ) := 18 * i ^ 2 + 2 + (ksRounds k - 1) * (2 * (7 * i ^ 2 - 2 * i))
  have step (i : ℕ) : (treeAdder k 0).nodeGates i = f i + id i := by
    rw [treeGates_eq, id_eq]
    unfold f
    omega
  have e (i : ℕ) : 1 * f i + 4 * (ksRounds k - 1) * i =
      (18 + 14 * (ksRounds k - 1)) * i ^ 2 + 2 := by
    have : i ≤ i ^ 2 := Nat.le_self_pow (by decide) _
    have h := Nat.sub_add_cancel (show 2 * i ≤ 7 * i ^ 2 by omega)
    have t := congrArg (fun a => (ksRounds k - 1) * (2 * a)) h
    unfold f
    rw [one_mul, Nat.add_assoc, show 4 * (ksRounds k - 1) * i =
      (ksRounds k - 1) * (2 * (2 * i)) by ring, ← Nat.mul_add, ← Nat.mul_add, t]
    ring
  rw [(recA2BQ_cost _ k q).1, recA2BQGates, treeSum_plus step, treeSum_id_pow,
    ← Rec.treeSum_pow f _ _ _ _ e m, one_mul]
  omega

/-- Closed tape length on powers of two. -/
theorem recA2BQ_randCount_pow (m k q : ℕ) :
    (recA2BQ (2 ^ m) k q).randCount =
      (3 * ksRounds k + 1) * (2 * 2 ^ m * (2 ^ m - 1) - m * 2 ^ m) := by
  have h := Rec.treeSum_pow (Rec.words k) (3 * ksRounds k + 1) (3 * ksRounds k + 1) 0 2
    (fun i => by rw [Rec.words_eq, Nat.mul_left_comm 2, ← Nat.mul_add, Rec.pairs]; rfl) m
  rw [recA2BQ_randCount_double, recA2B_randCount, recA2BRand, Nat.mul_sub]
  omega

end Masking.PINIModQ
