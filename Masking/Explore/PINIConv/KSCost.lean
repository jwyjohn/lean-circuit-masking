/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.KSExecution

/-!
# Cost of the prefix adder

The full rounds each use three ISW multiplications. The initial generate word and
the last round each use one. The standalone circuit has two constant gates.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

/-- Cost of the addition inside a program that already has a zero wire. -/
theorem ksAddGates_eq (n R : ℕ) :
    ksAddGates n R = 6 * n ^ 2 + n + 1 + (R - 1) * (9 * n ^ 2 - 3 * n) := by
  have h := iswGates_add n
  have e : 3 * iswGates n + 3 * n = 9 * n ^ 2 - 3 * n := by omega
  rw [ksAddGates, e]
  omega

/-- The random cost is one word per unordered pair in every multiplication. -/
theorem ksAddRand_eq (n R : ℕ) (hR : 1 ≤ R) :
    ksAddRand n R = (3 * R - 1) * (n * (n - 1) / 2) := by
  rw [ksAddRand, show 3 * R - 1 = 2 + (R - 1) * 3 by omega]
  ring

/-- Exact circuit size including the initial zero gate. -/
theorem ksSecAdd_size (n k : ℕ) : (ksSecAdd n k).size = ksAddGates n (ksRounds k) + 1 := by
  obtain ⟨_, _, _, et, ht, _⟩ := KS.run_body n k _ (one_le_ksRounds k) (le_two_pow_ksRounds k)
  simp [ksSecAdd, ksAdd, MaskedCircuit.build, et, ht.size, BuildState.empty]

/-- Closed formula for the number of gates. -/
theorem ksSecAdd_size_eq (n k : ℕ) :
    (ksSecAdd n k).size = 6 * n ^ 2 + n + 2 + (ksRounds k - 1) * (9 * n ^ 2 - 3 * n) := by
  rw [ksSecAdd_size, ksAddGates_eq]
  omega

/-- Exact number of declared random inputs. -/
theorem ksSecAdd_randCount (n k : ℕ) :
    (ksSecAdd n k).randCount = ksAddRand n (ksRounds k) := rfl

/-- Closed formula for the number of random words. -/
theorem ksSecAdd_randCount_eq (n k : ℕ) :
    (ksSecAdd n k).randCount = (3 * ksRounds k - 1) * (n * (n - 1) / 2) :=
  ksAddRand_eq _ _ (one_le_ksRounds k)

/-- The exact number of operations outside the XOR-affine basis. -/
theorem ksSecAdd_xorNonlinearCount (n k : ℕ) :
    (ksSecAdd n k).xorNonlinearCount = (3 * ksRounds k - 1) * n ^ 2 := by
  obtain ⟨_, _, _, et, ht, _⟩ := KS.run_body n k _ (one_le_ksRounds k) (le_two_pow_ksRounds k)
  have h := congrArg (fun s : Word.State k (2 * n + ksAddRand n (ksRounds k)) =>
    countOps s.program (fun op => !op.IsXorAffine)) (congrArg Prod.snd et)
  refine (h.trans (ht.cost.trans (Nat.zero_add _))).trans ?_
  have := one_le_ksRounds k
  rw [ksAddAnds, show 3 * ksRounds k - 1 = 2 + (ksRounds k - 1) * 3 by omega]
  ring

/-- The gate count is quadratic in the share count and logarithmic in the width. -/
theorem ksSecAdd_size_le (n k : ℕ) (hn : 1 ≤ n) :
    (ksSecAdd n k).size ≤ 9 * n ^ 2 * (Nat.clog 2 k + 1) := by
  have h₁ : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
  have h₂ : ksRounds k - 1 ≤ Nat.clog 2 k := by
    have := Nat.clog_mono_right 2 (Nat.sub_le k 1)
    unfold ksRounds
    omega
  rw [ksSecAdd_size_eq, Nat.mul_succ, Nat.add_comm (_ * Nat.clog _ _), Nat.mul_comm (ksRounds k - 1)]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (Nat.sub_le _ _) h₂)

end Masking.PINIConv
