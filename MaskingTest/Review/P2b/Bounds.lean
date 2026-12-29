/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.KSComparison
import Masking.Explore.PINIConv.LogA2B

/-!
# Carry windows and circuit costs for prefix addition

The kernel checks the bound for the word recurrence and the examples for actual circuits.
The guards evaluate the builders and their programs.
-/

namespace MaskingTest.Review.P2b

open Masking Masking.PINIConv

private theorem propagate_ones (k r i : ℕ) (lo : 2 ^ r ≤ i) (hi : i < k) :
    (ksP (BitVec.allOnes k) 1#k r).getLsbD i = true := by
  induction r generalizing i with
  | zero =>
    have hn : i ≠ 0 := by omega
    rw [ksP, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_one]
    simp [hi, hn]
  | succ r ih =>
    rw [pow_succ] at lo
    have h : ¬ i < 2 ^ r := by omega
    rw [ksP, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      ih i (by omega) hi, ih (i - 2 ^ r) (by omega) (by omega)]
    simp [hi, h]

/-- The window bound is exact for the word recurrence, including zero rounds. -/
theorem add_eq_xor_ksG_iff (k r : ℕ) :
    (∀ x y : BitVec k, x + y = x ^^^ y ^^^ (ksG x y r <<< 1)) ↔ k ≤ 2 ^ r + 1 := by
  refine ⟨fun h => ?_, fun hk x y => add_eq_xor_ksG x y r hk⟩
  by_contra! hk
  have hc : BitVec.carry 1 (BitVec.allOnes k) 1#k false = true := by
    rw [carry_succ_eq_majority, BitVec.getLsbD_allOnes, BitVec.getLsbD_one]
    simp [(Nat.succ_pos _).trans hk]
  have e := congrArg (fun v : BitVec k => v.getLsbD (2 ^ r + 1)) (h (BitVec.allOnes k) 1#k)
  rw [getLsbD_add_eq_carry _ _ _ hk, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    Bool.xor_right_inj, BitVec.getLsbD_shiftLeft,
    carry_eq_ksG_xor _ _ r (2 ^ r) (by omega),
    propagate_ones k r _ le_rfl (by omega), Nat.add_sub_cancel_left, hc] at e
  simp [hk] at e

/-- The standard round count is the least positive count that suffices for all word pairs. -/
theorem ksRounds_le_iff (k r : ℕ) :
    ksRounds k ≤ r ↔ 1 ≤ r ∧ ∀ x y : BitVec k, x + y = x ^^^ y ^^^ (ksG x y r <<< 1) := by
  rw [add_eq_xor_ksG_iff, ksRounds, max_le_iff, Nat.clog_le_iff_le_pow (by decide),
    Nat.sub_le_iff_le_add, and_comm]

/-- The circuit always executes the final generate update. -/
theorem ksAdd_zero_eq_one (n k : ℕ) : ksAdd n k 0 = ksAdd n k 1 := rfl

-- Equal initial generate words can give different final generate words.
example :
    ksG 1#3 1#3 0 = ksG 3#3 1#3 0 ∧ ksG 1#3 1#3 1 ≠ ksG 3#3 1#3 1 := by decide

-- With one round, the caller's zero wire has no effect on the program.
example (k N base z z' : ℕ) (xs ys : List WireId) :
    ksAddM (k := k) (inputCount := N) base z 1 xs ys = ksAddM base z' 1 xs ys := rfl

-- The allocation count can match even when the supplied base selects the share port.
private def overlap : BuildM (wordSignature 1) 2 (List (List WireId)) := do
  let w ← freshRand 0
  pure [[w]]

example : MaskedCircuit.buildOk 1 1 1 1 1 overlap = true ∧ overlap.run'.1 = [[0]] :=
  ⟨rfl, rfl⟩

example :
    ((MaskedCircuit.build 1 1 1 1 1 overlap).toGadget (wordInterp 1)).output
      ![![0]] ![1] 0 0 = 0 := rfl

example (n : ℕ) : Implements ((ksAdd n 3 0).toGadget (wordInterp 3)) (xorEncoding n 3)
    (xorEncoding n 3) (fun s _ => s 0 + s 1) :=
  ksAdd_implements n 3 1 (by decide) (by decide)

example (k R : ℕ) : Implements ((ksAdd 0 k R).toGadget (wordInterp k)) (xorEncoding 0 k)
    (xorEncoding 0 k) (fun s _ => s 0 + s 1) := by
  intro x ρ i
  simp [xorEncoding, xorSum_zero]

example : ¬ Implements ((ksAdd 2 4 1).toGadget (wordInterp 4)) (xorEncoding 2 4)
    (xorEncoding 2 4) (fun s _ => s 0 + s 1) := by
  intro h
  have e := h ![![15, 0], ![1, 0]] (fun _ => 0) 0
  exact absurd e (by decide +kernel)

private def overflow (n k r : ℕ) : BitVec k :=
  let x : Fin 2 → Fin n → BitVec k := fun i j =>
    if j.val = 0 then (if i.val = 0 then BitVec.allOnes k else 1) else 0
  let y := ((ksAdd n k r).toGadget (wordInterp k)).output x (fun _ => 0)
  xorSum (y 0)

#guard [1, 2, 3].all fun n => (List.range 20).all fun k =>
  let r := ksRounds k
  overflow n k r == 0 && ((overflow n k (r - 1) == 0) == (k ≤ 3))

#guard overflow 2 4 1 == 8
#guard (ksSecAdd 1 7).size == 21 && (secAdd 1 7).size == 22

private def checkCosts (n k : ℕ) : Bool :=
  let r := ksRounds k
  let p := n * (n - 1) / 2
  let a := 6 * n ^ 2 + n + 1 + (r - 1) * (9 * n ^ 2 - 3 * n)
  let m := 3 * r - 1
  let add := ksSecAdd n k
  let conv := ksCgvA2B n k
  let widths := k == 3 || k == 5 || k == 8 || k == 9 || (k == 10 && n == 2) || k ≥ 11
  MaskedCircuit.buildOk 2 n n 1 add.randCount (ksAddBody n k r) &&
    MaskedCircuit.buildOk 1 n n 1 conv.randCount (ksCgvA2BBody n k) &&
    add.size == a + 1 && add.randCount == m * p && add.xorNonlinearCount == m * n ^ 2 &&
    conv.size == (n - 1) * (2 * n + a) + 1 && conv.randCount == (n - 1) * (n + m * p) &&
    conv.xorNonlinearCount == (n - 1) * m * n ^ 2 &&
    (n < 2 || (decide (add.size < (secAdd n k).size) == widths)) &&
    (decide (conv.size < (cgvA2B n k).size) == (n ≥ 2 && widths))

#guard (List.range 5).all fun n =>
  (List.range 13 ++ [16, 17, 18, 31, 32, 33, 34]).all (checkCosts n)

/-- The constants in the two gate bounds are independent of both parameters. -/
theorem ksSecAdd_size_bounds (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    3 * n ^ 2 * Nat.log 2 k ≤ (ksSecAdd n k).size ∧
    (ksSecAdd n k).size ≤ 18 * n ^ 2 * Nat.log 2 k := by
  have hp : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
  have e := Nat.sub_add_cancel (one_le_ksRounds k)
  rw [ksSecAdd_size_eq]
  constructor
  · calc
      _ ≤ 3 * n ^ 2 * (2 * ksRounds k) := Nat.mul_le_mul_left _ (log_le_ksRounds k)
      _ = 6 * n ^ 2 + (ksRounds k - 1) * (6 * n ^ 2) := by
        rw [Nat.add_comm (6 * n ^ 2), ← Nat.succ_mul, Nat.succ_eq_add_one, e]
        ring
      _ ≤ _ := Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
  · calc
      _ ≤ 9 * n ^ 2 + (ksRounds k - 1) * (9 * n ^ 2) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = 9 * n ^ 2 * ksRounds k := by
        rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, e, Nat.mul_comm]
      _ ≤ 9 * n ^ 2 * (2 * Nat.log 2 k) := Nat.mul_le_mul_left _ (ksRounds_le k hk)
      _ = _ := by ring

/-- With two shares the specialized SNI circuit saves gates and uses at most as many words. -/
theorem ksCgvA2B_two_cost (k : ℕ) :
    (ksCgvA2B 2 k).size = (logA2B k).size + (2 * ksRounds k + 3) ∧
    (ksCgvA2B 2 k).randCount = (logA2B k).randCount + 3 * (ksRounds k - 1) := by
  have h := one_le_ksRounds k
  rw [ksCgvA2B_size_eq, ksCgvA2B_randCount_eq, logA2B_size, logA2B_randCount]
  norm_num
  omega

end MaskingTest.Review.P2b
