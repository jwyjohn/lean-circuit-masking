/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Execution
public import Masking.Complexity.LowerBound
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Log

/-!
# Exact costs and parameter choice

The generate word already accounts for one carry step. Each update accounts for
`2 ^ e` more. A chain of propagating bits witnesses the exact coverage threshold.
The minimum in this file ranges over the two parameters of `circuit` only.
-/

@[expose] public section

namespace Masking.A2BCostAlt

variable {k : ℕ}

/-- Boolean decoding of the output for arbitrary inputs. -/
theorem decoded (e m : ℕ) (a r γ : BitVec k) :
    (xorEncoding 2 k).decode (((circuit k e m).toGadget (wordInterp k)).output
      (fun _ => ![a,r]) (fun _ => γ) 0) =
      a ^^^ r ^^^ goubinU a r (m * 2 ^ e + 1) := by
  refine (congrArg (xorEncoding 2 k).decode
    (output k e m (fun _ => ![a,r]) (fun _ => γ))).trans ?_
  simp only [xorEncoding, xorSum_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ac_rfl

private theorem short_chain (n : ℕ) (hn : n + 1 < k) :
    (goubinU (BitVec.allOnes k) 1 n).getLsbD (n+1) = false := by
  induction n with
  | zero => simp [goubinU]
  | succ n ih =>
    have h := ih (by omega)
    rw [goubinU, BitVec.getLsbD_shiftLeft, Nat.add_sub_cancel, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, h]
    simp

/-- All ones plus one needs the full carry distance. -/
theorem short_incorrect (e m : ℕ) (hk : 2 + m * 2 ^ e < k) :
    (BitVec.allOnes k ^^^ 1 ^^^ goubinU (BitVec.allOnes k) 1 (m * 2 ^ e + 1)) ≠
      BitVec.allOnes k + 1 := by
  let n := m * 2 ^ e + 1
  have hi : n + 1 < k := by unfold n; omega
  have hz : BitVec.allOnes k + 1 = 0 := by
    rw [← BitVec.neg_one_eq_allOnes]
    simp
  intro he
  rw [hz] at he
  have eq := congrArg (fun w : BitVec k => w.getLsbD (n+1)) he
  change (BitVec.allOnes k ^^^ 1 ^^^ goubinU (BitVec.allOnes k) 1 n).getLsbD (n+1) =
    (0 : BitVec k).getLsbD (n+1) at eq
  rw [BitVec.getLsbD_xor, short_chain n hi] at eq
  simp [hi] at eq

/-- The exact condition for correctness on every input of width `k`. -/
theorem implements_iff (k e m : ℕ) :
    Implements ((circuit k e m).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s) ↔ k ≤ 2 + m * 2 ^ e := by
  refine ⟨fun h => ?_, implements k e m⟩
  by_contra! hk
  apply short_incorrect e m hk
  rw [← decoded e m _ _ 0, h]
  simp [addEncoding, Fin.sum_univ_two]

/-- The least number of updates for a given number of squarings. -/
def rounds (k e : ℕ) : ℕ := (k - 2) ⌈/⌉ (2 ^ e)

/-- The first exponent for which seven updates suffice. -/
def exponent (k : ℕ) : ℕ := Nat.clog 2 ((k - 2) ⌈/⌉ 7)

/-- The circuit with the least gate count in the family at width `k`. -/
def conversion (k : ℕ) := circuit k (exponent k) (rounds k (exponent k))

/-- The exact gate count of the selected circuit. -/
def gates (k : ℕ) : ℕ := 13 + 16 * exponent k + 5 * rounds k (exponent k)

/-- The coverage condition in terms of the number of updates. -/
theorem rounds_le_iff (k e m : ℕ) : rounds k e ≤ m ↔ k ≤ 2 + m * 2 ^ e := by
  rw [rounds, ceilDiv_le_iff_le_mul (Nat.two_pow_pos e), Nat.mul_comm]
  omega

/-- A squaring divides the number of updates by two and rounds up. -/
theorem rounds_succ (k e : ℕ) : rounds k (e+1) = (rounds k e + 1) / 2 := by
  have h (m : ℕ) : rounds k (e+1) ≤ m ↔ rounds k e ≤ m * 2 := by
    rw [rounds_le_iff, rounds_le_iff, pow_succ', Nat.mul_assoc]
  have h₁ := (h (rounds k (e+1))).mp le_rfl
  have h₂ := (h ((rounds k e + 1) / 2)).mpr (by omega)
  omega

/-- The threshold for the last useful squaring. -/
theorem exponent_le_iff (k e : ℕ) : exponent k ≤ e ↔ rounds k e ≤ 7 := by
  rw [exponent, Nat.clog_le_iff_le_pow (by decide : 1 < 2),
    ceilDiv_le_iff_le_mul (by decide : 0 < 7), rounds_le_iff]
  omega

private def price (k e : ℕ) := 13 + 16 * e + 5 * rounds k e

private theorem price_min (k e : ℕ) : price k (exponent k) ≤ price k e := by
  rcases le_total (exponent k) e with h | h
  · induction e, h using Nat.le_induction with
    | base => exact le_rfl
    | succ e he ih =>
      have h₇ := (exponent_le_iff k e).mp he
      exact ih.trans (by unfold price; rw [rounds_succ]; omega)
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ e he ih =>
      have h₇ : ¬ rounds k e ≤ 7 := fun hm =>
        Nat.not_le_of_lt he ((exponent_le_iff k e).mpr hm)
      exact ih.trans (by unfold price; rw [rounds_succ]; omega)

/-- The selected circuit has the stated gate count. -/
theorem conversion_size (k : ℕ) : (conversion k).size = gates k := size _ _ _

/-- The selected circuit is a well formed first order secure conversion. -/
theorem conversion_secure (k : ℕ) :
    IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 (conversion k) :=
  ⟨wellFormed _ _ _, implements _ _ _ ((rounds_le_iff _ _ _).mp le_rfl), isProbingSecure _ _ _⟩

/-- The minimum among all correct choices of the two parameters. -/
theorem optimal (k e m : ℕ)
    (h : Implements ((circuit k e m).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s)) : gates k ≤ (circuit k e m).size := by
  have hm := (rounds_le_iff _ _ _).mpr ((implements_iff k e m).mp h)
  rw [size]
  exact (price_min k e).trans (by unfold price; omega)

/-- A logarithmic upper bound. One update suffices at the indicated distance. -/
theorem logarithmic (k : ℕ) : gates k ≤ 18 + 16 * Nat.clog 2 (k - 2) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (k - 2)
  have hm : rounds k (Nat.clog 2 (k-2)) ≤ 1 := by
    rw [rounds_le_iff, one_mul]
    omega
  exact (price_min k (Nat.clog 2 (k-2))).trans (by unfold price; omega)

/-- With distance one the cost is at most `5 * k + 3` for `k ≥ 2`. -/
theorem linear (k : ℕ) (hk : 2 ≤ k) : gates k ≤ 5 * k + 3 := by
  have hm : rounds k 0 ≤ k - 2 := by rw [rounds_le_iff, pow_zero, mul_one]; omega
  exact (price_min k 0).trans (by unfold price; omega)

/-- The selected circuit strictly improves the library gate count for every `k ≥ 2`. -/
theorem smaller (k : ℕ) (hk : 2 ≤ k) : (conversion k).size < (goubinA2B k).size := by
  rw [conversion_size, goubinA2B_size k (by omega)]
  have := linear k hk
  omega

/-- An upper bound on the library minimum over all secure circuits. -/
theorem probingComplexity_le (k : ℕ) :
    probingComplexity (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s : Fin 1 → BitVec k => s) 1 MaskedCircuit.size ≤ (gates k : ℕ∞) := by
  rw [← conversion_size]
  exact minCost_le (conversion_secure k)

end Masking.A2BCostAlt
