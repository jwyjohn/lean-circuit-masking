/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RegisterErasure
public import Masking.Explore.PINIConv.SparseA2B
public import Masking.Explore.PINIConv.DirectBounds
public import Masking.Explore.PINIMixed.IntervalCosts

/-!
# An ordinary A2B tree with two random words per pair per round

Erase the registers of the interval tree. Its PINI products need one
word per unordered pair. The initial generate product and the final
generate update each use one product. Each other round uses two.
-/

@[expose] public section

namespace Masking.PINIConv

open PINIMixed PINIMixed.Pipeline Direct

/-- A word circuit built from the interval tree with register aliases. -/
def pairRecA2B (n k : ℕ) : Rec.Circuit n k :=
  eraseRegisters (robustRecA2B n k)

/-- All outputs exist and all input ports occur. -/
theorem pairRecA2B_valid (n k : ℕ) :
    (pairRecA2B n k).WellFormed ∧ (pairRecA2B n k).Complete :=
  eraseRegisters_valid _ (robustRecA2B_valid n k)

/-- The XOR of the outputs is the sum of the inputs on every tape. -/
theorem pairRecA2B_implements (n k : ℕ) :
    Implements ((pairRecA2B n k).toGadget (wordInterp k))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s) :=
  eraseRegisters_implements (robustRecA2B_implements n k)

/-- Ordinary PINI at every order, including orders above the share count. -/
theorem pairRecA2B_isPINI (n k t : ℕ) :
    IsPINI ((pairRecA2B n k).toGadget (wordInterp k)) t :=
  eraseRegisters_isPINI (robustRecA2B_isRobustPINI n k t)

/-- Ordinary probing security on private arithmetic inputs. -/
theorem pairRecA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((pairRecA2B (n+1) k).toGadget (wordInterp k))
      (addEncoding (n+1) (BitVec k)) n :=
  (pairRecA2B_isPINI _ _ n).isNI.isProbingSecure (addEncoding_isPrivate n (BitVec k))

/-- Count the operand refresh, initial product, intermediate rounds and final product.
The second merge uses only products. -/
theorem merge_random_words (n k : ℕ) :
    let p := n * (n - 1) / 2
    let m := ksRounds k - 1
    Direct.words k n = p + p + m * (p + p + p) + p ∧
    Merge.words k n = p + m * (p + p) + p := by
  dsimp only
  rw [Direct.words_eq, Merge.words, Prefix.addWords, Product.pairs]
  generalize h : ksRounds k - 1 = m
  have := one_le_ksRounds k
  rw [show ksRounds k = m + 1 by omega]
  constructor <;> ring

/-- Exact standard gate and tape counts, including odd splits. -/
theorem pairRecA2B_cost (n k : ℕ) :
    (pairRecA2B n k).size = 20 * ksRounds k * pairCount n + 7 * ksRounds k * mass n ∧
    (pairRecA2B n k).randCount = 2 * ksRounds k * pairCount n := by
  have sq : Interval.squares n = 2 * pairCount n + mass n := by
    unfold Interval.squares
    rw [tree_poly 2 1 0 (fun i => by simp [Rec.pairs])]
    simp
  obtain ⟨a,b,c,_⟩ := robustRecA2B_cost n k
  obtain ⟨e,f⟩ := eraseRegisters_cost _ (robustRecA2B_marks n k)
  rw [a,b] at e
  rw [c] at f
  have H := Interval.totals n k
  dsimp only [Interval.lengths] at H
  rw [sq, tree_mass] at H
  unfold pairRecA2B
  ring_nf at H ⊢
  omega

/-- The interval products save exactly one third of either direct tape. -/
theorem pairRecA2B_savings (n k : ℕ) :
    3 * (pairRecA2B n k).randCount = 2 * (piniRecA2B n k).randCount ∧
    3 * (pairRecA2B n k).randCount = 2 * (sparseRecA2B n k).randCount ∧
    ((pairRecA2B n k).randCount < (piniRecA2B n k).randCount ↔ 2 ≤ n) := by
  rw [(sparseRecA2B_savings n k).2, (pairRecA2B_cost n k).2, piniRecA2B_randCount_eq,
    Nat.mul_assoc 2 (ksRounds k), Nat.mul_assoc 3 (ksRounds k), ← pair_pos n,
    ← Nat.mul_pos_iff_of_pos_left (one_le_ksRounds k)]
  omega

/-- Saving tape costs additional gates exactly at nontrivial share counts. -/
theorem pairRecA2B_gates (n k : ℕ) :
    (pairRecA2B n k).size + (n - 1) = (piniRecA2B n k).size +
      6 * ksRounds k * pairCount n + 2 * (ksRounds k - 1) * mass n ∧
    ((piniRecA2B n k).size < (pairRecA2B n k).size ↔ 2 ≤ n) := by
  have hr := one_le_ksRounds k
  constructor
  · rw [(pairRecA2B_cost n k).1, piniRecA2B_size_eq]
    generalize h : ksRounds k - 1 = m
    rw [show ksRounds k = m + 1 by omega]
    ring
  rw [(pairRecA2B_cost n k).1, piniRecA2B_size_eq]
  by_cases h : 2 ≤ n
  · have hp : n - 1 ≤ pairCount n := by
      have := root_le n h
      have := Nat.mul_le_mul_right (n - 1) h
      omega
    have := Nat.mul_le_mul_right (pairCount n) (show 14 * ksRounds k + 2 ≤ 20 * ksRounds k by omega)
    rw [Nat.add_mul] at this
    have := Nat.mul_le_mul_right (mass n) (show 5 * ksRounds k + 2 ≤ 7 * ksRounds k by omega)
    omega
  have hp : pairCount n = 0 := by have := pair_pos n; omega
  have hm : mass n = 0 := by rw [← tree_mass, Rec.treeSum_leaf _ (by omega)]
  simp [hp, hm, h]

/-- Uniform bounds on the tape with a matching quadratic lower bound for two or more shares. -/
theorem pairRecA2B_tape_bounds : Rec.Bounds (fun n k => (pairRecA2B n k).randCount) 2 := by
  constructor
  · intro n k
    rw [(pairRecA2B_cost n k).2]
    exact Nat.mul_le_mul_left _ (by have := Direct.squares n; omega)
  intro n k hn
  have := root_le n hn
  have := Rec.pairs n
  have : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
  rw [(pairRecA2B_cost n k).2, Nat.mul_assoc 2, Nat.mul_left_comm 2 (ksRounds k),
    Nat.mul_left_comm 2 (ksRounds k)]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Uniform bounds on the gate count with a matching lower bound for two or more shares. -/
theorem pairRecA2B_gate_bounds : Rec.Bounds (fun n k => (pairRecA2B n k).size) 20 := by
  constructor
  · intro n k
    have h := Nat.mul_le_mul_left (10 * ksRounds k) (Direct.squares n)
    have h' := Nat.mul_le_mul_right (mass n) (show 7 * ksRounds k ≤ 10 * ksRounds k by omega)
    rw [(pairRecA2B_cost n k).1]
    ring_nf at h h' ⊢
    omega
  intro n k hn
  have := (pairRecA2B_gates n k).2.mpr hn
  have := Direct.gates.lower n k hn
  omega

/-- Gate and random word bounds in terms of the width. -/
theorem pairRecA2B_le (n k : ℕ) :
    (pairRecA2B n k).size ≤ 20 * n ^ 2 * (Nat.clog 2 k + 1) ∧
    (pairRecA2B n k).randCount ≤ 2 * n ^ 2 * (Nat.clog 2 k + 1) :=
  ⟨pairRecA2B_gate_bounds.le n k, pairRecA2B_tape_bounds.le n k⟩

end Masking.PINIConv
