/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.TreeBounds

/-!
# Finite sums for arbitrary share counts

At depth `j` the `2 ^ j` blocks have sizes differing by at most one.
The remainder counts the larger blocks. Empty and singleton blocks
contribute zero, including blocks below leaves of the tree.
-/

@[expose] public section

namespace Masking.PINIModQ

open PINIConv

/-- Charge an internal block only. -/
def charge (f : ℕ → ℕ) (n : ℕ) : ℕ := if 2 ≤ n then f n else 0

/-- Sum of local charges over `p` blocks differing by at most one share. -/
def layer (f : ℕ → ℕ) (n p : ℕ) : ℕ :=
  (p - n % p) * charge f (n / p) + (n % p) * charge f (n / p + 1)

/-- A nonrecursive formula for all the internal nodes of the midpoint split. -/
def byLevel (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.clog 2 n), layer f n (2 ^ j)

private theorem layer_eq (f : ℕ → ℕ) (p a b : ℕ) (hp : 0 < p) (hb : b ≤ p) :
    layer f (b + p * a) p = (p - b) * charge f a + b * charge f (a + 1) := by
  rcases hb.eq_or_lt with rfl | lt
  · rw [show b + b * a = 0 + b * (a + 1) by ring]
    simp [layer, Nat.mul_div_cancel_left _ hp]
  rw [layer, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp, Nat.mod_eq_of_lt lt,
    Nat.div_eq_of_lt lt, Nat.zero_add]

private theorem layer_split (f : ℕ → ℕ) (n p : ℕ) (hp : 0 < p) :
    layer f n (2 * p) = layer f (n / 2) p + layer f (n - n / 2) p := by
  let a := n / (2 * p)
  let b := n % (2 * p)
  have nb : n = b + 2 * p * a := (Nat.mod_add_div n (2 * p)).symm
  have lt : b < 2 * p := Nat.mod_lt _ (by omega)
  have split : n = b + 2 * (p * a) := nb.trans (by ring)
  have e : n / 2 = b / 2 + p * a := by omega
  have e' : n - n / 2 = b - b / 2 + p * a := by omega
  rw [e', e, nb, layer_eq _ (2 * p) _ _ (by omega) lt.le,
    layer_eq _ p _ _ hp (by omega), layer_eq _ p _ _ hp (by omega)]
  rw [show 2 * p - b = (p - b / 2) + (p - (b - b / 2)) by omega,
    Nat.add_mul, Nat.add_add_add_comm ((p - b / 2) * _) (b / 2 * _),
    ← Nat.add_mul (b / 2), Nat.add_sub_of_le (Nat.div_le_self b 2)]

/-- Sum by depth instead of recurring on the two children. -/
theorem treeSum_byLevel (f : ℕ → ℕ) (n : ℕ) : Rec.treeSum f n = byLevel f n := by
  suffices aux : ∀ m i : ℕ, i ≤ 2 ^ m →
      Rec.treeSum f i = ∑ j ∈ Finset.range m, layer f i (2 ^ j) from
    aux _ _ (Nat.le_pow_clog (by decide) _)
  intro m
  induction m with
  | zero =>
    intro i hi
    rw [pow_zero] at hi
    simp [Rec.treeSum_leaf f (show i < 2 by omega)]
  | succ m ih =>
    intro i hi
    rw [pow_succ] at hi
    have root : Rec.treeSum f i = Rec.treeSum f (i / 2) + Rec.treeSum f (i - i / 2) +
        charge f i := by
      by_cases h : 2 ≤ i
      · rw [Rec.treeSum_split _ h, charge, ite_eq_left h]
      rw [Rec.treeSum_leaf _ (by omega), Rec.treeSum_leaf _ (by omega),
        Rec.treeSum_leaf _ (by omega), charge, ite_eq_right h]
    rw [root, ih _ (by omega), ih _ (by omega), Finset.sum_range_succ', pow_zero,
      ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [pow_succ', layer_split _ _ _ (by positivity)]
    · simp [layer, Nat.mod_one]

/-- Exact cost of changing the modulus in the addition. -/
theorem addQ_difference (n k q : ℕ) :
    (addQ n k q).size = (PINIJoined.compactAdd n k).size +
      (10 * n ^ 2 + 2 * n + 2 + (ksRounds k - 1) * (7 * n ^ 2 - 2 * n)) ∧
    (addQ n k q).randCount = (PINIJoined.compactAdd n k).randCount +
      (3 * ksRounds k + 1) * (n * (n - 1) / 2) := by
  rw [addQ, seqCircuit_size, seqCircuit_randCount, (reduceQ_cost_eq n k q).1,
    (reduceQ_cost_eq n k q).2]
  exact ⟨rfl, rfl⟩

/-- Exact extra costs for every share count, using finite sums with no recurrence. -/
theorem recA2BQ_difference (n k q : ℕ) :
    (recA2BQ n k q).size = (recA2B n k).size + byLevel (extraGates k) n ∧
    (recA2BQ n k q).randCount = (recA2B n k).randCount + byLevel (Rec.words k) n := by
  rw [recA2BQ_size_difference, recA2BQ_randCount_double, two_mul, ← treeSum_byLevel,
    ← treeSum_byLevel]
  exact ⟨rfl, rfl⟩

/-- At a power of two the extra gates have a polynomial expression in size and height. -/
theorem recA2BQ_difference_pow (m k q : ℕ) :
    (recA2BQ (2 ^ m) k q).size = (recA2B (2 ^ m) k).size +
      ((10 + 5 * (ksRounds k - 1)) * (2 * 2 ^ m * (2 ^ m - 1)) + 2 * (m * 2 ^ m) -
        (ksRounds k - 1) * (m * 2 ^ m)) := by
  let f (i : ℕ) := 10 * i ^ 2 + (ksRounds k - 1) * (5 * i ^ 2 - i)
  have step (i : ℕ) : extraGates k i = f i + (id i + id i) := by unfold extraGates f; simp; omega
  have e (i : ℕ) : 1 * f i + (ksRounds k - 1) * i =
      (10 + 5 * (ksRounds k - 1)) * i ^ 2 + 0 := by
    have : i ≤ i ^ 2 := Nat.le_self_pow (by decide) _
    unfold f
    rw [one_mul, Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    ring
  rw [recA2BQ_size_difference, treeSum_plus step,
    treeSum_plus (f := fun i => id i + id i) (g := id) (h := id) (fun _ => rfl),
    treeSum_id_pow]
  have := Rec.treeSum_pow f _ _ _ _ e m
  rw [one_mul, zero_mul, Nat.add_zero] at this
  omega

end Masking.PINIModQ
