/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Balanced
public import Masking.Explore.PINIConv.WordSaving

/-!
# Gate and tape minima over the split rules

The dense and tape costs depend only on the total size of a node.
The sparse gate cost omits one initial XOR for each left index.
-/

@[expose] public section

namespace Masking.PINIConv

open Rec Direct

namespace Split

private def p (i : ℕ) := i * (i-1) / 2

private theorem inc (i : ℕ) : p (i+1) = p i + i := by
  have e := Rec.pairs i
  have d := Rec.pairs (i+1)
  rw [show (i+1)^2 = i^2 + 2*i + 1 by ring] at d
  unfold p
  omega

private theorem quadratic {f : ℕ → ℕ} (a b c : ℕ)
    (hf : ∀ i, f i = a * p i + b * i + c) (i : ℕ) :
    f (i+1) + f (i+1) + a = f i + f (i+2) := by
  simp only [hf, show i+2 = i+1+1 by rfl, inc]
  ring

private theorem uniform {f : ℕ → ℕ} (a b c : ℕ) (ha : 0 < a)
    (hf : ∀ i, f i = a * p i + b * i + c) :
    Charge (fun l r => f (l+r)) f := by
  constructor
  · intro n _
    rw [Nat.sub_add_cancel (by omega : n/2 ≤ n)]
  · intros
    omega
  · rw [hf, hf]
    norm_num [p]
    omega
  intro i _
  have := quadratic a b c hf i
  omega

/-- The midpoint circuit attains the minima of the two ordered split recurrences. -/
theorem direct_minima (n k : ℕ) :
    IsLeast {c | Attains (fun a b => (dense k).gates (a+b)) n c} (piniRecA2B n k).size ∧
    IsLeast {c | Attains (fun a b => Direct.words k (a+b)) n c} (piniRecA2B n k).randCount := by
  have := one_le_ksRounds k
  rw [piniRecA2B_size, piniRecA2B_randCount]
  refine ⟨optimal (uniform (14 * ksRounds k) (5 * ksRounds k + 2) 1 (by omega)
    (Direct.gates_eq k)) n, optimal (uniform (3 * ksRounds k) 0 0 (by omega) ?_) n⟩
  intro i
  simp [Direct.words_eq, p]

/-- The erased circuit attains the tape minimum of the pair recurrence. -/
theorem pair_tape_minimum (n k : ℕ) :
    IsLeast {c | Attains (fun a b => 2 * ksRounds k * ((a+b) * (a+b-1) / 2)) n c}
      (pairRecA2B n k).randCount := by
  have := one_le_ksRounds k
  let f := fun i => 2 * ksRounds k * (i * (i-1) / 2)
  have h := optimal (uniform (f := f) (2*ksRounds k) 0 0 (by omega) (by simp [f,p])) n
  have e : treeSum f n = (pairRecA2B n k).randCount := by
    rw [tree_poly (2*ksRounds k) 0 0 (by simp [f]), (pairRecA2B_cost n k).2]
    simp
  rw [e] at h
  exact h

/-- The sparse merge omits one XOR per left index. -/
def sparseGate (k a b : ℕ) := (dense k).gates (a+b) - a

/-- The least charge at a midpoint, with the larger half on the left. -/
def largeLeft (k n : ℕ) := (dense k).gates n - (n-n/2)

private theorem dominates (k i : ℕ) : i ≤ (dense k).gates i := by
  rw [Direct.gates_eq]
  have := Nat.le_mul_of_pos_left i (show 0 < 5 * ksRounds k + 2 by omega)
  omega

private theorem asymmetric (k : ℕ) : Charge (sparseGate k) (largeLeft k) := by
  have := one_le_ksRounds k
  constructor
  · intro n _
    unfold sparseGate largeLeft
    rw [Nat.sub_add_cancel (by omega : n/2 ≤ n)]
  · intro a b _ _
    unfold sparseGate largeLeft
    omega
  · norm_num [largeLeft, Direct.gates_eq]
    omega
  intro i _
  have := quadratic (14 * ksRounds k) (5 * ksRounds k + 2) 1 (Direct.gates_eq k) i
  have := dominates k i
  have := dominates k (i+1)
  have := dominates k (i+2)
  unfold largeLeft
  omega

/-- Choose the larger half on the left at every odd split. -/
theorem sparse_minimum (n k : ℕ) :
    IsLeast {c | Attains (sparseGate k) n c} (treeSum (largeLeft k) n) :=
  optimal (asymmetric k) n

/-- Exact saving from orienting the larger child to the left at all odd splits. -/
theorem sparse_gap (n k : ℕ) :
    treeSum (largeLeft k) n + mass n = (sparseRecA2B n k).size + 2 * leftCount n := by
  have e : treeSum (largeLeft k) n + treeSum id n =
      treeSum (dense k).gates n + treeSum (fun i => i/2) n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : 2 ≤ n
      · have := ih (n/2) (by omega)
        have := ih (n-n/2) (by omega)
        have := dominates k n
        rw [treeSum_split _ hn, treeSum_split id hn, treeSum_split (dense k).gates hn,
          treeSum_split (fun i => i/2) hn, largeLeft, id_eq]
        omega
      simp only [treeSum_leaf _ (by omega : n < 2)]
  rw [tree_mass, tree_left, ← show (piniRecA2B n k).size = treeSum (dense k).gates n from
    piniRecA2B_size n k, ← (sparseRecA2B_savings n k).1] at e
  omega

/-- At three shares, splitting as two and one saves one gate at every width. -/
theorem sparse_three (k : ℕ) : treeSum (largeLeft k) 3 + 1 = (sparseRecA2B 3 k).size := by
  have := sparse_gap 3 k
  rw [show mass 3 = 5 by decide, show leftCount 3 = 2 by decide] at this
  omega

end Split

end Masking.PINIConv
