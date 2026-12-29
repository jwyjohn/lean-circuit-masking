/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.RecGrowth
import Masking.Explore.PINIConv.RefreshConversions

/-! # Boundaries for the recursive conversions -/

open Masking Masking.PINIConv

namespace MaskingTest.Review.P2d

example :
    let child := recA2B 2 32
    let refresh := fullRefresh 4 32
    let w := (ksB2ALayers 4 + 1) * (4 - 1)
    (2 * w, w) = (24, 12) ∧ (2 * refresh.size, 2 * refresh.randCount) = (24, 12) ∧
    (2 * (child.size + refresh.size), 2 * (child.randCount + refresh.randCount)) = (328, 44) := by
  dsimp only
  rw [fullRefresh_size, recA2B_size, recA2B_randCount]
  simp [recA2BGates, recA2BRand, Rec.treeSum]
  decide

private def checkCircuits (n k : ℕ) : Bool :=
  let a := recA2B n k
  let b := recB2A n k
  let c := cgvA2B n k
  let x := ksCgvA2B n k
  let y := ksB2A n k
  let u := bczB2A n k
  let v := coronB2A n k
  let width (initial step limit : ℕ) :=
    initial < limit && (step == 0 || k ≤ 2 ^ ((limit - initial - 1) / step + 1) + 1)
  let gates := width (recB2AGates n 1) (Rec.gateStep n)
  let words := width (recB2ARand n 1) (Rec.randStep n)
  decide (a.size < x.size) == (n != 2) &&
    decide (a.randCount < x.randCount) == decide (3 ≤ n) &&
    decide (b.size < y.size) == decide (n ≤ 1 ∨ 4 ≤ n) &&
    decide (b.randCount < y.randCount) == decide (4 ≤ n) &&
    decide (a.size < c.size) == decide
      (n ≤ 1 ∨ n = 2 ∧ (k = 3 ∨ k = 5 ∨ 8 ≤ k) ∨ 3 ≤ n ∧ 2 ≤ k ∨ 5 ≤ n) &&
    decide (a.randCount < c.randCount) == decide
      (n = 2 ∧ (k = 3 ∨ k = 9 ∨ 12 ≤ k) ∨ 3 ≤ n ∧ 2 ≤ k ∨ 6 ≤ n) &&
    decide (b.size < u.size) == gates u.size && decide (b.size < v.size) == gates v.size &&
    decide (b.randCount < u.randCount) == words u.randCount &&
    decide (b.randCount < v.randCount) == words v.randCount

#guard (List.range 7).all fun n => (List.range 14).all (checkCircuits n)

private def endpoints (f : ℕ → ℕ) (step limit : ℕ) : Bool :=
  let initial := f 1
  if initial ≥ limit then f 0 ≥ limit && f 64 ≥ limit
  else if step = 0 then f 0 < limit && f 64 < limit
  else
    let last := 2 ^ ((limit - initial - 1) / step + 1) + 1
    f last < limit && limit ≤ f (last + 1)

#guard (List.range 18).all fun n =>
  [bczGates n + 1, coronGates n + 1].all (endpoints (recB2AGates n) (Rec.gateStep n)) &&
  [bczRand n, coronRand n].all (endpoints (recB2ARand n) (Rec.randStep n))

#eval [32, 64].map fun k => (k, [10, 11, 12].map fun n =>
  (n, recB2AGates n k, bczGates n + 1, coronGates n + 1,
    recB2ARand n k, bczRand n, coronRand n))

#eval [32, 64].map fun k => (k, [2,3,4,6,8,16].map fun n =>
  let d := Rec.treeSum (RefreshKS.saving k) n
  (n, [(recA2BGates n k, recA2BRand n k), (ksCgvGates n k + 1, ksCgvRand n k),
    (cgvA2BGates n k + 1, cgvA2BRand n k), (recB2AGates n k, recB2ARand n k),
    (ksB2AGates n k + 1, ksB2ARand n k), (bczGates n + 1, bczRand n),
    (coronGates n + 1, coronRand n), (recA2BGates n k - d, recA2BRand n k),
    (recB2AGates n k - d - RefreshKS.saving k n, recB2ARand n k)]))

private theorem first {P : ℕ → Prop} {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 12)
    (cut : ∀ n, 2 ≤ n → n ≤ 12 → (P n ↔ m ≤ n)) :
    IsLeast {n | 2 ≤ n ∧ P n} m :=
  ⟨⟨lo, (cut m lo hi).mpr le_rfl⟩, fun n hn =>
    le_of_not_gt fun h => h.not_ge ((cut n hn.1 (by omega)).mp hn.2)⟩

private theorem small (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 12) :
    ((recB2A n 32).size < (bczB2A n 32).size ↔ 11 ≤ n) ∧
    ((recB2A n 64).size < (bczB2A n 64).size ↔ 12 ≤ n) ∧
    ((recB2A n 32).size < (coronB2A n 32).size ↔ 11 ≤ n) ∧
    ((recB2A n 64).size < (coronB2A n 64).size ↔ 11 ≤ n) ∧
    ((recB2A n 32).randCount < (bczB2A n 32).randCount ↔ 11 ≤ n) ∧
    ((recB2A n 64).randCount < (bczB2A n 64).randCount ↔ 11 ≤ n) ∧
    ((recB2A n 32).randCount < (coronB2A n 32).randCount ↔ 10 ≤ n) ∧
    ((recB2A n 64).randCount < (coronB2A n 64).randCount ↔ 10 ≤ n) := by
  simp only [recB2A_size, recB2A_randCount, bczB2A_size, bczB2A_randCount,
    coronB2A_size, coronB2A_randCount]
  interval_cases n <;>
    simp [recB2AGates, recA2BGates, recB2ARand, recA2BRand, Rec.treeSum] <;> decide

/-- Least share counts of at least two with strict savings at widths 32 and 64. -/
theorem first_savings :
    IsLeast {n | 2 ≤ n ∧ (recB2A n 32).size < (bczB2A n 32).size} 11 ∧
    IsLeast {n | 2 ≤ n ∧ (recB2A n 64).size < (bczB2A n 64).size} 12 ∧
    IsLeast {n | 2 ≤ n ∧ (recB2A n 32).size < (coronB2A n 32).size} 11 ∧
    IsLeast {n | 2 ≤ n ∧ (recB2A n 64).size < (coronB2A n 64).size} 11 ∧
    IsLeast {n | 2 ≤ n ∧ (recB2A n 32).randCount < (bczB2A n 32).randCount} 11 ∧
    IsLeast {n | 2 ≤ n ∧ (recB2A n 64).randCount < (bczB2A n 64).randCount} 11 ∧
    IsLeast {n | 2 ≤ n ∧ (recB2A n 32).randCount < (coronB2A n 32).randCount} 10 ∧
    IsLeast {n | 2 ≤ n ∧ (recB2A n 64).randCount < (coronB2A n 64).randCount} 10 :=
  ⟨first (by decide) (by decide) fun n a b => (small n a b).1,
   first (by decide) (by decide) fun n a b => (small n a b).2.1,
   first (by decide) (by decide) fun n a b => (small n a b).2.2.1,
   first (by decide) (by decide) fun n a b => (small n a b).2.2.2.1,
   first (by decide) (by decide) fun n a b => (small n a b).2.2.2.2.1,
   first (by decide) (by decide) fun n a b => (small n a b).2.2.2.2.2.1,
   first (by decide) (by decide) fun n a b => (small n a b).2.2.2.2.2.2.1,
   first (by decide) (by decide) fun n a b => (small n a b).2.2.2.2.2.2.2⟩

end MaskingTest.Review.P2d
