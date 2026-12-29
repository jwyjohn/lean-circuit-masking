/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.B2AComparison

/-! # Gate symbols, width boundaries and the first savings at width 32 -/

open Masking Masking.PINIConv

namespace MaskingTest.Review.P2c

private def checkCounts (n k : ℕ) : Bool :=
  let c := ksB2A n k
  let d := n - 1
  let m := 3 * ksRounds k - 1
  let l := if n ≤ 3 then 0 else d
  let subs := c.countOps fun op => match op with | .sub => true | _ => false
  let ands := c.countOps fun op => match op with | .and => true | _ => false
  subs == d && ands == d * m * n ^ 2 && subs + ands == c.xorNonlinearCount &&
    c.size == (ksCgvA2B n k).size + 2 * l * d &&
    c.randCount == d * (n + l + m * (n * d / 2))

#guard (List.range 7).all fun n => [0, 1, 2, 3, 4, 5, 6, 9, 10, 17, 18, 32].all (checkCounts n)

example (k : ℕ) : B2A.WidthFits 1 0 2 k ∧ ¬ B2A.WidthFits 2 0 2 k ∧
    ¬ B2A.WidthFits 3 1 2 k := by
  simp [B2A.WidthFits]

example (k : ℕ) : B2A.WidthFits 2 4 6 k ↔ k ≤ 3 := by
  norm_num [B2A.WidthFits]

example (k : ℕ) : (ksB2A 1 k).size = 1 ∧ (bczB2A 1 k).size = 2 ∧
    (coronB2A 1 k).size = 1 := by
  rw [ksB2A_size_eq, bczB2A_size, coronB2A_size]
  simp [bczGates, coronGates]

private theorem first (a b : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m)
    (win : a m < b m) (earlier : ∀ i : Fin m, 2 ≤ i.val → b i.val ≤ a i.val) :
    IsLeast {n | 2 ≤ n ∧ a n < b n} m := by
  refine ⟨⟨hm, win⟩, ?_⟩
  rintro n ⟨hn, h⟩
  exact le_of_not_gt fun hnm => h.not_ge (earlier ⟨n, hnm⟩ hn)

/-- The four first strict savings at width 32 among circuits with at least two shares. -/
theorem first_savings_32 :
    IsLeast {n | 2 ≤ n ∧ (ksB2A n 32).size < (bczB2A n 32).size} 14 ∧
    IsLeast {n | 2 ≤ n ∧ (ksB2A n 32).size < (coronB2A n 32).size} 13 ∧
    IsLeast {n | 2 ≤ n ∧ (ksB2A n 32).randCount < (bczB2A n 32).randCount} 14 ∧
    IsLeast {n | 2 ≤ n ∧ (ksB2A n 32).randCount < (coronB2A n 32).randCount} 12 := by
  simp only [ksB2A_size, bczB2A_size, coronB2A_size, Nat.add_lt_add_iff_right,
    ksB2A_randCount, bczB2A_randCount, coronB2A_randCount]
  exact ⟨first (fun n => ksB2AGates n 32) bczGates 14 (by decide) (by decide) (by decide),
    first (fun n => ksB2AGates n 32) coronGates 13 (by decide) (by decide) (by decide),
    first (fun n => ksB2ARand n 32) bczRand 14 (by decide) (by decide) (by decide),
    first (fun n => ksB2ARand n 32) coronRand 12 (by decide) (by decide) (by decide)⟩

end MaskingTest.Review.P2c
