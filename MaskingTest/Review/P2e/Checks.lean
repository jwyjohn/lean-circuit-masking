/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.Price
import Masking.Explore.PINIJoined.GateBounds
import Masking.Tools.FastCheck.Decide

/-!
# Two-share specializations and the scope of the recursive comparisons

The guards evaluate finite instances. The two cost statements below
specialize the library proofs independently of these decisions.
-/

namespace MaskingTest.Review.P2e

open Masking Masking.PINIConv

#guard [0, 1, 2, 3].all fun k =>
  fastIsSNI (piniRecA2B 2 k) 1 && fastIsSNI (sparseRecA2B 2 k) 1

private def tailMatches : Bool :=
  let c := piniRecB2A 2 1
  c.randCount == 4 && decide (∀ x : Fin 2 → BitVec 1, ∀ ρ : Fin c.randCount → BitVec 1,
    ∀ i : Fin c.randCount, i.val = 0 →
      (FastCheck.execute c (wordInterp 1) (fun _ => x) ρ).read (c.out 0 1) = -ρ i)

#guard tailMatches

private def exponents (n k : ℕ) :=
  [recA2B n k, xorRecA2B n k, recB2A n k, xorRecB2A n k,
    piniRecA2B n k, sparseRecA2B n k, strongSparseA2B n k, piniRecB2A n k].map fun c =>
    (n + c.randCount) * k

#guard exponents 3 1 == [19, 19, 27, 27, 15, 15, 18, 17]
#guard exponents 3 2 == [38, 38, 54, 54, 30, 30, 36, 34]
#guard exponents 4 2 == [72, 72, 120, 120, 56, 56, 68, 80]

private def comparisons (n k : ℕ) : Bool :=
  let a := piniRecA2B n k
  let b := piniRecB2A n k
  let s := sparseRecA2B n k
  let r := strongSparseA2B n k
  let beats (x y : Rec.Circuit n k) :=
    ((x.size < y.size) == (2 ≤ n)) && ((x.randCount < y.randCount) == (2 ≤ n))
  beats a (recA2B n k) && beats a (xorRecA2B n k) &&
  beats b (recB2A n k) && beats b (xorRecB2A n k) &&
  ((s.size < a.size) == (2 ≤ n)) && s.randCount == a.randCount &&
  ((r.size < (xorRecA2B n k).size) == (2 ≤ n)) &&
  ((r.randCount < (xorRecA2B n k).randCount) == (3 ≤ n))

#guard (List.range 6).all fun n => [0, 1, 2, 3, 4, 8, 32].all (comparisons n)
#guard ksRounds 3 == 1 && ksRounds 4 == 2
#guard (piniRecA2B 1 1).randCount == 0 && ksRounds 1 == 1
#guard [0, 1, 2, 3, 4, 8, 32].all fun k =>
  (sparseRecA2B 2 k).size == 24 * ksRounds k + 4 &&
  (strongSparseA2B 2 k).size == 24 * ksRounds k + 6

/-- At two shares the sparse circuit saves one XOR. The output refresh adds one pair. -/
theorem two_costs (k : ℕ) :
    (sparseRecA2B 2 k).size = 24 * ksRounds k + 4 ∧
    (sparseRecA2B 2 k).randCount = 3 * ksRounds k ∧
    (strongSparseA2B 2 k).size = 24 * ksRounds k + 6 ∧
    (strongSparseA2B 2 k).randCount = 3 * ksRounds k + 1 := by
  obtain ⟨hg, hw⟩ := sparseRecA2B_savings 2 k
  rw [piniRecA2B_size_eq, show Direct.leftCount 2 = 1 by decide,
    show Direct.pairCount 2 = 1 by decide, show Direct.mass 2 = 2 by decide] at hg
  rw [piniRecA2B_randCount_eq, show Direct.pairCount 2 = 1 by decide] at hw
  obtain ⟨hs, hr⟩ := strongSparseA2B_cost 2 k
  omega

/-- The sparse tree supplies the third term of the two-share upper bound. -/
theorem two_upper {k : ℕ} (hk : 1 ≤ k) :
    piniA2BGateComplexity k ≤
      ↑(min (5 * k + 5) (min (28 * ksRounds k - 1) (24 * ksRounds k + 4)) : ℕ) := by
  have hc : IsPINIA2B (sparseRecA2B 2 k) :=
    ⟨(sparseRecA2B_interfaces 2 k).1, sparseRecA2B_implements 2 k, sparseRecA2B_isPINI 2 k 1⟩
  have h := minCost_le (cost := fun c : A2BCircuit k => c.size) hc
  rw [(two_costs k).1] at h
  rw [← min_assoc]
  rcases le_total (min (5 * k + 5) (28 * ksRounds k - 1)) (24 * ksRounds k + 4) with e | e
  · rw [min_eq_left e]
    exact PINIJoined.piniA2BGateComplexity_le_min hk
  · rw [min_eq_right e]
    exact h

end MaskingTest.Review.P2e
