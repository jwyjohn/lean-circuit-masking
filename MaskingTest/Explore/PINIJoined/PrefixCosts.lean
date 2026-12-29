/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.PrefixProof
import Masking.Explore.PINIJoined.CarryProof
import Masking.Tools.FastCheck.Decide

/-!
# Prefix costs and the four-bit decision

The kernel checks the decision result through its equivalence with PINI.
The comparisons use the gate counts and random ports of the circuits.
-/

namespace Masking.PINIJoined

open PINIConv

example : fastIsPINI (ksPiniAdd 2 4) 1 = true :=
  (fastIsPINI_iff _ _).mpr (ksPiniAdd_isPINI 2 4 1)

private def costs (n k : ℕ) : List (ℕ × ℕ) :=
  let a := ksCgvA2B n k
  let add := addGadget n k
  let paths := [coronB2A n k, bczB2A n k].map fun b =>
    (2 * b.size + add.size + a.size, 2 * b.randCount + add.randCount + a.randCount)
  ([secAdd n k, carryAdd n k, ksSecAdd n k, ksPiniAdd n k].map fun c =>
    (c.size, c.randCount)) ++ paths

#guard costs 2 32 == [(385, 32), (376, 32), (148, 14), (150, 15), (174, 20), (178, 20)]
#guard costs 3 32 == [(865, 96), (846, 96), (347, 42), (353, 45), (792, 112), (780, 104)]
#guard costs 4 64 == [(3073, 384), (3040, 384), (762, 102), (774, 108), (2544, 382), (2492, 354)]

private def checkCosts (n k : ℕ) : Bool :=
  let c := ksPiniAdd n k
  let r := ksRounds k
  let small := k ≤ 1 ∨ n ≤ 1
  let b := carryAdd n k
  let a := ksCgvA2B n k
  c.size == (if small then n else 7 * n ^ 2 + 2 + (r - 1) * (9 * n ^ 2 - 3 * n)) &&
    c.randCount == (if small then 0 else 3 * r * (n * (n - 1) / 2)) &&
    decide (c.size < b.size ↔ 2 ≤ n ∧ (k = 9 ∨ k = 11 ∧ n = 2 ∨ 12 ≤ k)) &&
    decide (c.randCount < b.randCount ↔ 2 ≤ n ∧ 13 ≤ k) &&
    decide (c.size ≤ 9 * n ^ 2 * (Nat.clog 2 k + 1)) &&
    decide (c.randCount ≤ 2 * n ^ 2 * (Nat.clog 2 k + 1)) &&
    [coronB2A n k, bczB2A n k].all fun d =>
      decide (c.size < 2 * d.size + n + a.size) &&
      decide (c.randCount ≤ 2 * d.randCount + a.randCount) &&
      decide (c.randCount < 2 * d.randCount + a.randCount ↔ 2 ≤ n)

#guard (List.range 6).all fun n =>
  ((List.range 20) ++ [31, 32, 33, 34, 64, 65, 66]).all (checkCosts n)

end Masking.PINIJoined
