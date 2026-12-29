/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.SumCosts

/-!
# Typed sums and strict savings

The compiled checks cover one to six operands at width two.
The examples instantiate the kernel theorems at the boundaries.
-/

namespace MaskingTest.PINIMixed

open Masking Masking.PINIMixed Masking.PINIJoined

#guard (List.range 4).all fun k =>
  let B := if k ≤ 1 then Conv.ofCircuit (a2bWires k) else Conv.goubinB2A k
  let A := if k ≤ 1 then Conv.ofCircuit (a2bWires k) else Conv.goubinA2B k
  (List.range 5).all fun m =>
    (convSum B A m).net.rands == if k ≤ 1 then 0 else m + 2

#guard (List.range 6).all fun m =>
  let x := fun i : Fin (m + 1) => BitVec.ofNat 2 (i.val + 1)
  let D := directSum (carryAdd 2 2) m
  let S := convSum (Conv.goubinB2A 2) (Conv.goubinA2B 2) m
  decide (D.net.WellTyped (fun _ => .bool)) && decide (S.net.WellTyped (fun _ => .bool)) &&
    D.net.eval x D.pos == (∑ i, x i) && S.net.eval x S.pos == (∑ i, x i) &&
    D.net.gates == m * 16 && D.net.rands == 2 * m &&
    S.net.gates == 9 * m + 22 && S.net.rands == m + 2 &&
    decide (S.net.gates < D.net.gates) == decide (4 ≤ m) &&
    decide (S.net.rands < D.net.rands) == decide (3 ≤ m)

#guard (List.range 12).all fun f => (List.range 12).all fun p =>
  (List.range 12).all fun d => (List.range 20).all fun m =>
    decide (f + m * p < m * d) == decide (p < d ∧ f / (d - p) + 1 ≤ m)

#guard (List.range 42).all fun k =>
  let c := carryAdd 2 k
  let a := min (goubinA2BOneRand k).size (PINIConv.logA2B k).size
  (List.range 12).all fun m =>
    let g := (m + 1) * 7 + m * 2 + a
    decide (g < m * c.size) == decide (2 ≤ k ∧ (if k = 2 then 4 else if k ≤ 4 then 2 else 1) ≤ m) &&
    decide (m + 2 < m * c.randCount) == decide (2 ≤ k ∧ (if k = 2 then 3 else if k = 3 then 2 else 1) ≤ m)

example : (twoGateSum 2 4).net.gates < (directSum (carryAdd 2 2) 4).net.gates ∧
    (twoWordSum 2 3).net.rands < (directSum (carryAdd 2 2) 3).net.rands :=
  ⟨(twoSum_vs_carry 2 4).1.mpr (by decide), (twoSum_vs_carry 2 3).2.mpr (by decide)⟩

example : (prefixSum 3 32 1).net.gates < (directSum (carryAdd 3 32) 1).net.gates ∧
    ¬ (prefixSum 3 32 1).net.rands < (directSum (carryAdd 3 32) 1).net.rands ∧
    (prefixSum 3 32 2).net.rands < (directSum (carryAdd 3 32) 2).net.rands := by
  rw [(prefixSum_vs_carry 3 32 1).1, (prefixSum_vs_carry 3 32 1).2,
    (prefixSum_vs_carry 3 32 2).2]
  decide +kernel

end MaskingTest.PINIMixed
