/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.Joined

/-!
# Addition costs from concrete circuits

The checks sum the counts of the independent circuit copies.
The pairs give gates and random words in that order.
-/

namespace MaskingTest.PINIMixed

open Masking Masking.PINIMixed Masking.PINIConv Masking.PINIJoined

private def via {n k : ℕ} (B A : ConvCircuit n k) : ℕ × ℕ :=
  (2 * B.size + n + A.size, 2 * B.randCount + A.randCount)

private def direct {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n) :
    ℕ × ℕ := (c.size, c.randCount)

#guard [0,1,2,3,4,5,6,25,26,27,28,32,33,34,64].all fun k =>
  let costs := [oneWordB2A k, goubinB2AOneRand k, evenB2A k].flatMap fun B =>
    [goubinA2BOneRand k, evenA2B k, logA2B k].map (via B)
  let d := direct (carryAdd 2 k)
  let a := if k < 27 then goubinA2BOneRand k else logA2B k
  let g := (via (oneWordB2A k) a).1
  costs.all (fun p => g ≤ p.1 && 3 ≤ p.2) &&
    decide (g < d.1) == decide (5 ≤ k) && decide (3 < d.2) == decide (4 ≤ k)

#guard (List.range 8).all fun n =>
  let b := bczB2A n 2
  let c := coronB2A n 2
  decide (b.size < c.size) == decide (3 ≤ n) && b.randCount ≤ c.randCount

private def multi (n k : ℕ) : List (ℕ × ℕ) :=
  [direct (piniAdd n k), direct (carryAdd n k), via (coronB2A n k) (cgvA2B n k),
    via (coronB2A n k) (ksCgvA2B n k), via (bczB2A n k) (ksCgvA2B n k)]

private def two (k : ℕ) : List (List (ℕ × ℕ)) :=
  [oneWordB2A k, goubinB2AOneRand k, evenB2A k].map fun B =>
    [goubinA2BOneRand k, evenA2B k, logA2B k].map (via B)

#eval two 32
#eval multi 2 32
#eval multi 3 32
#eval multi 4 64

#guard two 32 == [[(181, 3), (216, 3), (155, 6)], [(181, 3), (216, 3), (155, 6)],
  [(211, 3), (246, 3), (185, 6)]]
#guard multi 2 32 == [(387, 33), (376, 32), (411, 38), (174, 20), (178, 20)]
#guard multi 3 32 == [(871, 99), (846, 96), (1828, 220), (792, 112), (780, 104)]
#guard multi 4 64 == [(3085, 390), (3040, 384), (9477, 1228), (2544, 382), (2492, 354)]

#guard
  let B := bczB2A 3 32
  let A := ksCgvA2B 3 32
  let c := carryAdd 3 32
  (3 * B.size + 6 + A.size, 3 * B.randCount + A.randCount) == (819, 111) &&
    (2 * c.size, 2 * c.randCount) == (1692, 192)

#guard (List.range 6).all fun n => (List.range 70).all fun k =>
  let j := ksRounds k
  let q := n * (n - 1) / 2
  let g := 2 * (min (bczGates n) (coronGates n) + 1) + n +
    ((n - 1) * (6 * n ^ 2 + 3 * n + 1 + (j - 1) * (9 * n ^ 2 - 3 * n)) + 1)
  let w := 2 * bczRand n + (n - 1) * (n + (3 * j - 1) * q)
  let d := if k ≤ 1 ∨ n ≤ 1 then (n, 0) else (n ^ 2 + 3 * n ^ 2 * (k - 1), k * q)
  decide (g < d.1) == decide (2 ≤ n ∧ 2 ≤ k ∧ (g + 2 * n ^ 2) / (3 * n ^ 2) < k) &&
    decide (w < d.2) == decide (2 ≤ n ∧ 2 ≤ k ∧ w / q < k)

end MaskingTest.PINIMixed
