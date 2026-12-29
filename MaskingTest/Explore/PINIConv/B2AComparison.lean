/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.B2ACost
import Masking.Gadgets.Coron17.HighOrder

/-!
# Width boundaries for the prefix conversion

Use the program cost recurrences to check the two consecutive widths
on opposite sides of each nonconstant cost boundary.
-/

namespace Masking.PINIConv

private def checkBoundary (cost : ℕ → ℕ) (step limit : ℕ) : Bool :=
  let a := cost 1
  if a ≥ limit then cost 0 ≥ limit && cost 32 ≥ limit
  else if step = 0 then cost 0 < limit && cost 32 < limit
  else
    let k := 2 ^ ((limit - a - 1) / step + 1) + 1
    cost k < limit && cost (k + 1) ≥ limit

#guard (List.range 19).all fun n =>
  [bczGates n, coronGates n].all fun limit =>
    checkBoundary (ksB2AGates n) ((n - 1) * (9 * n ^ 2 - 3 * n)) limit

#guard (List.range 19).all fun n =>
  [bczRand n, coronRand n].all fun limit =>
    checkBoundary (ksB2ARand n) ((n - 1) * (3 * (n * (n - 1) / 2))) limit

#guard (List.range 6).all fun n => [0, 1, 2, 3, 4, 8].all fun k =>
  (ksB2A n k).size == ksB2AGates n k + 1 &&
  (bczB2A n k).size == bczGates n + 1 && (coronB2A n k).size == coronGates n + 1

#eval [1, 8, 16, 32, 64].map fun k =>
  let ns := List.range 25
  (k, ns.find? (fun n => 2 ≤ n && ksB2AGates n k < bczGates n),
      ns.find? (fun n => ksB2AGates n k < coronGates n),
      ns.find? (fun n => ksB2ARand n k < bczRand n),
      ns.find? (fun n => ksB2ARand n k < coronRand n))

end Masking.PINIConv
