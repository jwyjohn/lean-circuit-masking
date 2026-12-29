/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Factors

/-!
# Closed costs at arbitrary block sizes
-/

namespace Masking.PINIModQ

open PINIConv PINIJoined

example : (conditionalSub 5 (0 : BitVec 3)).toNat = 3 := by decide

#guard
  let c := recA2BQ 2 3 5
  let y := (c.toGadget (wordInterp 3)).output (fun _ _ => 0) (fun _ => 0) 0
  (xorSum y).toNat == 3

example : (recA2BQ 8 13 3329).size = 6470 ∧ (recA2BQ 8 13 3329).randCount = 1144 := by
  rw [show 8 = 2 ^ 3 from rfl, recA2BQ_size_pow, recA2BQ_randCount_pow]
  decide

example : (recA2BQ 8 24 8380417).size = 7942 ∧ (recA2BQ 8 24 8380417).randCount = 1408 := by
  rw [show 8 = 2 ^ 3 from rfl, recA2BQ_size_pow, recA2BQ_randCount_pow]
  decide

#guard (List.range 128).all fun n => (List.range 12).all fun k =>
  let g := recA2BQGates n k
  let w := recA2BQRand n k
  let r := ksRounds k
  let e := r - 1
  let x := byLevel (fun i => i ^ 2) n
  let y := byLevel id n
  let d := n - 1
  let p := n * d / 2
  g == recA2BGates n k + byLevel (extraGates k) n &&
    g + 4 * e * y == (18 + 14 * e) * x + y + 2 * d &&
    w == byLevel (fun i => (6 * r + 2) * (i * (i - 1) / 2)) n &&
    w == 2 * recA2BRand n k && w == (3 * r + 1) * (x - y) &&
    g ≤ 38 * n ^ 2 * r && w ≤ 8 * n ^ 2 * r &&
    (g < d * (16 * n ^ 2 + 5 * n + 1 + e * (2 * (7 * n ^ 2 - 2 * n))) + 1) == (n != 2) &&
    (w < d * (n + 6 * r * p)) == decide (3 ≤ n)

#guard (List.range 5).all fun n => (List.range 7).all fun k =>
  let a := addQ n k 3
  let c := compactAdd n k
  let r := ksRounds k
  a.size == c.size + (10 * n ^ 2 + 2 * n + 2 + (r - 1) * (7 * n ^ 2 - 2 * n)) &&
    a.randCount == c.randCount + (3 * r + 1) * (n * (n - 1) / 2)

end Masking.PINIModQ
