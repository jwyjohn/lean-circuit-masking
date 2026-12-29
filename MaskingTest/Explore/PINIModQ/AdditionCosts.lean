/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Program

/-!
# Gate and random word checks for modular addition
-/

namespace Masking.PINIModQ

private def checkAdditionCosts (n k : ℕ) : Bool :=
  let a := addQ n k 3
  let d := reduceQ n k 3
  let r := ksRounds k
  let p := n * (n - 1) / 2
  let u := (r - 1) * (7 * n ^ 2 - 2 * n)
  let small := k ≤ 1 ∨ n ≤ 1
  d.size == 10 * n ^ 2 + 2 * n + 2 + u &&
    d.randCount == (3 * r + 1) * p &&
    a.size == (if small then n + d.size else 17 * n ^ 2 + 2 * n + 2 + 2 * u) &&
    a.randCount == (if small then d.randCount else (6 * r + 1) * p) &&
    decide (a.size ≤ 19 * n ^ 2 * r + (if n = 0 then 2 else 0)) &&
    decide (a.randCount ≤ 4 * n ^ 2 * r)

#guard (List.range 6).all fun n => [0, 1, 2, 3, 4, 5, 7, 8, 13, 24].all (checkAdditionCosts n)

end Masking.PINIModQ
