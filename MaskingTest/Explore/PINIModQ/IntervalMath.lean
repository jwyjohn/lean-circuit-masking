/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredCosts
import Masking.Explore.PINIMixed.IntervalBounds

/-! Check the adjacent merge charges and the strict comparison boundaries. -/

namespace MaskingTest.Explore.PINIModQ.IntervalMath
open Masking Masking.PINIModQ Masking.PINIMixed Pipeline

private def check (n k : ℕ) : Bool :=
  let h := Nat.clog 2 n
  let d := RegSum.depth k
  let u := min n (2^h-n) * d
  let v := (2^h-n) * (n*d)
  let j := ksRounds k
  let x := Interval.squares n
  let y := Interval.lengths n
  let g := (36*j+9)*x + 11*y + u
  let r := (16*j+4)*x + (6*j+5)*y + u
  let w := (4*j+1)*(x-y)/2
  let full := (n-1)*RegSum.size n k + n*(n-1) + v
  decide (g < full ↔ 2 ≤ n) && decide (r < (n-1)*RegSum.registers n k + v ↔ 2 ≤ n) &&
    decide (w < (n-1)*RegSum.words n k ↔ 3 ≤ n) &&
    decide (intervalGates n k < g ↔ 2 ≤ n) && decide (intervalRegs n k < r ↔ 2 ≤ n) &&
    decide (intervalWords n k < w ↔ 2 ≤ n) && decide (recA2BQGates n k < g ↔ 2 ≤ n) &&
    decide (w < recA2BQRand n k ↔ 2 ≤ n) &&
    decide (g ≤ 106*j*n^2 ∧ r ≤ 56*j*n^2 ∧ w ≤ 5*j*n^2)

#guard (List.range 32).all fun n => (List.range 14).all (check n)
#guard ∀ x y : BitVec 3, x.toNat < 3 → y.toNat < 3 →
  (conditionalSub 3 (x+y)).toNat = (x.toNat + y.toNat) % 3

end MaskingTest.Explore.PINIModQ.IntervalMath
