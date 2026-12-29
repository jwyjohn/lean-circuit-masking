/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Width
import Masking.Explore.PINIMixed.TreeConversion
import Masking.Explore.PINIModQ.TreeCost

/-! Small word identities and cost comparisons for the registered design. -/

namespace MaskingTest.Explore.PINIModQ.RegisteredMath
open Masking Masking.PINIMixed Masking.PINIModQ

#guard ∀ a b : BitVec 3, a.toNat < 3 → b.toNat < 3 →
  let s := a + b
  let d := s + (-BitVec.ofNat 3 3)
  (d ^^^ (signMask d &&& (s ^^^ d))).toNat = (a.toNat + b.toNat) % 3

#guard ∀ x y : BitVec 3, signMask (x ^^^ y) = signMask x ^^^ signMask y

#guard (List.range 11).all fun n => (List.range 15).all fun k =>
  let j := ksRounds k
  let p := n*(n-1)/2
  let w := (4*j+1)*p
  let v := (if n ≤ 1 || k ≤ 1 then 3*j+1 else 6*j+1)*p
  let t := (n-1)*w
  (decide (w < v) == (n ≥ 2 && k ≥ 2)) &&
    (decide (v < w) == (n ≥ 2 && k ≤ 1)) &&
    (decide (t < recA2BQRand n k) == decide (n = 2 ∨ n = 3)) &&
    (decide (recA2BQRand n k < t) == decide (n ≥ 4))

end MaskingTest.Explore.PINIModQ.RegisteredMath
