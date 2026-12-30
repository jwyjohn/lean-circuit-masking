/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Threshold

namespace Masking.PINIModQ

private def testScale (q d h s : ℕ) : Bool :=
  let M := 2^(d+h+1)
  let c := (M-1)/q+1
  let y := ((s*c + 2^h)%M)/2^(h+1)
  let z := (2^d * (s%q)+q/2)/q%2^d
  let v := 2^(h+1)*((2^d*s+q/2)%q) + s*(c*q-M) + 2^h*(q%2)
  (y == z) == (v/(2^(h+1)*q)%2^d == 0) &&
    (s*(c*q-M) >= 2^h || y == z)

#guard (List.range 15).all fun a => (List.range 6).all fun d => (List.range 8).all fun h =>
  (List.range (4*a+1)).all (testScale (a+1) d h)

#guard [1,4,10].all fun d => [2,3,4].all fun n =>
  let h := Nat.clog 2 (n*3328^2+1)
  (List.range (n*3328+1)).all (testScale 3329 d h)

end Masking.PINIModQ
