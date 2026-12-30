/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RegisterMin

/-! Exhaustive four-bit check of the two simultaneous messages. -/

namespace MaskingTest.PINIMixed.FourMessage

private def value (p b : BitVec 4) :=
  let e := b &&& 1
  (((p &&& 14) ^^^ -e) + e) + ((p <<< 3) &&& ((b <<< 3) ^^^ (b <<< 2)))

#guard ∀ x y r p : BitVec 4,
  let v := x &&& r
  let b := y ^^^ r
  let a := (p - (v <<< 1)) ^^^ ((v >>> 1) &&& 1)
  ((x ^^^ b) - value p b) + (value a b + (y-b)) = x ^^^ y

#guard
  let offsets := fun (i : Fin 16) (j : Fin 4) =>
    let u := BitVec.ofNat 5 (2*i.val)
    let v := BitVec.ofNat 5 (4*j.val)
    (u+v,u-v)
  (Finset.univ.image (fun p : Fin 16 × Fin 4 => offsets p.1 p.2)).card == 64

end MaskingTest.PINIMixed.FourMessage
