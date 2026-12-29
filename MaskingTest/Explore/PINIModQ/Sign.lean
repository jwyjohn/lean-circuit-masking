/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Program

/-!
# Exhaustive checks of the word arithmetic and the sign layer
-/

namespace Masking.PINIModQ

private def checkWords (k q : ℕ) : Bool :=
  (List.range (2 * q)).all fun a =>
    let s := BitVec.ofNat k a
    let d := s - BitVec.ofNat k q
    let mask := -(d >>> (k - 1))
    (d ^^^ (mask &&& (s ^^^ d))).toNat == a % q &&
      (List.range (2 ^ k)).all fun i =>
        let r := BitVec.ofNat k i
        (-(r >>> (k - 1)) ^^^ -((r ^^^ d) >>> (k - 1))) == mask

#guard checkWords 1 1
#guard checkWords 2 2
#guard checkWords 3 3
#guard checkWords 3 4
#guard checkWords 4 5

end Masking.PINIModQ
