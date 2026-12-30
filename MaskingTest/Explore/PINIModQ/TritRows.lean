/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Trit

namespace Masking.PINIModQ

private def part (x y : BitVec 2) := Trit.plus x y ^^^ y

private def triple (a b c u v w : BitVec 2) :=
  let x := part a b ^^^ u
  let y := b ^^^ u
  (part x c ^^^ v) ^^^ (part y c ^^^ w) ^^^ (c ^^^ v ^^^ w)

#guard decide (∀ a b c u v w, triple a b c u v w = Trit.plus (Trit.plus a b) c)

#guard decide (∀ v b, part v b =
  v ^^^ ((b &&& Trit.swap v) ^^^ (Trit.swap b &&& (v ^^^ Trit.swap v))))

end Masking.PINIModQ
