/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RegisterMin

/-! Check the same two-bit messages for both directions. -/

namespace MaskingTest.PINIMixed.JointTwo

#guard ∀ x y r : BitVec 2,
  let a := ((x &&& r) <<< 1) ^^^ (r &&& 2)
  let b := (y &&& 1) ^^^ r
  let l := x ^^^ ((x &&& b) <<< 1) ^^^ (b &&& 2)
  let h := y ^^^ a
  l + h = x ^^^ y ∧ l ^^^ h = x+y

end MaskingTest.PINIMixed.JointTwo
