/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustPrefix

/-! Small checks of generate, propagate and the count of the omitted operations. -/

namespace MaskingTest.PINIMixed.Merge

open Masking Masking.PINIMixed.Pipeline

#guard ∀ a b r : BitVec 3,
  let x := ![![a,0],![0,b]]
  let t : Tape 3 (Product.pairs 2) := fun _ => r
  Product.entry x t 0 0 = 0 ∧ Product.entry x t 1 1 = 0 ∧
    Product.entry x t 0 1 ^^^ Product.entry x t 1 0 = a &&& b ∧
    xorSum ![a,b] = ksP a b 0

#guard ∀ a b c r s t : BitVec 2,
  ((r ^^^ (a &&& b)) ^^^ (s ^^^ (a &&& c))) ^^^ (r ^^^ t) ^^^ (s ^^^ t) =
    a &&& (b ^^^ c)

#guard (List.range 16).all fun i =>
  let n := i+2
  (List.range 10).all fun k =>
    let j := ksRounds k
    Prefix.addGates n k == j * (18*n^2 - n) + 4*n &&
    Prefix.addRegs n k == j * (8*n^2 + 2*n) + 2*n &&
    Prefix.addWords n k == j * (n^2 - n)

end MaskingTest.PINIMixed.Merge
