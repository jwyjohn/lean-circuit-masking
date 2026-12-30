/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.CarryComparison

/-! Check addition of the input to the carry-save mask rows before the final prefix. -/

namespace MaskingTest.PINIMixed.MaskCarry
open Masking Masking.PINIMixed Masking.PINIMixed.Pipeline

#guard ∀ x r s : BitVec 3,
  let a := CSA.reduce ![0,r,s]
  let b := CSA.reduce ![a 0,a 1,x]
  b 0 + b 1 + -r + -s = x

#guard (List.range 32).all fun k =>
  (List.range 16).all fun i =>
    let n := i+2
    CSA.levels n + 2 < treeDepth n k &&
      Prefix.gates n + 10*n < Prefix.addGates n k &&
      Prefix.regs n + 4*n < Prefix.addRegs n k &&
      Product.pairs n < Prefix.addWords n k

end MaskingTest.PINIMixed.MaskCarry
