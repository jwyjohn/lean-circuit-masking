/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecB2A

/-! Compare the two tree shapes on program counts and the same mask words. -/

namespace MaskingTest.PINIMixed.TreeDifferences
open Masking Masking.PINIMixed

private def compareTrees (n k : ℕ) :=
  let a := robustRecA2B n k
  let b := robustRecB2A n k
  let x := robustKsA2B n k
  let y := robustKsB2A n k
  (b.size,b.regCount,b.randCount) ==
    (intervalMaskGates n k,intervalMaskRegs n k,intervalMaskWords n k) &&
  (y.size,y.regCount,y.randCount) == (maskGates n k,maskRegs n k,maskWords n k) &&
  b.size + x.size == y.size + a.size &&
  b.regCount + x.regCount == y.regCount + a.regCount &&
  b.randCount + x.randCount == y.randCount + a.randCount &&
  (b.size < y.size) == decide (2 ≤ n) &&
  (b.regCount < y.regCount) == decide (2 ≤ n) &&
  (b.randCount < y.randCount) == decide (3 ≤ n) &&
  (n > 2 || (b.depth regCost,y.depth regCost) ==
    (if n = 0 then (0,0) else (maskDepth n k,maskDepth n k)))

#guard (List.range 5).all fun n => [1,3].all fun k => compareTrees n k

private def output (c : RegisteredConversion 3 4) (s : ℕ) :=
  let x : Fin 1 → Fin 3 → BitVec 4 := fun _ => ![11,7,4]
  (c.toGadget (regInterp (wordInterp 4))).output x (fun i => BitVec.ofNat 4 (i.val*5+s)) 0

#guard [0,9,15].all fun s =>
  let a := output (robustRecB2A 3 4) s
  let b := output (robustKsB2A 3 4) s
  (List.finRange 3).all (fun i => a i == b i) &&
    a 0 + a 1 + a 2 == (11 ^^^ 7 ^^^ 4) &&
    a 1 == -BitVec.ofNat 4 s && a 2 == -BitVec.ofNat 4 (5+s)

end MaskingTest.PINIMixed.TreeDifferences
