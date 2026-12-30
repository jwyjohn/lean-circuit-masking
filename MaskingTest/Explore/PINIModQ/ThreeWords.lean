/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.ThreeWords
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIModQ

private def check (x : Fin 3 → Fin 3) (s : ℕ) : Bool :=
  let a := robustThreeTrits
  let b := threeWordTrits
  let v : Fin 1 → Fin 3 → BitVec 2 := fun _ i => BitVec.ofNat 2 (x i)
  let r := fun j : Fin a.randCount => BitVec.ofNat 2 (s+j.val*3)
  let y := FastCheck.execute a.toMaskedCircuit (regInterp (wordInterp 2)) v r
  let z := FastCheck.execute b (wordInterp 2) v r
  let p := fun i => y.read (a.out 0 i)
  let q := fun i => z.read (b.out 0 i)
  (xorSum p).toNat == (∑ j, (x j).val)%3 && decide (∀ i, p i = q i)

#guard [0,1,2,3].all fun s => decide (∀ x, check x s)
#guard (robustThreeTrits.size,robustThreeTrits.regCount,robustThreeTrits.randCount,
  threeWordTrits.size,threeWordTrits.randCount) == (273,33,3,240,3)

end Masking.PINIModQ
