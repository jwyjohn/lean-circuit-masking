/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredWord
import Masking.Tools.FastCheck.Circuit

/-! Execute both stages in the combined register program. -/

namespace MaskingTest.Explore.PINIModQ.RegisteredWord
open Masking Masking.PINIModQ Masking.PINIMixed

private def check (n k q : ℕ) : Bool :=
  let c := robustToWord n k q
  let run (x : Fin n → Fin q) (seed : ℕ) :=
    let row := FastCheck.execute c.toMaskedCircuit (regInterp (wordInterp k))
      (fun _ i => BitVec.ofNat k (x i).val) (fun i => BitVec.ofNat k (seed * (i.val+1)))
    (∑ i, row.read (c.out 0 i)).toNat == (∑ i, (x i).val) % q
  [0,1,3].all fun seed => decide (∀ x, run x seed)

#guard (List.range 5).all fun n => check n 3 3
#guard check 2 2 4
#guard check 3 3 4
#guard (List.range 5).all fun n => (List.range 5).all fun k =>
  let a := robustRecA2BQ n k 3
  let b := robustRecB2A n k
  let c := robustToWord n k 3
  (c.size,c.regCount,c.randCount) ==
    (a.size+b.size, a.regCount+b.regCount, a.randCount+b.randCount)
#guard [0,1,2].all fun n =>
  (robustToWord n 2 2).depth regCost ==
    (robustRecA2BQ n 2 2).depth regCost + (robustRecB2A n 2).depth regCost

end MaskingTest.Explore.PINIModQ.RegisteredWord
