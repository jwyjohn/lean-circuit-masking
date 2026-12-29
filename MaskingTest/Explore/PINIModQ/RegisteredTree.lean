/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredTree
import Masking.Tools.FastCheck.Circuit

/-! Decoded outputs and register depths on small trees. -/

namespace MaskingTest.Explore.PINIModQ.RegisteredTree
open Masking Masking.PINIModQ Masking.PINIMixed

private def check (n k q : ℕ) (x : Fin n → Fin q) (seed : ℕ) : Bool :=
  let c := robustA2BQ n k q
  let row := FastCheck.execute c.toMaskedCircuit (regInterp (wordInterp k))
    (fun _ i => BitVec.ofNat k (x i).val) (fun j => BitVec.ofNat k (seed*(j.val+1)))
  (xorSum fun i => row.read (c.out 0 i)).toNat == (∑ j, (x j).val) % q

#guard [0,1,2,3,4].all fun n => [0,3].all fun s => decide (∀ x, check n 3 3 x s)
#guard (robustA2BQ 2 2 2).depth regCost == 10
#guard (robustA2BQ 3 3 3).depth regCost == 20
#guard (robustA2BQ 0 2 2).size == 0
#guard (robustA2BQ 1 2 2).size == 0

end MaskingTest.Explore.PINIModQ.RegisteredTree
