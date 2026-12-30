/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.ReverseCosts
import Masking.Explore.PINIModQ.TreeWidth
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIModQ
open BCZ PINIMixed

private def run {n k : ℕ} (c : RegisteredConversion n k) (x : Words n k) (s : ℕ) :=
  let z := FastCheck.execute c.toMaskedCircuit (regInterp (wordInterp k)) (fun _ => x)
    (fun i => BitVec.ofNat k (s+i.val))
  fun j => z.read (c.out 0 j)

private def trips (n k q : ℕ) : Bool :=
  let a := robustRecA2BQ n k q
  let b := robustB2AQ n k q
  let check (x : Words n k) :=
    let y := run b (run a x 2) 3
    decide (((xorSum x).toNat < q → xorSum (run a (run b x 0) 1) = xorSum x) ∧
      ((∀ j, (x j).toNat < q) → (∀ j, (y j).toNat < q) ∧
        (∑ j, (y j).toNat)%q = (∑ j, (x j).toNat)%q))
  decide (∀ x, check x)

#guard trips 1 3 5
#guard trips 2 2 4
#guard trips 3 2 2
#guard [0,1,2].all fun n =>
  (robustB2AQ n 2 2).depth regCost == if n = 0 then 0 else maskDepth n 2

end Masking.PINIModQ
