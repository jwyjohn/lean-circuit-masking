/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredReverse
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIModQ
open BCZ PINIMixed PINIMixed.Pipeline

private def testReverse (n k q : ℕ) : Bool :=
  let c := robustB2AQ n k q
  let check (x : Words n k) (b : ℕ) :=
    let row := FastCheck.execute c.toMaskedCircuit (regInterp (wordInterp k))
      (fun _ => x) (fun j => BitVec.ofNat k (b*(j.val+1)))
    let y := fun j => (row.read (c.out 0 j)).toNat
    decide ((xorSum x).toNat < q → (∀ j, y j < q) ∧ (∑ j, y j)%q = (xorSum x).toNat)
  [0,1,3].all fun b => decide (∀ x, check x b)

#guard testReverse 0 2 3
#guard testReverse 1 3 5
#guard testReverse 2 3 4
#guard testReverse 3 2 2
#guard !testReverse 2 2 3
#guard testReverse 3 0 7
#guard testReverse 1 2 9
#guard !testReverse 2 1 3
#guard !testReverse 2 2 8
#guard !testReverse 3 2 5

private def comparison (n k : ℕ) : Bool :=
  let c := robustB2AQ n k 2
  let b := b2aQ n k 2
  decide ((b.size < c.size ↔ 0 < n) ∧ (0 < c.regCount ↔ 0 < n) ∧
    (c.randCount < b.randCount ↔ 2 ≤ n))

#guard (List.range 6).all fun n => (List.range 7).all (comparison n)

end Masking.PINIModQ
