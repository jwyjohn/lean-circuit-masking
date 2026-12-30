/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.IntervalTree
import Masking.Tools.FastCheck.Circuit

/-! Executions of the modular interval conversion and direct program counts. -/

namespace MaskingTest.Explore.PINIModQ.Interval
open Masking Masking.PINIModQ Masking.PINIMixed

private def check (n k q : ℕ) : Bool :=
  let c := robustRecA2BQ n k q
  let test (x : Fin n → Fin q) (seed : ℕ) :=
    let a := fun i => BitVec.ofNat k (x i).val
    let row := FastCheck.execute c.toMaskedCircuit (regInterp (wordInterp k))
      (fun _ => a) (fun j => BitVec.ofNat k (seed * (j.val+1)))
    let z := xorSum fun i => row.read (c.out 0 i)
    z == treeValue q (List.ofFn a) && z.toNat == (∑ i, (x i).val) % q
  [0,5].all fun seed => decide (∀ x, test x seed)

#guard (List.range 6).all fun n => check n 3 3
#guard check 3 3 4
#guard check 2 2 4
#guard (robustRecA2BQ 2 3 3).depth regCost == 10
#guard (robustRecA2BQ 3 3 3).depth regCost == 20
#guard (List.range 5).all fun n => (List.range 6).all fun k =>
  let a := robustRecA2BQ n k 3
  let u := RegInterval.wait n k (Nat.clog 2 n)
  let x := Pipeline.Interval.squares n
  let y := Pipeline.Interval.lengths n
  let j := ksRounds k
  (a.size,a.regCount,a.randCount) ==
    ((36*j+9)*x+11*y+u, (16*j+4)*x+(6*j+5)*y+u, (4*j+1)*(x-y)/2)

private def measured (k q : ℕ) :=
  [2,3,4,8].map fun n =>
    let c := robustRecA2BQ n k q
    (n, c.size, c.regCount, c.randCount)

#eval measured 13 3329
#eval measured 24 8380417

end MaskingTest.Explore.PINIModQ.Interval
