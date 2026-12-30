/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.CsaConversion
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline

private def run (n k q : ℕ) (x : Fin n → ℕ) (b : ℕ) : ℕ :=
  let a := robustCsaA2BQ n k q
  let z : Fin 1 → Fin n → BitVec k := fun _ j => BitVec.ofNat k (x j)
  let t := fun j : Fin a.randCount => BitVec.ofNat k (b*(j.val+3))
  let y := FastCheck.execute a.toMaskedCircuit (regInterp (wordInterp k)) z t
  (xorSum fun j => y.read (a.out 0 j)).toNat

private def allInputs (n k q : ℕ) : Bool :=
  [0,5].all fun b => decide (∀ x : Fin n → Fin q,
    run n k q (fun j => x j) b = (∑ j, (x j).val) % q)

#guard allInputs 0 0 3 && allInputs 1 2 3 && allInputs 2 3 3 && allInputs 3 4 3
#guard run 3 3 3 ![0,0,0] 7 == 7
#guard run 4 5 5 ![4,4,4,4] 3 == 1
#guard run 3 14 3329 ![3328,3328,3328] 37 == 3326

private def costs (n k : ℕ) :=
  let g := Cuts.count CSA.gateStep (RegSum.size n k) (Cuts.stepG n k) n
  let r := Cuts.count CSA.regStep (RegSum.registers n k) (Cuts.stepR n k) n
  let w := Cuts.count CSA.wordStep (RegSum.words n k) (RegSum.words n k) n
  (n,k,g,r,w,Cuts.depth n k,
    intervalQGates n 13,intervalQRegs n 13,intervalQWords n 13,Nat.clog 2 n*RegSum.depth 13)

#eval [2,3,4,8].map fun n => costs n (Nat.clog 2 (2*((n-1)*3329)))

private def compare (n k : ℕ) : Bool :=
  let g := Cuts.count CSA.gateStep (RegSum.size n k) (Cuts.stepG n k) n
  let r := Cuts.count CSA.regStep (RegSum.registers n k) (Cuts.stepR n k) n
  let w := Cuts.count CSA.wordStep (RegSum.words n k) (RegSum.words n k) n
  decide ((intervalQGates n k < g ↔ 2 ≤ n) ∧ (intervalQRegs n k < r ↔ 2 ≤ n) ∧
    (intervalQWords n k < w ↔ 3 ≤ n) ∧ (Cuts.depth n k < Nat.clog 2 n * RegSum.depth k ↔ 3 ≤ n))

#guard (List.range 12).all fun n => [0,1,2,3,13,17,32,65,1025].all (compare n)

end Masking.PINIModQ
