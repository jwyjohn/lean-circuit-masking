/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredBit
import Masking.Explore.PINIModQ.BitProgram
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Prefix

private def runRegistered (n k q : ℕ) : Bool :=
  let c := robustDecodeQ n k q
  let run (x : Fin n → Fin q) (b : ℕ) :=
    let row := FastCheck.execute c.toMaskedCircuit (regInterp (wordInterp k))
      (fun _ j => BitVec.ofNat k (x j).val) (fun j => BitVec.ofNat k (b*(j.val+1)))
    (xorSum fun j => row.read (c.out 0 j)).toNat == decodeBit q ((∑ j, (x j).val) % q)
  [0,1,3].all fun b => decide (∀ x, run x b)

#guard runRegistered 2 3 3
#guard runRegistered 2 4 5
#guard (List.range 5).all fun n => runRegistered n 3 4
#guard [0,1,2].all fun n =>
  (robustDecodeQ n 2 2).depth regCost == (if n = 0 then 0 else
    Nat.clog 2 n * RegSum.depth 2 + addDepth 2)

private def measured (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let a := decodeQ n 13 3329
  let b := robustDecodeQ n 13 3329
  (a.size, a.randCount, b.size, b.regCount, b.randCount)

#guard [2,3,4].map measured ==
  [(425,49,1226,626,33), (1200,173,3386,1687,116), (2205,346,6096,2968,232)]

end Masking.PINIModQ
