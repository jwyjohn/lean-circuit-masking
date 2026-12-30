/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredAdd
import Masking.Tools.FastCheck.Circuit

/-! Registered modular addition on small sharings. -/

namespace MaskingTest.Explore.PINIModQ.RegisteredAdd
open Masking Masking.PINIModQ Masking.PINIMixed

private def check (k q : ℕ) (a b u v : BitVec k) (seed : ℕ) : Bool :=
  let c := robustAddQ 2 k q
  let x := ![![u, a ^^^ u], ![v, b ^^^ v]]
  let row := FastCheck.execute c.toMaskedCircuit (regInterp (wordInterp k)) x
    (fun j => BitVec.ofNat k (seed * (j.val+1)))
  (xorSum fun j => row.read (c.out 0 j)).toNat == (a.toNat + b.toNat) % q

#guard ∀ a b u v : BitVec 3, a.toNat < 3 → b.toNat < 3 → check 3 3 a b u v 5
#guard ∀ a b u v : BitVec 3, a.toNat < 4 → b.toNat < 4 → check 3 4 a b u v 0
#guard ∀ a b u v : BitVec 2, check 2 4 a b u v 2
#guard !check 3 5 0 0 0 0 1
#guard (List.range 5).all fun n => (List.range 6).all fun k =>
  let c := robustAddQ n k 3
  (c.size,c.regCount,c.randCount) == (RegSum.size n k,RegSum.registers n k,RegSum.words n k)
#guard (robustAddQ 2 3 3).depth regCost == 10
#guard (robustAddQ 0 3 3).depth regCost == 0

end MaskingTest.Explore.PINIModQ.RegisteredAdd
