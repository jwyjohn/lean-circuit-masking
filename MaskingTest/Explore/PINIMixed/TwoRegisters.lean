/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RegisterMin
import MaskingTest.Explore.PINIMixed.Robust

/-! Exhaustive checks of two-register identities. -/

namespace MaskingTest.PINIMixed.TwoRegisters

open Masking Masking.PINIMixed.Pipeline.Table.Exchange

private def checks (k : ℕ) : Bool := decide (∀ x y r p : BitVec k,
  let b := y ^^^ r
  let a := p + (((x ^^^ r) - x) - r)
  let sign := fun t => (t ^^^ -(b &&& 1)) + (b &&& 1)
  let w := p ^^^ ((x &&& 1) &&& r) ^^^ (((x <<< 1) &&& 2) &&& r) ^^^
    (((x+r) ^^^ x ^^^ r) &&& 4)
  let form := fun t : BitVec k => ((t &&& 1) <<< 1) ^^^ (t &&& 4) ^^^
    (((t <<< 2) &&& (b <<< 1)) &&& 4) ^^^ (((t <<< 1) &&& (b <<< 2)) &&& 4)
  (x ^^^ b) - sign p + (sign a + (y-b)) = x ^^^ y ∧
  ((x+b) ^^^ form p) ^^^ (form w ^^^ r) = x+y)

#guard checks 2
#guard checks 3

#guard [2,3].all fun k =>
  let a := (arithmetic k).layout.circuit
  let b := (boolean k).layout.circuit
  [a,b].all (fun c => c.regCount == 2 && c.randCount == 2 && Masking.PINIMixed.latency c == 1) &&
    decide (Implements (a.toGadget (regInterp (wordInterp k)))
      (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s)) &&
    decide (Implements (b.toGadget (regInterp (wordInterp k)))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s))
#guard Robust.robustOne (regInterp (wordInterp 2)) (arithmetic 2).layout.circuit
#guard Robust.robustOne (regInterp (wordInterp 2)) (boolean 2).layout.circuit

example :
    let u : Masking.PINIMixed.Registered.Run 4 2 := ⟨2,3,![2,0]⟩
    (arithmetic 4).leftVal u + (arithmetic 4).rightVal u = 9 ∧ u.x ^^^ u.y = 1 := by decide

example :
    let u : Masking.PINIMixed.Registered.Run 4 2 := ⟨4,4,![4,0]⟩
    (boolean 4).leftVal u ^^^ (boolean 4).rightVal u = 0 ∧ u.x + u.y = 8 := by decide

end MaskingTest.PINIMixed.TwoRegisters
