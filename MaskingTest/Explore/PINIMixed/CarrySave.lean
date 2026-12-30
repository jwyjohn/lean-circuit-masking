/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.CarrySave
import MaskingTest.Explore.PINIMixed.Robust

/-! Small carry-save identities and the circuits for two and three inputs. -/

namespace MaskingTest.PINIMixed.CarrySave
open Masking Masking.PINIMixed Masking.PINIMixed.Pipeline

#guard ∀ a b c : BitVec 4,
  let y := CSA.reduce ![a,b,c]
  y 0 + y 1 = a+b+c

private def two := ((CSA.two 2 (0 : Fin 1)).seq (Prefix.adder 2 2)).stage.circuit
private def three := ((CSA.three 2 (0 : Fin 1)).seq (Prefix.adder 3 2)).stage.circuit

#guard decide (Implements (two.toGadget (regInterp (wordInterp 2)))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) (fun s => s))
#guard Robust.robustOne (regInterp (wordInterp 2)) two
#guard ∀ a b c : BitVec 2,
  let x : Fin 1 → Fin 3 → BitVec 2 := fun _ => ![a,b,c]
  let r := fun i : Fin three.randCount => BitVec.ofNat 2 (3*i.val + a.toNat + b.toNat)
  xorSum ((three.toGadget (regInterp (wordInterp 2))).output x r 0) = a+b+c

end MaskingTest.PINIMixed.CarrySave
