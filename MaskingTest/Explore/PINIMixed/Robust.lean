/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Evaluations for the glitch-robust conversions

Each check of this file is a compiled evaluation of a decision procedure of the library. It is
not a proof. The checks are for the two-share conversions with one random word,
`Masking.goubinB2AOneRand` and `Masking.goubinA2BOneRand`, and the widths 1, 2, 3.

* `robustOne` decides glitch-robust 1-PINI with the two conditions of
  `Masking.isRobustPINI_one_iff`.
* `argsOk` decides the condition of `Masking.PINIMixed.IsRobustPINI.simulatable_args` for one
  gate: the joint value of the arguments of the gate is simulatable from one share index. If a
  gate fails, then no netlist that has this gate with the same arguments, with explicit
  registers at other places, is glitch-robust 1-PINI.
-/

namespace MaskingTest.PINIMixed.Robust

open Masking Masking.PINIMixed Cslib.Circuits

/-- Decide glitch-robust 1-PINI for a two-share circuit with one input and one output. -/
def robustOne {σ : Signature.{0}} {k : ℕ} (I : Interpretation σ (BitVec k))
    (c : RegisterCircuit σ (Fin 1) (Fin 1) 2 2) : Bool :=
  let G := c.toGadget I
  decide ((∀ w, ∃ B : Finset (Fin 2), B.card ≤ 1 ∧
      Simulatable (G.obs (c.glitchExt w)) (fun _ => B)) ∧
    ∀ j, Simulatable (G.obs ((G.outWiresAt {j}).biUnion c.glitchExt)) (fun _ => {j}))

/-- The circuit with the register marking given by the bits of `m`. -/
def mark {k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2) (m : ℕ) :
    RegisterCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  { c with isReg := fun j => m.testBit j.val }

/-- The joint value of the arguments of gate `j` is simulatable from one share index. -/
def argsOk {k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (j : Fin c.size) : Bool :=
  decide (∃ B : Finset (Fin 2), B.card ≤ 1 ∧
    Simulatable ((c.toGadget (wordInterp k)).obs
      (Finset.univ.image fun i => some ((c.program.lines j).wires i))) (fun _ => B))

/-- The gates that fail the condition `argsOk`. -/
def badGates {k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2) : List ℕ :=
  ((List.finRange c.size).filter fun j => !argsOk c j).map (·.val)

/-- The markings of the 7 gates of `goubinB2AOneRand k` that are glitch-robust 1-PINI. -/
def good (k : ℕ) : List ℕ :=
  (List.range 128).filter fun m => robustOne (wordInterp k) (mark (goubinB2AOneRand k) m)

/-- The number of marked gates of the marking `m`. -/
def weight (m : ℕ) : ℕ := ((List.range 7).filter fun j => m.testBit j).length

/-! ### Without registers -/

-- For the width 1 the conversions are the identity on the secret; they are robust.
#guard robustOne (wordInterp 1) (goubinB2AOneRand 1).combinational
-- For the widths 2 and 3 they are not robust (theorems: `goubinB2AOneRand_not_isRobustPINI`,
-- `goubinA2BOneRand_not_isRobustPINI`, for each width from 2).
#guard !robustOne (wordInterp 2) (goubinB2AOneRand 2).combinational
#guard !robustOne (wordInterp 3) (goubinB2AOneRand 3).combinational
#guard !robustOne (wordInterp 2) (goubinA2BOneRand 2).combinational

/-! ### The marking model: each set of marked gates of `goubinB2AOneRand 2` -/

-- With each gate marked the circuit is robust (theorem: `isRobustPINI_allReg_iff`).
#guard 127 ∈ good 2
-- The lower bound `one_le_regCount_of_isRobustPINI_b2a`: no robust marking without a register.
#guard 0 ∉ good 2
-- No marking with one register is robust.
#guard ((good 2).filter fun m => weight m ≤ 1) == []
-- Each robust marking with two registers marks the last gate (bit 6).
#guard ((good 2).filter fun m => weight m == 2).all fun m => m.testBit 6
#guard 65 ∈ good 2
-- With the last gate combinational, three registers are necessary and sufficient.
#guard ((good 2).filter fun m => !m.testBit 6 && weight m ≤ 2) == []
#guard 41 ∈ good 2

#eval good 2

/-! ### Explicit registers -/

-- The circuit `goubinB2AReg`: 7 combinational gates and 3 registers.
#guard ((goubinB2AReg 2).size, (goubinB2AReg 2).regCount, (goubinB2AReg 2).randCount) == (10, 3, 1)
#guard decide (Implements ((goubinB2AReg 2).toGadget (regInterp (wordInterp 2)))
  (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) fun s => s)
#guard decide (Implements ((goubinB2AReg 3).toGadget (regInterp (wordInterp 3)))
  (xorEncoding 2 3) (addEncoding 2 (BitVec 3)) fun s => s)
-- It is glitch-robust 1-PINI for the widths 1 and 2, and NOT for the width 3.
#guard robustOne (regInterp (wordInterp 1)) (goubinB2AReg 1)
#guard robustOne (regInterp (wordInterp 2)) (goubinB2AReg 2)
#guard !robustOne (regInterp (wordInterp 3)) (goubinB2AReg 3)

/-! ### The arguments of the gates -/

-- `goubinB2AOneRand`: for the width 3 the last gate (the XOR of the gates 5 and 3) has
-- arguments that are not jointly simulatable from one share index.
#guard badGates (goubinB2AOneRand 1) == []
#guard badGates (goubinB2AOneRand 2) == []
#guard badGates (goubinB2AOneRand 3) == [6]
-- `goubinA2BOneRand`: from the width 2 some gates fail.
#guard badGates (goubinA2BOneRand 1) == []
#guard badGates (goubinA2BOneRand 2) == [8, 10, 12, 14]
#guard badGates (goubinA2BOneRand 3) == [8, 10, 12, 15, 17, 19]

end MaskingTest.PINIMixed.Robust
