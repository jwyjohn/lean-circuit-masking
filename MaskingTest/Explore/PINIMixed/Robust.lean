/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Evaluations for the glitch-robust conversions

The checks are compiled evaluations. They use the two-share conversions with one random word,
`Masking.goubinB2AOneRand` and `Masking.goubinA2BOneRand`, and the widths 1, 2, 3.

* `robustOne` decides glitch-robust 1-PINI with the two conditions of
  `Masking.isRobustPINI_one_iff`.
* `argsOk` checks whether the arguments of one combinational gate are jointly
  simulatable from at most one share index. The condition in
  `Masking.PINIMixed.IsRobustPINI.simulatable_args` still applies after a change
  that leaves the gate combinational and preserves its joint argument law
  for every input. The A2B checks find failing gates at widths two and three.
-/

namespace MaskingTest.PINIMixed.Robust

open Masking Masking.PINIMixed Cslib.Circuits

/-- Compare the multiset of observations to that for the same share with a zero partner. -/
private def checkShare {k : ℕ} {R W : Type} [Fintype R] [DecidableEq W]
    (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W) (P : Finset W) (j : Fin 2) : Bool :=
  let dist (a b : BitVec k) :=
    Finset.univ.val.map (G.obs P (fun _ i => if i = j then a else b))
  decide (∀ a b, dist a b = dist a 0)

/-- Any set of at most one index is contained in a singleton. -/
private def checkOne {k : ℕ} {R W : Type} [Fintype R] [DecidableEq W]
    (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W) (P : Finset W) : Bool :=
  checkShare G P 0 || checkShare G P 1

/-- Decide glitch-robust 1-PINI for a two-share circuit with one input and one output. -/
def robustOne {σ : Signature.{0}} {k : ℕ} (I : Interpretation σ (BitVec k))
    (c : RegisterCircuit σ (Fin 1) (Fin 1) 2 2) : Bool :=
  let G := c.toGadget I
  decide ((∀ w, checkOne G (c.glitchExt w)) ∧
    ∀ j, checkShare G ((G.outWiresAt {j}).biUnion c.glitchExt) j)

/-- The circuit with the register marking given by the bits of `m`. -/
def mark {k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2) (m : ℕ) :
    RegisterCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  { c with isReg := fun j => m.testBit j.val }

/-- The joint value of the arguments of gate `j` is simulatable from one share index. -/
def argsOk {k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (j : Fin c.size) : Bool :=
  checkOne (c.toGadget (wordInterp k))
    (Finset.univ.image fun i => some ((c.program.lines j).wires i))

/-- The gates that fail the condition `argsOk`. -/
def badGates {k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2) : List ℕ :=
  ((List.finRange c.size).filter fun j => !argsOk c j).map (·.val)

/-- The markings of the 7 gates of `goubinB2AOneRand k` that are glitch-robust 1-PINI. -/
def good (k : ℕ) : List ℕ :=
  (List.range 128).filter fun m => robustOne (wordInterp k) (mark (goubinB2AOneRand k) m)

/-- The number of marked gates of the marking `m`. -/
def weight (m : ℕ) : ℕ := ((List.range 7).filter fun j => m.testBit j).length

/-! ### Without registers -/

-- Check the actual combinational circuit also at width one.
#guard !robustOne (wordInterp 1) (goubinB2AOneRand 1).combinational
-- For the widths 2 and 3 they are not robust (theorems: `goubinB2AOneRand_not_isRobustPINI`,
-- `goubinA2BOneRand_not_isRobustPINI`, for each width from 2).
#guard !robustOne (wordInterp 2) (goubinB2AOneRand 2).combinational
#guard !robustOne (wordInterp 3) (goubinB2AOneRand 3).combinational
#guard !robustOne (wordInterp 2) (goubinA2BOneRand 2).combinational

/-! ### The marking model: each set of marked gates of `goubinB2AOneRand 2` -/

-- Check all markings together. Bit 6 marks the last gate.
#guard
  let ms := good 2
  ms.contains 127 && !ms.contains 0 &&
    (ms.filter fun m => weight m ≤ 1).isEmpty &&
    ((ms.filter fun m => weight m == 2).all fun m => m.testBit 6) &&
    ms.contains 65 &&
    (ms.filter fun m => !m.testBit 6 && weight m ≤ 2).isEmpty && ms.contains 41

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
-- The argument check finds gates at widths 2 and 3 for `goubinA2BOneRand`.
#guard badGates (goubinA2BOneRand 1) == []
#guard badGates (goubinA2BOneRand 2) == [8, 10, 12, 14]
#guard badGates (goubinA2BOneRand 3) == [8, 10, 12, 15, 17, 19]

end MaskingTest.PINIMixed.Robust
