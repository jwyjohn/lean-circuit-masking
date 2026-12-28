/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RobustLower
public import Masking.Robust.Linear
public import Masking.Gadgets.Linear

/-!
# Glitch-robust PINI: composed circuits with conversions

## Main definitions

* `Masking.PINIMixed.allReg c`: the circuit `c` with each gate marked as a register gate.
  This is the weak marking model of `Masking.RegisterCircuit`: the wire in front of each register
  is not a probe position. In this model glitch-robust PINI is PINI
  (`isRobustPINI_allReg_iff`).
* `Masking.PINIMixed.robustAdder`: the gadget `A2B ∘ add ∘ (B2A ∥ B2A)` for arbitrary gadgets,
  and `robustAdderExt`, its extension map. The glitches go from each stage into the next stage.
* `Masking.PINIMixed.goubinB2AReg k`: the two-share conversion with one random word and three
  explicit registers (basis `Masking.regSignature`). The test modules of this directory evaluate
  it: it is glitch-robust 1-PINI for `k = 1` and `k = 2` and it is not for `k = 3`.

## Main statements

* `Masking.PINIMixed.robustAdder_isRobustPINI`: the adder through the arithmetic domain is
  glitch-robust `t`-PINI if its three parts are glitch-robust `t`-PINI.
* `Masking.PINIMixed.robustAdder_implements`: it computes `x + y` on Boolean sharings.
* `Masking.PINIMixed.circuitAdder_isRobustPINI`: the same for circuits with registers. The
  share-wise addition can have each set of registers.
* `Masking.PINIMixed.allRegAdder_isRobustPINI`: an instance for each pair of PINI conversion
  circuits in the weak marking model.

## The status of the conversions with one random word

The file `Masking.Explore.PINIMixed.RobustLower` proves that a glitch-robust 1-PINI conversion
needs a register, and that the joint value of the arguments of each combinational gate must be
simulatable from one share index. The evaluations in the test modules show that the netlist
`Masking.goubinB2AOneRand` has a gate that fails this condition for `k = 3`, and that the netlist
`Masking.goubinA2BOneRand` has such gates for `k = 2` and `k = 3`. Thus no placement of explicit
registers repairs these netlists for these widths. A glitch-robust 1-PINI conversion with
explicit registers for each width is an open point of this directory.
-/

@[expose] public section

namespace Masking

namespace PINIMixed

open Cslib.Circuits

/-! ### The weak marking model: each gate is a register gate -/

section AllReg

variable {σ : Signature.{0}} {ι κ : Type*} {nI nO n : ℕ} {V : Type*}

/-- The circuit with each gate marked as a register gate. -/
def allReg (c : MaskedCircuit σ ι κ nI nO) : RegisterCircuit σ ι κ nI nO :=
  { c with isReg := fun _ => true }

/-- With each gate marked, a glitch-extended probe observes its wire only. -/
theorem glitchExt_allReg (c : MaskedCircuit σ ι κ nI nO)
    (w : Option (Wire c.inputCount c.size)) : (allReg c).glitchExt w = {w} := by
  rcases w with _ | (a | j)
  · rfl
  · rfl
  · exact (allReg c).glitchExt_of_isReg j rfl

/-- With each gate marked, the register count is the gate count. -/
theorem regCount_allReg (c : MaskedCircuit σ ι κ nI nO) : (allReg c).regCount = c.size := by
  change (Finset.univ.filter fun _ : Fin c.size => true = true).card = c.size
  simp

/-- With each gate marked, glitch-robust PINI is PINI. The marking model does not have the wire
in front of a register as a probe position. Thus this statement gives no protection against a
glitch in front of a register. -/
theorem isRobustPINI_allReg_iff [Inhabited V] [Fintype V] [DecidableEq V] [Fintype κ]
    (c : MaskedCircuit σ ι κ n n) (I : Interpretation σ V) (t : ℕ) :
    IsRobustPINI (c.toGadget I) (allReg c).glitchExt t ↔ IsPINI (c.toGadget I) t := by
  rw [show (allReg c).glitchExt = fun w => {w} from funext (glitchExt_allReg c)]
  exact isRobustPINI_singleton_iff

end AllReg

/-! ### The adder through the arithmetic domain, with glitches -/

section Adder

variable {n : ℕ} {V RB WB Radd Wadd RA WA : Type*}

/-- The two outputs of a parallel pair as the inputs 0 and 1 of the next gadget. -/
def pairIdx : Fin 2 → Fin 1 ⊕ Fin 1 := fun a => if a = 0 then .inl 0 else .inr 0

/-- The adder `GA ∘ Gadd ∘ (GB ∥ GB)`. Its inputs are the two operands. -/
def robustAdder (GB : Gadget (Fin 1) (Fin 1) n n V RB WB)
    (Gadd : Gadget (Fin 2) (Fin 1) n n V Radd Wadd) (GA : Gadget (Fin 1) (Fin 1) n n V RA WA) :
    Gadget (Fin 1 ⊕ Fin 1) (Fin 1) n n V (((RB × RB) × Radd) × RA) (((WB ⊕ WB) ⊕ Wadd) ⊕ WA) :=
  GA.comp (Gadd.comp ((GB.par GB).comapOutputs pairIdx))

variable [DecidableEq WB] [DecidableEq Wadd] [DecidableEq WA]

/-- The extension map of the adder. A probe in a stage observes its extended probe in this
stage. Each marked input wire of a stage is replaced by the extended probe on the output share
of the stage before. -/
def robustAdderExt (GB : Gadget (Fin 1) (Fin 1) n n V RB WB)
    (Gadd : Gadget (Fin 2) (Fin 1) n n V Radd Wadd) (extB : WB → Finset WB)
    (extAdd : Wadd → Finset Wadd) (extA : WA → Finset WA)
    (srcAdd : Wadd → Option (Fin 2 × Fin n)) (srcA : WA → Option (Fin 1 × Fin n)) :
    ((WB ⊕ WB) ⊕ Wadd) ⊕ WA → Finset (((WB ⊕ WB) ⊕ Wadd) ⊕ WA) :=
  compExt (Gadd.comp ((GB.par GB).comapOutputs pairIdx))
    (compExt ((GB.par GB).comapOutputs pairIdx) (parExt extB extB) extAdd srcAdd) extA srcA

variable [Fintype RB] [Fintype Radd] [Fintype RA] [DecidableEq V]

/-- **Composition with glitches.** The adder through the arithmetic domain is glitch-robust
`t`-PINI if the conversion `GB`, the addition `Gadd`, and the conversion `GA` are glitch-robust
`t`-PINI. The conclusion includes the glitches that go from one stage into the next stage. -/
theorem robustAdder_isRobustPINI {GB : Gadget (Fin 1) (Fin 1) n n V RB WB}
    {Gadd : Gadget (Fin 2) (Fin 1) n n V Radd Wadd} {GA : Gadget (Fin 1) (Fin 1) n n V RA WA}
    {extB : WB → Finset WB} {extAdd : Wadd → Finset Wadd} {extA : WA → Finset WA}
    {srcAdd : Wadd → Option (Fin 2 × Fin n)} {srcA : WA → Option (Fin 1 × Fin n)} {t : ℕ}
    (hB : IsRobustPINI GB extB t) (hAdd : IsRobustPINI Gadd extAdd t)
    (hA : IsRobustPINI GA extA t) (hextB : GB.IsExtension extB)
    (hextAdd : Gadd.IsExtension extAdd) (hsrcAdd : Gadd.IsInputMap srcAdd)
    (hsrcA : GA.IsInputMap srcA) :
    IsRobustPINI (robustAdder GB Gadd GA)
      (robustAdderExt GB Gadd extB extAdd extA srcAdd srcA) t := by
  have hpar : ((GB.par GB).comapOutputs pairIdx).IsExtension (parExt extB extB) :=
    Gadget.IsExtension.par hextB hextB
  exact hA.comp (hAdd.comp ((hB.par hB).comapOutputs pairIdx) hpar hsrcAdd)
    (Gadget.IsExtension.comp hextAdd hpar hsrcAdd) hsrcA

end Adder

/-- **Function.** The adder computes `x + y` on Boolean sharings, if `GB` and `GA` are correct
conversions and `Gadd` adds arithmetic sharings. -/
theorem robustAdder_implements {n k : ℕ} {RB WB Radd Wadd RA WA : Type*}
    {GB : Gadget (Fin 1) (Fin 1) n n (BitVec k) RB WB}
    {Gadd : Gadget (Fin 2) (Fin 1) n n (BitVec k) Radd Wadd}
    {GA : Gadget (Fin 1) (Fin 1) n n (BitVec k) RA WA}
    (hB : Implements GB (xorEncoding n k) (addEncoding n (BitVec k)) fun s => s)
    (hAdd : Implements Gadd (addEncoding n (BitVec k)) (addEncoding n (BitVec k))
      fun s _ => s 0 + s 1)
    (hA : Implements GA (addEncoding n (BitVec k)) (xorEncoding n k) fun s => s) :
    Implements (robustAdder GB Gadd GA) (xorEncoding n k) (xorEncoding n k)
      fun s _ => s (.inl 0) + s (.inr 0) := by
  intro x r l
  refine (hA _ r.2 l).trans ((hAdd _ r.1.2 l).trans ?_)
  exact congrArg₂ (· + ·) (hB (fun i => x (.inl i)) r.1.1.1 0) (hB (fun i => x (.inr i)) r.1.1.2 0)

/-! ### Circuits with registers -/

section Circuit

variable {n k : ℕ}

/-- The adder for two conversion circuits with registers and the share-wise addition with the
set of registers `isReg`. The extension map is the glitch map of each circuit, joined at each
circuit input that has a share as its source. -/
theorem circuitAdder_isRobustPINI
    (cB cA : RegisterCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (isReg : Fin (addGadget n k).size → Bool) {t : ℕ}
    (hB : IsRobustPINI (cB.toGadget (wordInterp k)) cB.glitchExt t)
    (hA : IsRobustPINI (cA.toGadget (wordInterp k)) cA.glitchExt t) :
    IsRobustPINI
      (robustAdder (cB.toGadget (wordInterp k)) ((addGadget n k).toGadget (wordInterp k))
        (cA.toGadget (wordInterp k)))
      (robustAdderExt (cB.toGadget (wordInterp k)) ((addGadget n k).toGadget (wordInterp k))
        cB.glitchExt (RegisterCircuit.mk (addGadget n k) isReg).glitchExt cA.glitchExt
        (RegisterCircuit.mk (addGadget n k) isReg).inputSrc cA.inputSrc) t :=
  robustAdder_isRobustPINI hB (addGadget_isRobustPINI n k t isReg) hA
    (cB.isExtension_glitchExt _)
    ((RegisterCircuit.mk (addGadget n k) isReg).isExtension_glitchExt _)
    ((RegisterCircuit.mk (addGadget n k) isReg).isInputMap_inputSrc _)
    (cA.isInputMap_inputSrc _)

/-- An instance in the weak marking model: each pair of `t`-PINI conversion circuits, with each
gate marked as a register gate, gives a glitch-robust `t`-PINI adder. The share-wise addition
has no register. The register count is `2 * cB.size + cA.size`. -/
theorem allRegAdder_isRobustPINI (cB cA : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    {t : ℕ} (hB : IsPINI (cB.toGadget (wordInterp k)) t)
    (hA : IsPINI (cA.toGadget (wordInterp k)) t) :
    IsRobustPINI
      (robustAdder (cB.toGadget (wordInterp k)) ((addGadget n k).toGadget (wordInterp k))
        (cA.toGadget (wordInterp k)))
      (robustAdderExt (cB.toGadget (wordInterp k)) ((addGadget n k).toGadget (wordInterp k))
        (allReg cB).glitchExt (addGadget n k).combinational.glitchExt (allReg cA).glitchExt
        (addGadget n k).combinational.inputSrc (allReg cA).inputSrc) t :=
  circuitAdder_isRobustPINI (allReg cB) (allReg cA) (fun _ => false)
    ((isRobustPINI_allReg_iff cB _ t).mpr hB) ((isRobustPINI_allReg_iff cA _ t).mpr hA)

end Circuit

/-! ### The conversion with one random word and three explicit registers -/

/-- The program of `Masking.goubinB2AOneRand` with three explicit registers: after the gate
`a = x₁ ⊕ γ` (for its use in `v`), after the gate `t`, and after the gate `w`. The last gate is
the XOR of two register outputs. The longest path has two registers. -/
def goubinB2ARegBody (k : ℕ) :
    BuildM (regSignature (wordSignature k)) (1 * 2 + 1) (List (List WireId)) := do
  let x₁ := shareId 2 0 0
  let x₂ := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let a ← emitL (.gate .xor) [x₁, γ]
  let aR ← emitL .reg [a]
  let b ← emitL (.gate .xor) [x₂, γ]
  let u ← emitL (.gate .sub) [x₁, γ]
  let t ← emitL (.gate .xor) [u, a]
  let tR ← emitL .reg [t]
  let v ← emitL (.gate .xor) [aR, x₂]
  let w ← emitL (.gate .sub) [v, x₂]
  let wR ← emitL .reg [w]
  let A ← emitL (.gate .xor) [wR, tR]
  pure [[A, b]]

/-- The two-share Boolean to arithmetic conversion with one random word and three explicit
registers. It has 7 combinational gates and 3 registers. -/
def goubinB2AReg (k : ℕ) :
    RegisterCircuit (regSignature (wordSignature k)) (Fin 1) (Fin 1) 2 2 :=
  (MaskedCircuit.build 1 2 2 1 1 (goubinB2ARegBody k)).withRegs

/-- The circuit has 10 gates: 7 combinational gates and 3 registers. -/
theorem goubinB2AReg_size (k : ℕ) : (goubinB2AReg k).size = 10 := rfl

/-- The circuit has one random word. -/
theorem goubinB2AReg_randCount (k : ℕ) : (goubinB2AReg k).randCount = 1 := rfl

end PINIMixed

end Masking
