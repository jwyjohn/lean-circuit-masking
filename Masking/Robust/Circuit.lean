/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Masked
public import Masking.Robust.Relations

/-!
# Circuits with registers and glitch-extended probes

A glitch is a transient value on a wire before the signals of a clock cycle are stable.
The glitch-robust probing model gives the worst case: a probe on a wire gives all stable signals
that go to this wire through combinational logic. The stable signals are the circuit inputs and
the outputs of the registers.

## Main definitions

* `Masking.RegisterCircuit σ ι κ nI nO`: a masked circuit together with its set of register gates.
* `Masking.glitchCone p isReg j`: the stable signals in the combinational cone of gate `j`.
  The cone stops at a register.
* `Masking.RegisterCircuit.glitchExt`: the glitch-extended probe of each wire. This is an
  extension map for the gadget of the circuit. Thus the notions of `Masking.Robust.Notions` apply.
* `Masking.MaskedCircuit.combinational`: a masked circuit as a circuit without registers.
* `Masking.regSignature σ`, `Masking.regInterp I`: the gate basis `σ` with one more gate, the
  register `RegOp.reg`. A register has one input. Its value is the value of its input.
* `Masking.MaskedCircuit.withRegs`: a masked circuit on the basis `regSignature σ`, where the
  register gates are the gates with the operation `RegOp.reg`.

## Main statements

* `Masking.glitchCone_of_isReg` and `Masking.glitchCone_of_not_isReg`: the two rules of the
  recursive definition in the literature (Müller and Moradi, Algorithm 1).
* `Masking.RegisterCircuit.isExtension_glitchExt`: a glitch-extended probe determines the stable
  value of its wire. Thus each glitch-robust notion gives the standard notion.
* `Masking.RegisterCircuit.isRobustPINI_of_wireSupport`: a circuit is glitch-robust PINI for each
  order and for each set of registers, if it obeys two conditions. Each wire depends on shares with
  one index only, and each output share `j` is a wire with the index `j`.
* `Masking.MaskedCircuit.withRegs_register`: in a circuit with explicit registers, the input of
  each register is a wire of the circuit.

## The model

The circuit has no cycles and no time. This is a circuit execution in the sense of Cassiers and
Standaert, Definition 4: each gate of the program is one gate in one clock cycle.

In the literature, a register is a gate with one input. A probe on the input of the register gives
the combinational cone in front of the register. A probe on the output of the register gives one
stable value.

The structure `RegisterCircuit` lets the user mark each gate as a register gate. If the user marks
a gate that computes a function, the wire between this function and the register is not a wire of
the program. Then no probe can observe this wire, and the model is too weak. The basis
`regSignature σ` does not have this problem: its register is a separate gate. Use
`MaskedCircuit.withRegs` for the model of a concrete gadget.

## References

* G. Cassiers, F.-X. Standaert, *Provably Secure Hardware Masking in the Transition- and
  Glitch-Robust Probing Model: Better Safe than Sorry*, TCHES 2021 (2), Section 4.
* N. Müller, A. Moradi, *Robust but Relaxed Probing Model*, TCHES 2024 (4), Algorithm 1.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {σ : Signature.{0}} {n g : ℕ}

/-! ### The combinational cone -/

/-- The stable signals in the combinational cone of gate `j`: the circuit inputs and the outputs
of the registers. The cone of a register contains the output of this register only. -/
def glitchCone : {g : ℕ} → Program σ n g → (Fin g → Bool) → Fin g → Finset (Wire n g)
  | _, .empty, _, j => j.elim0
  | g + 1, .gate p line, isReg, j =>
      if h : j.val < g then
        (glitchCone p (fun i => isReg i.castSucc) ⟨j.val, h⟩).image Wire.castSucc
      else if isReg j then {.gate j}
      else Finset.univ.biUnion fun i =>
        (Wire.elim (fun a => {.input a}) (glitchCone p fun i => isReg i.castSucc)
          (line.wires i)).image Wire.castSucc

/-- The glitch-extended probe of a wire. The extended probe of a circuit input is this input. -/
def glitchWire (p : Program σ n g) (isReg : Fin g → Bool) : Wire n g → Finset (Wire n g) :=
  Wire.elim (fun a => {.input a}) (glitchCone p isReg)

@[simp]
theorem glitchWire_input (p : Program σ n g) (isReg : Fin g → Bool) (a : Fin n) :
    glitchWire p isReg (.input a) = {.input a} := rfl

@[simp]
theorem glitchWire_gate (p : Program σ n g) (isReg : Fin g → Bool) (j : Fin g) :
    glitchWire p isReg (.gate j) = glitchCone p isReg j := rfl

theorem glitchCone_castSucc (p : Program σ n g) (line : Line σ n g) (isReg : Fin (g + 1) → Bool)
    (j : Fin g) : glitchCone (p.gate line) isReg j.castSucc =
      (glitchCone p (fun i => isReg i.castSucc) j).image Wire.castSucc := by
  simp [glitchCone]

theorem glitchWire_castSucc (p : Program σ n g) (line : Line σ n g) (isReg : Fin (g + 1) → Bool)
    (w : Wire n g) : glitchWire (p.gate line) isReg w.castSucc =
      (glitchWire p (fun i => isReg i.castSucc) w).image Wire.castSucc := by
  cases w with
  | input a => simp
  | gate j => simp [glitchCone_castSucc]

theorem glitchCone_last (p : Program σ n g) (line : Line σ n g) (isReg : Fin (g + 1) → Bool) :
    glitchCone (p.gate line) isReg (Fin.last g) =
      if isReg (Fin.last g) then {.gate (Fin.last g)}
      else Finset.univ.biUnion fun i =>
        (glitchWire p (fun i => isReg i.castSucc) (line.wires i)).image Wire.castSucc := by
  simp [glitchCone, glitchWire]

/-- The glitch-extended probe on the output of a register gives this output only. -/
theorem glitchCone_of_isReg (p : Program σ n g) (isReg : Fin g → Bool) (j : Fin g)
    (h : isReg j = true) : glitchCone p isReg j = {.gate j} := by
  induction p with
  | empty => exact j.elim0
  | gate p line ih =>
    induction j using Fin.lastCases with
    | last => rw [glitchCone_last, ite_eq_left h]
    | cast j => rw [glitchCone_castSucc, ih _ j h, Finset.image_singleton, Wire.castSucc_gate]

/-- The glitch-extended probe on the output of a combinational gate is the union of the
glitch-extended probes on the inputs of the gate. -/
theorem glitchCone_of_not_isReg (p : Program σ n g) (isReg : Fin g → Bool) (j : Fin g)
    (h : isReg j = false) :
    glitchCone p isReg j =
      Finset.univ.biUnion fun i => glitchWire p isReg ((p.lines j).wires i) := by
  induction p with
  | empty => exact j.elim0
  | gate p line ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [glitchCone_last, ite_eq_right (by simp [h]), Program.lines_gate_last]
      refine Finset.biUnion_congr rfl fun i _ => ?_
      rw [Line.mapWires_wires, Wire.Renaming.castSucc_apply, glitchWire_castSucc]
    | cast j =>
      rw [glitchCone_castSucc, ih _ j h, Program.lines_gate_castSucc, Finset.biUnion_image]
      refine Finset.biUnion_congr rfl fun i _ => ?_
      rw [Line.mapWires_wires, Wire.Renaming.castSucc_apply, glitchWire_castSucc]

/-- The values of the stable signals in the cone of a wire determine the value of the wire. -/
theorem trace_eq_of_glitchWire {V : Type*} (p : Program σ n g) (isReg : Fin g → Bool)
    (I : Interpretation σ V) (x x' : Fin n → V) (w : Wire n g)
    (h : ∀ v ∈ glitchWire p isReg w, p.trace I x v = p.trace I x' v) :
    p.trace I x w = p.trace I x' w := by
  induction p with
  | empty =>
    cases w with
    | input a => exact h _ (by simp)
    | gate j => exact j.elim0
  | gate p line ih =>
    have old (w : Wire n _) (hw : ∀ v ∈ glitchWire (p.gate line) isReg w.castSucc,
        (p.gate line).trace I x v = (p.gate line).trace I x' v) :
        p.trace I x w = p.trace I x' w := by
      refine ih (fun i => isReg i.castSucc) w fun v hv => ?_
      have e := hw v.castSucc (by
        rw [glitchWire_castSucc]
        exact Finset.mem_image_of_mem _ hv)
      rwa [Program.trace_gate_castSucc, Program.trace_gate_castSucc] at e
    cases w with
    | input a => exact h _ (by simp)
    | gate j =>
      induction j using Fin.lastCases with
      | cast j =>
        rw [← Wire.castSucc_gate, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact old (.gate j) h
      | last =>
        by_cases hr : isReg (Fin.last _) = true
        · exact h _ (by simp [glitchCone_last, hr])
        · have e (i) : p.trace I x (line.wires i) = p.trace I x' (line.wires i) := by
            refine old _ fun v hv => h v ?_
            rw [glitchWire_gate, glitchCone_last, ite_eq_right hr]
            rw [glitchWire_castSucc] at hv
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
          change (p.gate line).eval I x (Fin.last _) = (p.gate line).eval I x' (Fin.last _)
          rw [Program.eval_gate_last, Program.eval_gate_last]
          exact congrArg (I line.op) (funext e)

/-- A stable signal in the cone of a wire depends on inputs of this wire only. -/
theorem wireSupport_subset_of_mem_glitchWire (p : Program σ n g) (isReg : Fin g → Bool)
    {w v : Wire n g} (hv : v ∈ glitchWire p isReg w) : p.wireSupport v ⊆ p.wireSupport w := by
  induction p with
  | empty =>
    cases w with
    | input a => rw [Finset.mem_singleton.mp hv]
    | gate j => exact j.elim0
  | gate p line ih =>
    have old (w : Wire n _) {v} (hv : v ∈ glitchWire (p.gate line) isReg w.castSucc) :
        (p.gate line).wireSupport v ⊆ p.wireSupport w := by
      rw [glitchWire_castSucc] at hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      rw [Program.wireSupport_gate_castSucc]
      exact ih _ hu
    cases w with
    | input a => rw [Finset.mem_singleton.mp hv]
    | gate j =>
      induction j using Fin.lastCases with
      | cast j =>
        rw [← Wire.castSucc_gate, Program.wireSupport_gate_castSucc]
        exact old (.gate j) hv
      | last =>
        rw [glitchWire_gate, glitchCone_last] at hv
        split at hv
        · rw [Finset.mem_singleton.mp hv]
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
          rw [← glitchWire_castSucc p line isReg] at hi
          intro a ha
          rw [Program.wireSupport_gate_last, Line.mem_inputSupport]
          exact ⟨i, old _ hi ha⟩

/-! ### Circuits with registers -/

/-- A masked circuit together with its set of register gates. See the module documentation for
the meaning of a register gate that computes a function. -/
structure RegisterCircuit (σ : Signature.{0}) (ι κ : Type*) (nI nO : ℕ) extends
    MaskedCircuit σ ι κ nI nO where
  /-- The set of the register gates. -/
  isReg : Fin size → Bool

/-- A masked circuit without registers. -/
def MaskedCircuit.combinational {ι κ : Type*} {nI nO : ℕ} (c : MaskedCircuit σ ι κ nI nO) :
    RegisterCircuit σ ι κ nI nO :=
  { c with isReg := fun _ => false }

namespace RegisterCircuit

variable {ι κ : Type*} {nI nO m : ℕ} {V : Type*}

/-- The number of registers. -/
def regCount (c : RegisterCircuit σ ι κ nI nO) : ℕ :=
  (Finset.univ.filter fun j => c.isReg j = true).card

/-- The glitch-extended probe of each wire: the circuit inputs and the register outputs in its
combinational cone. This is an extension map for `c.toGadget I`. -/
def glitchExt (c : RegisterCircuit σ ι κ nI nO) :
    Option (Wire c.inputCount c.size) → Finset (Option (Wire c.inputCount c.size))
  | none => {none}
  | some w => (glitchWire c.program c.isReg w).image some

@[simp]
theorem glitchExt_none (c : RegisterCircuit σ ι κ nI nO) : c.glitchExt none = {none} := rfl

@[simp]
theorem glitchExt_input (c : RegisterCircuit σ ι κ nI nO) (a : Fin c.inputCount) :
    c.glitchExt (some (.input a)) = {some (.input a)} := rfl

/-- The glitch-extended probe on the output of a register gives this output only. -/
theorem glitchExt_of_isReg (c : RegisterCircuit σ ι κ nI nO) (j : Fin c.size)
    (h : c.isReg j = true) : c.glitchExt (some (.gate j)) = {some (.gate j)} := by
  simp [glitchExt, glitchCone_of_isReg _ _ _ h]

/-- The glitch-extended probe on the output of a combinational gate is the union of the
glitch-extended probes on the inputs of the gate. -/
theorem glitchExt_of_not_isReg (c : RegisterCircuit σ ι κ nI nO) (j : Fin c.size)
    (h : c.isReg j = false) :
    c.glitchExt (some (.gate j)) =
      Finset.univ.biUnion fun i => c.glitchExt (some ((c.program.lines j).wires i)) := by
  simp only [glitchExt, glitchWire_gate, glitchCone_of_not_isReg _ _ _ h, Finset.biUnion_image]

/-- A glitch-extended probe determines the stable value of its wire. -/
theorem isExtension_glitchExt [Inhabited V] (c : RegisterCircuit σ ι κ nI nO)
    (I : Interpretation σ V) : (c.toGadget I).IsExtension c.glitchExt := by
  rintro (_ | w) x x' r r' h v hv
  · rw [Finset.mem_singleton.mp hv]
    rfl
  · rw [Finset.mem_singleton.mp hv]
    exact trace_eq_of_glitchWire c.program c.isReg I _ _ w fun u hu =>
      h (some u) (Finset.mem_image_of_mem some hu)

/-! ### Share-isolating circuits -/

/-- A sufficient condition for glitch-robust PINI for each order. The set of registers can be
arbitrary. The map `idx` gives one share index for each wire. There are two conditions:

* `h`: each share in the syntactic support of the wire `w` has the index `idx w`. In other words,
  each path from an input share to `w` starts at a share with this index.
* `hout`: each wire at the output position `j` has the index `j`.

The first condition alone is not sufficient. A circuit with no gates and with the output shares in
the reverse order obeys it, but this circuit is not PINI.

This is the case "glitches only" of Proposition 5 of Cassiers and Standaert, for the circuits that
they call share-isolating. -/
theorem isRobustPINI_of_wireSupport [Inhabited V] [DecidableEq V] [Fintype V] [Fintype κ]
    (c : RegisterCircuit σ ι κ m m) (I : Interpretation σ V)
    (idx : Wire c.inputCount c.size → Fin m)
    (h : ∀ w, ∀ a ∈ c.program.wireSupport w, ∀ i j, c.src a = .inl (i, j) → j = idx w)
    (hout : ∀ k j, ∀ w ∈ c.out k j, idx w = j) (t : ℕ) :
    IsRobustPINI (c.toGadget I) c.glitchExt t := by
  intro P A _
  refine ⟨P.eraseNone.image idx,
    Finset.card_image_le.trans (Finset.card_eraseNone_le _), simulatable_of_pointwise ?_⟩
  intro x x' hx r
  funext v
  obtain ⟨w, hw, hv⟩ := Finset.mem_biUnion.mp v.2
  change (c.toGadget I).wire v.1 x r = (c.toGadget I).wire v.1 x' r
  cases w with
  | none =>
    rw [Finset.mem_singleton.mp hv]
    rfl
  | some w =>
    obtain ⟨u, hu, hv⟩ := Finset.mem_image.mp hv
    rw [← hv]
    refine Program.trace_congr _ _ _ _ _ fun a ha => ?_
    have hs := wireSupport_subset_of_mem_glitchWire _ _ hu ha
    unfold MaskedCircuit.inputVec
    cases hc : c.src a with
    | inr q => rfl
    | inl p =>
      refine hx p.1 p.2 ?_
      rw [h w a hs p.1 p.2 hc]
      rcases Finset.mem_union.mp hw with hw | hw
      · exact Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_eraseNone.mpr hw))
      · obtain ⟨⟨k, j⟩, hj, hw⟩ := Finset.mem_image.mp hw
        rw [hout k j w hw]
        exact Finset.mem_union_left _ (Finset.mem_product.mp hj).2

end RegisterCircuit

/-! ### A gate basis with registers -/

/-- The operations of a gate basis with registers. -/
inductive RegOp (α : Type) where
  /-- A combinational gate. -/
  | gate (op : α)
  /-- A register. -/
  | reg
  deriving DecidableEq

/-- The test for a register. -/
def RegOp.isReg {α : Type} : RegOp α → Bool
  | .gate _ => false
  | .reg => true

/-- The gate basis `σ` with registers. A register has one input. -/
abbrev regSignature (σ : Signature.{0}) : Signature where
  Op := RegOp σ.Op
  Arity
    | .gate op => σ.Arity op
    | .reg => 1

/-- The interpretation of the gate basis with registers. The stable value of a register output is
the stable value of the register input. -/
def regInterp {V : Type*} (I : Interpretation σ V) : Interpretation (regSignature σ) V
  | .gate op, x => I op x
  | .reg, x => x 0

/-- The test for a register gate of a program. The theorem `isRegGate_eq` gives the relation with
`Program.lines`. The compiled evaluation of `Program.lines` is slow for a program with many
gates. Thus this definition does not use it. -/
def isRegGate : {g : ℕ} → Program (regSignature σ) n g → Fin g → Bool
  | _, .empty, j => j.elim0
  | g + 1, .gate p line, j => if h : j.val < g then isRegGate p ⟨j.val, h⟩ else line.op.isReg

/-- The register gates are the gates with the operation `RegOp.reg`. -/
theorem isRegGate_eq (p : Program (regSignature σ) n g) (j : Fin g) :
    isRegGate p j = (p.lines j).op.isReg := by
  induction p with
  | empty => exact j.elim0
  | gate p line ih =>
    induction j using Fin.lastCases with
    | last => simp [isRegGate, Program.lines_gate_last]
    | cast j =>
      rw [Program.lines_gate_castSucc, Line.mapWires_op, ← ih]
      simp [isRegGate]

/-- The circuit with registers for a masked circuit on the basis `regSignature σ`. The register
gates are the gates with the operation `RegOp.reg`. -/
def MaskedCircuit.withRegs {ι κ : Type*} {nI nO : ℕ}
    (c : MaskedCircuit (regSignature σ) ι κ nI nO) :
    RegisterCircuit (regSignature σ) ι κ nI nO :=
  { c with isReg := isRegGate c.program }

/-- The input of each explicit register is a wire of the circuit, and it has the same stable value
as the output of the register. Thus the probes on the input of a register are included in the
model. -/
theorem MaskedCircuit.withRegs_register {ι κ : Type*} {nI nO : ℕ} {V : Type*} [Inhabited V]
    (c : MaskedCircuit (regSignature σ) ι κ nI nO) (I : Interpretation σ V) (j : Fin c.size)
    (h : c.withRegs.isReg j = true) :
    ∃ i, ∀ x r,
      (c.withRegs.toGadget (regInterp I)).wire (some (.gate j)) x r =
        (c.withRegs.toGadget (regInterp I)).wire (some ((c.program.lines j).wires i)) x r := by
  have key (l : Line (regSignature σ) c.inputCount c.size) (hl : l.op.isReg = true) :
      ∃ i, ∀ (x : Fin c.inputCount → V) y,
        l.eval (regInterp I) x y = Wire.elim x y (l.wires i) := by
    obtain ⟨op, wires⟩ := l
    cases op with
    | gate op => exact absurd hl Bool.false_ne_true
    | reg => exact ⟨(0 : Fin 1), fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ := key (c.program.lines j) ((isRegGate_eq c.program j).symm.trans h)
  refine ⟨i, fun x r => ?_⟩
  exact (Program.lines_eval c.program (regInterp I) (c.inputVec x r) j).symm.trans (hi _ _)

end Masking
