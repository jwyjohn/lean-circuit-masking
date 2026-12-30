/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.TreeConversion
public import Masking.Explore.PINIConv.RecProgram

/-!
# Stable values as an ordinary word circuit

Each register becomes a shift by zero. The program retains every wire,
its stable value, the full tape, the source map and every output.
-/

@[expose] public section

namespace Masking.PINIModQ
open Cslib.Circuits PINIMixed PINIConv

variable {n k u g : ℕ}

/-- Replace a register by a unary identity with the same input wire. -/
def stableLine (l : Line (regSignature (wordSignature k)) u g) :
    Line (wordSignature k) u g :=
  match l with
  | ⟨.reg,w⟩ => ⟨.shl 0,w⟩
  | ⟨.gate op,w⟩ => ⟨op,w⟩

/-- Translate every line in order, preserving gate indices. -/
def stableProgram :
    {g : ℕ} → Program (regSignature (wordSignature k)) u g → Program (wordSignature k) u g
  | _, .empty => .empty
  | _, .gate p l => .gate (stableProgram p) (stableLine l)

private theorem stableEval (p : Program (regSignature (wordSignature k)) u g)
    (x : Fin u → BitVec k) :
    (stableProgram p).eval (wordInterp k) x = p.eval (regInterp (wordInterp k)) x := by
  induction p with
  | empty => exact funext fun i => i.elim0
  | gate p l ih =>
    funext i
    rw [stableProgram]
    cases i using Fin.lastCases with
    | cast i => rw [Program.eval_gate_castSucc,Program.eval_gate_castSucc,ih]
    | last =>
      rw [Program.eval_gate_last,Program.eval_gate_last,ih]
      rcases l with ⟨_ | op,w⟩ <;> simp [stableLine,Line.eval,regInterp,wordInterp]

/-- A word circuit with the same size, tape and wire indices. -/
def stable (c : RegisteredConversion n k) : Rec.Circuit n k where
  inputCount := c.inputCount
  randCount := c.randCount
  size := c.size
  program := stableProgram c.program
  src := c.src
  out := c.out

/-- Equality includes all internal wire functions. -/
theorem stable_gadget (c : RegisteredConversion n k) :
    (stable c).toGadget (wordInterp k) = c.toGadget (regInterp (wordInterp k)) := by
  have h : ((stable c).toGadget (wordInterp k)).wire =
      (c.toGadget (regInterp (wordInterp k))).wire := by
    funext w x r
    cases w with
    | none => rfl
    | some w =>
      have h : (stable c).inputVec x r = c.inputVec x r := by
        funext a
        simp only [MaskedCircuit.inputVec,stable]
        cases c.src a <;> rfl
      change (stableProgram c.program).trace (wordInterp k) ((stable c).inputVec x r) w =
        c.program.trace (regInterp (wordInterp k)) (c.inputVec x r) w
      simp only [Program.trace,stableEval,h]
  exact congrArg (fun w => Gadget.mk w c.out) h

/-- Robust PINI implies ordinary PINI on the circuit of stable values. -/
theorem stable_isPINI (c : RegisteredConversion n k) {t : ℕ}
    (h : IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) :
    IsPINI ((stable c).toGadget (wordInterp k)) t := by
  rw [stable_gadget]
  exact h.isPINI (c.isExtension_glitchExt _)

end Masking.PINIModQ
