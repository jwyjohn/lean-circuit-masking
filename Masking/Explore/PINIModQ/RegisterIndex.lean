/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Stage

/-!
# Boolean evaluation of the register predicate

The Boolean interpretation reads the operation tag of each gate.
Its result agrees with the register predicate at every index.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed.Pipeline Cslib.Circuits

/-- Read the operation tag without inspecting any data word. -/
def marking (k : ℕ) : Interpretation (regSignature (wordSignature k)) Bool :=
  fun op _ => op.isReg

private theorem marking_eq {u g k : ℕ} (p : Program (regSignature (wordSignature k)) u g) :
    p.eval (marking k) (fun _ => false) = isRegGate p := by
  induction p with
  | empty => exact funext fun j => j.elim0
  | gate p line ih =>
    funext j
    cases j using Fin.lastCases with
    | last => rw [Program.eval_gate_last]; simp [Line.eval,marking,isRegGate]
    | cast j => rw [Program.eval_gate_castSucc,ih]; simp [isRegGate]

/-- Use the Boolean evaluation of the gate tags as the register predicate. -/
abbrev indexedCircuit {n k m : ℕ} (a : Stage n k (Fin m) (Fin 1)) :
    RegisterCircuit (regSignature (wordSignature k)) (Fin m) (Fin 1) n n where
  toMaskedCircuit := a.circuit.toMaskedCircuit
  isReg := a.circuit.program.eval (marking k) (fun _ => false)

/-- Evaluating the register predicate returns exactly the compiler's marking. -/
theorem indexedCircuit_eq {n k m : ℕ} (a : Stage n k (Fin m) (Fin 1)) :
    indexedCircuit a = a.circuit :=
  congrArg (RegisterCircuit.mk a.circuit.toMaskedCircuit) (marking_eq a.circuit.program)

end Masking.PINIModQ
