/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Stage

/-!
# Indexed register marks

Collect the register flags once in program order. Looking up a mark
then takes one array access. Equality with the original circuit covers
every mark, including gates outside the cones of the outputs.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Stage
open Cslib.Circuits
variable {k n g m : ℕ} {O : Type}

/-- Walk the program backwards, placing each flag before the remaining flags. -/
def flags : {g : ℕ} → Program (regSignature (wordSignature k)) n g → List Bool → List Bool
  | _, .empty, acc => acc
  | _, .gate p line, acc => flags p (line.op.isReg :: acc)

/-- The program traversal returns the flags of exactly the register operations. -/
theorem flags_eq (p : Program (regSignature (wordSignature k)) n g) (acc : List Bool) :
    flags p acc = List.ofFn (isRegGate p) ++ acc := by
  induction p generalizing acc with
  | empty => simp [flags]
  | gate p line ih =>
    rw [flags,ih,List.ofFn_succ',List.concat_eq_append]
    simp [isRegGate]

/-- A table of marks with the same index type as the program. -/
def markTable (p : Program (regSignature (wordSignature k)) n g) : Vector Bool g :=
  ⟨(flags p []).toArray,by simp [flags_eq]⟩

/-- Every table entry agrees with the ordinary lookup. -/
theorem indexMarks_eq (p : Program (regSignature (wordSignature k)) n g) :
    (markTable p).get = isRegGate p := by
  funext i
  simp [markTable,Vector.get,flags_eq]
  rfl

/-- Emit the same program with an index of its register gates. -/
def indexedCircuit (F : Stage n k (Fin m) O) :
    RegisterCircuit (regSignature (wordSignature k)) (Fin m) O n n :=
  { F.circuit with isReg := (markTable F.circuit.program).get }

/-- The indexed circuit equals the original register circuit. -/
theorem indexedCircuit_eq (F : Stage n k (Fin m) O) : F.indexedCircuit = F.circuit := by
  unfold indexedCircuit
  rw [indexMarks_eq]
  rfl

end Masking.PINIMixed.Pipeline.Stage
