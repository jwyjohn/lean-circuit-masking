/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Basis
public import Cslib.Computability.Circuit.Program

/-!
# A builder for straight-line programs

A CSLib `Program σ inputCount gateCount` has dependent indices.
Thus it is not easy to write a large program directly.
This file gives a state monad `BuildM` that adds one gate at a time.
The builder uses natural numbers as wire identifiers.

## Wire identifiers

* An identifier `id < inputCount` is the circuit input `id`.
* An identifier `inputCount + j` is the output of gate `j`.

## Main definitions

* `Masking.WireId`: a wire identifier.
* `Masking.resolve`: the conversion from a wire identifier to a CSLib `Wire`.
* `Masking.BuildState`: a program together with its gate count and an error flag.
* `Masking.BuildM`: the builder monad.
* `Masking.emit`: add one gate and return the identifier of its output.
* `Masking.emitL`: the same operation with a list of arguments.
* `Masking.freshRand`, `Masking.freshRands`: allocate identifiers from a supplied base.

## Implementation notes

The builder uses signatures in the universe `Type` only. All gate bases of this library are in
this universe.

The builder is total. An invalid gate argument or arity clears `ok` and skips the gate.
An invalid list index in `getWire` also clears `ok`. The caller supplies the base of the
random inputs. The allocation counter tracks requests. It does not track wire reads.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- A wire identifier. See the module documentation for the numbering. -/
abbrev WireId := ℕ

/-- Convert a wire identifier to a wire of a program with `size` gates.
The result is `none` if the identifier is out of range. -/
def resolve (inputCount size : ℕ) (id : WireId) : Option (Wire inputCount size) :=
  if h : id < inputCount then some (.input ⟨id, h⟩)
  else if h' : id - inputCount < size then some (.gate ⟨id - inputCount, h'⟩)
  else none

/-- The inverse direction of `resolve`: the identifier of a wire. -/
def Wire.toId {inputCount size : ℕ} : Wire inputCount size → WireId
  | .input i => i.val
  | .gate j => inputCount + j.val

/-- The state of the builder. -/
structure BuildState (σ : Signature.{0}) (inputCount : ℕ) where
  /-- The number of gates. -/
  size : ℕ
  /-- The program. -/
  program : Program σ inputCount size
  /-- `false` after an attempt to add a gate that is not well-formed. -/
  ok : Bool
  /-- The number of identifiers requested by the allocation functions. -/
  nextRand : ℕ

/-- The initial state: no gates. -/
def BuildState.empty (σ : Signature.{0}) (inputCount : ℕ) : BuildState σ inputCount :=
  ⟨0, .empty, true, 0⟩

/-- The builder monad. -/
abbrev BuildM (σ : Signature.{0}) (inputCount : ℕ) := StateM (BuildState σ inputCount)

variable {σ : Signature.{0}} {inputCount : ℕ}

/-- Add one gate. The result is the identifier of the output of the new gate.
If an argument is out of range, the builder does not add the gate and clears the flag `ok`. -/
def emit (op : σ.Op) (args : Fin (σ.Arity op) → WireId) : BuildM σ inputCount WireId :=
  fun s =>
    if h : ∀ i, (resolve inputCount s.size (args i)).isSome then
      (inputCount + s.size,
        ⟨s.size + 1,
          s.program.gate ⟨op, fun i => (resolve inputCount s.size (args i)).get (h i)⟩,
          s.ok, s.nextRand⟩)
    else
      (inputCount + s.size, ⟨s.size, s.program, false, s.nextRand⟩)

/-- Add one gate with a list of arguments.
If the length of the list is not the arity of `op`, the builder clears the flag `ok`. -/
def emitL (op : σ.Op) (args : List WireId) : BuildM σ inputCount WireId :=
  fun s =>
    if args.length = σ.Arity op then
      emit op (fun i => args.getD i.val 0) s
    else
      (inputCount + s.size, ⟨s.size, s.program, false, s.nextRand⟩)

/-- Return `base + nextRand` and advance the counter by one.
The caller must supply the base of the random inputs. -/
def freshRand (base : ℕ) : BuildM σ inputCount WireId :=
  fun s => (base + s.nextRand, { s with nextRand := s.nextRand + 1 })

/-- Return `count` consecutive identifiers starting at `base + nextRand` and advance the
counter by `count`. The caller must supply the base of the random inputs. -/
def freshRands (base count : ℕ) : BuildM σ inputCount (List WireId) :=
  fun s => ((List.range count).map (base + s.nextRand + ·), { s with nextRand := s.nextRand + count })

/-- Read element `i` of a list of wire identifiers.
If the list is too short, the builder clears the flag `ok`. -/
def getWire (xs : List WireId) (i : ℕ) : BuildM σ inputCount WireId :=
  fun s =>
    match xs[i]? with
    | some id => (id, s)
    | none => (0, { s with ok := false })

/-- Run a builder from the empty program. -/
def BuildM.run' {α : Type} (body : BuildM σ inputCount α) : α × BuildState σ inputCount :=
  body (BuildState.empty σ inputCount)

/-! ### Short names for the gates of the bases -/

namespace Word

variable {k : ℕ}

/-- Add a constant gate. -/
def const (c : BitVec k) : BuildM (wordSignature k) inputCount WireId := emitL (.const c) []

/-- Add a bitwise complement gate. -/
def not (a : WireId) : BuildM (wordSignature k) inputCount WireId := emitL .not [a]

/-- Add a negation gate. -/
def neg (a : WireId) : BuildM (wordSignature k) inputCount WireId := emitL .neg [a]

/-- Add a left shift gate. -/
def shl (a : WireId) (s : ℕ) : BuildM (wordSignature k) inputCount WireId := emitL (.shl s) [a]

/-- Add a right shift gate. -/
def shr (a : WireId) (s : ℕ) : BuildM (wordSignature k) inputCount WireId := emitL (.shr s) [a]

/-- Add an XOR gate. -/
def xor (a b : WireId) : BuildM (wordSignature k) inputCount WireId := emitL .xor [a, b]

/-- Add an AND gate. -/
def and (a b : WireId) : BuildM (wordSignature k) inputCount WireId := emitL .and [a, b]

/-- Add an OR gate. -/
def or (a b : WireId) : BuildM (wordSignature k) inputCount WireId := emitL .or [a, b]

/-- Add an addition gate. -/
def add (a b : WireId) : BuildM (wordSignature k) inputCount WireId := emitL .add [a, b]

/-- Add a subtraction gate. -/
def sub (a b : WireId) : BuildM (wordSignature k) inputCount WireId := emitL .sub [a, b]

/-- Add the two gates of Goubin's function `Ψ(a, b) = (a ⊕ b) - b`. -/
def psi (a b : WireId) : BuildM (wordSignature k) inputCount WireId := do
  let t ← xor a b
  sub t b

end Word

namespace Bit

/-- Add a constant gate. -/
def const (b : Bool) : BuildM boolSignature inputCount WireId := emitL (.const b) []

/-- Add a NOT gate. -/
def not (a : WireId) : BuildM boolSignature inputCount WireId := emitL .not [a]

/-- Add an XOR gate. -/
def xor (a b : WireId) : BuildM boolSignature inputCount WireId := emitL .xor [a, b]

/-- Add an AND gate. -/
def and (a b : WireId) : BuildM boolSignature inputCount WireId := emitL .and [a, b]

end Bit

/-! ### Statements about the builder -/

/-- `resolve` succeeds exactly for the identifiers below `inputCount + size`. -/
theorem resolve_isSome_iff (inputCount size : ℕ) (id : WireId) :
    (resolve inputCount size id).isSome ↔ id < inputCount + size := by
  unfold resolve
  by_cases hi : id < inputCount
  · simp [hi, Nat.lt_of_lt_of_le hi (Nat.le_add_right inputCount size)]
  · simp [hi, Nat.sub_lt_iff_lt_add (Nat.le_of_not_gt hi), Nat.add_comm size inputCount]

/-- `resolve` is the inverse of `Wire.toId`. -/
theorem resolve_toId {size : ℕ} (w : Wire inputCount size) :
    resolve inputCount size (Wire.toId w) = some w := by
  cases w with
  | input i => simp [Wire.toId, resolve, i.isLt]
  | gate j => simp [Wire.toId, resolve, j.isLt]

/-- `Wire.toId` is the inverse of `resolve`. -/
theorem toId_of_resolve {size : ℕ} {id : WireId} {w : Wire inputCount size}
    (h : resolve inputCount size id = some w) : Wire.toId w = id := by
  unfold resolve at h
  split at h <;> rename_i hi
  · cases h
    rfl
  · split at h
    · cases h
      exact Nat.add_sub_of_le (Nat.le_of_not_gt hi)
    · contradiction

/-- A well-formed gate increases the gate count by one and keeps the flag. -/
theorem emit_size_of_wellFormed (op : σ.Op) (args : Fin (σ.Arity op) → WireId)
    (s : BuildState σ inputCount) (h : ∀ i, args i < inputCount + s.size) :
    (emit op args s).2.size = s.size + 1 ∧ (emit op args s).2.ok = s.ok ∧
      (emit op args s).1 = inputCount + s.size := by
  have valid := fun i => (resolve_isSome_iff _ _ _).2 (h i)
  simp [emit, valid]

/-- The gate count does not decrease. -/
theorem emit_size_ge (op : σ.Op) (args : Fin (σ.Arity op) → WireId)
    (s : BuildState σ inputCount) : s.size ≤ (emit op args s).2.size := by
  unfold emit
  split <;> simp

/-- After a well-formed gate, the value of each old wire does not change. -/
theorem emit_trace_old {U : Type*} (I : Interpretation σ U) (op : σ.Op)
    (args : Fin (σ.Arity op) → WireId) (s : BuildState σ inputCount) (x : Fin inputCount → U)
    (id : WireId) (w : Wire inputCount s.size) (hw : resolve inputCount s.size id = some w) :
    ∃ w', resolve inputCount (emit op args s).2.size id = some w' ∧
      (emit op args s).2.program.trace I x w' = s.program.trace I x w := by
  unfold emit
  by_cases valid : ∀ i, (resolve inputCount s.size (args i)).isSome
  · rw [dite_eq_left valid]
    refine ⟨w.castSucc, ?_, Program.trace_gate_castSucc _ _ _ _ _⟩
    rw [← toId_of_resolve hw]
    have e : Wire.toId w = Wire.toId w.castSucc := by cases w <;> rfl
    rw [e]
    exact resolve_toId _
  · rw [dite_eq_right valid]
    exact ⟨w, hw, rfl⟩

/-- After a well-formed gate, the new wire has the value of the operation on its arguments. -/
theorem emit_trace_new {U : Type*} (I : Interpretation σ U) (op : σ.Op)
    (args : Fin (σ.Arity op) → WireId) (s : BuildState σ inputCount) (x : Fin inputCount → U)
    (wires : Fin (σ.Arity op) → Wire inputCount s.size)
    (h : ∀ i, resolve inputCount s.size (args i) = some (wires i)) :
    ∃ w', resolve inputCount (emit op args s).2.size (emit op args s).1 = some w' ∧
      (emit op args s).2.program.trace I x w' = I op (fun i => s.program.trace I x (wires i)) := by
  have valid : ∀ i, (resolve inputCount s.size (args i)).isSome := by
    intro i
    rw [h]
    rfl
  unfold emit
  rw [dite_eq_left valid]
  refine ⟨.gate (Fin.last s.size), resolve_toId (.gate (Fin.last s.size)), ?_⟩
  have e : (fun i => (resolve inputCount s.size (args i)).get (valid i)) = wires := by
    funext i
    simp [h]
  simp only [e, Program.trace, Wire.elim_gate, Program.eval_gate_last]
  rfl

end Masking
