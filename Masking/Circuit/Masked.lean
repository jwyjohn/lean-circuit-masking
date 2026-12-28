/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Builder
public import Masking.Security.Notions
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Group.Fin.Tuple

/-!
# Masked circuits

A masked circuit is a straight-line program together with a layout.
The layout tells which circuit inputs are shares, which circuit inputs are random values, and
which wires are output shares.

A probe of the gadget reads a program input, a gate output or the constant `none`.
This includes unused gates. The layout may repeat or omit sources. A complete layout
exposes every declared share and random value. The standard layout is complete.

## Main definitions

* `Masking.MaskedCircuit σ ι κ nI nO`: a masked circuit on the gate basis `σ`.
* `Masking.MaskedCircuit.toGadget`: the gadget of a masked circuit for an interpretation.
* `Masking.MaskedCircuit.build`: make a masked circuit with a `BuildM` program.
  The inputs use the standard layout.
* `Masking.MaskedCircuit.buildOk`: the final checks on the builder state and its outputs.
* `Masking.shareId`, `Masking.randId`: the wire identifiers of the standard layout.

## The standard layout

For `m` input sharings with `nI` shares each and for `randCount` random values:

* share `j` of input `i` has the identifier `nI * i + j`;
* random value `q` has the identifier `m * nI + q`.

## Implementation notes

The wire type of the gadget is `Option (Wire inputCount size)`.
The value `none` is a constant wire that has the value `default`.
An unresolved output selects this wire. Well-formedness excludes it as an output.
It remains available as a probe on every circuit.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- A masked circuit. See the module documentation. -/
structure MaskedCircuit (σ : Signature.{0}) (ι κ : Type*) (nI nO : ℕ) where
  /-- The number of circuit inputs. -/
  inputCount : ℕ
  /-- The number of declared random values, including unused ones. -/
  randCount : ℕ
  /-- The number of gates. -/
  size : ℕ
  /-- The straight-line program. -/
  program : Program σ inputCount size
  /-- The source of each circuit input: one share of one input sharing, or one random value. -/
  src : Fin inputCount → (ι × Fin nI) ⊕ Fin randCount
  /-- The wire that carries share `j` of output `k`. -/
  out : κ → Fin nO → Option (Wire inputCount size)

namespace MaskedCircuit

variable {σ : Signature.{0}} {ι κ : Type*} {nI nO : ℕ} {V : Type*}

/-- The values of the circuit inputs for the shares `x` and the random values `r`. -/
def inputVec (c : MaskedCircuit σ ι κ nI nO) (x : ι → Fin nI → V) (r : Fin c.randCount → V) :
    Fin c.inputCount → V :=
  fun a =>
    match c.src a with
    | .inl p => x p.1 p.2
    | .inr q => r q

/-- The value of a wire. -/
def wireValue [Inhabited V] (c : MaskedCircuit σ ι κ nI nO) (I : Interpretation σ V)
    (x : ι → Fin nI → V) (r : Fin c.randCount → V) : Option (Wire c.inputCount c.size) → V
  | none => default
  | some w => c.program.trace I (c.inputVec x r) w

/-- The gadget of a masked circuit. -/
def toGadget [Inhabited V] (c : MaskedCircuit σ ι κ nI nO) (I : Interpretation σ V) :
    Gadget ι κ nI nO V (Fin c.randCount → V) (Option (Wire c.inputCount c.size)) where
  wire w x r := c.wireValue I x r w
  out := c.out

/-- Each output position selects a program wire. Several positions can select the same wire. -/
def WellFormed (c : MaskedCircuit σ ι κ nI nO) : Prop :=
  ∀ k j, (c.out k j).isSome

/-- Each declared input share and random value has at least one program input.
This condition concerns `src`. It is independent of the output check in `WellFormed`. -/
def Complete (c : MaskedCircuit σ ι κ nI nO) : Prop :=
  Function.Surjective c.src

@[simp]
theorem toGadget_wire_none [Inhabited V] (c : MaskedCircuit σ ι κ nI nO) (I : Interpretation σ V)
    (x : ι → Fin nI → V) (r : Fin c.randCount → V) : (c.toGadget I).wire none x r = default :=
  rfl

@[simp]
theorem toGadget_wire_some [Inhabited V] (c : MaskedCircuit σ ι κ nI nO) (I : Interpretation σ V)
    (x : ι → Fin nI → V) (r : Fin c.randCount → V) (w : Wire c.inputCount c.size) :
    (c.toGadget I).wire (some w) x r = c.program.trace I (c.inputVec x r) w :=
  rfl

@[simp]
theorem toGadget_out [Inhabited V] (c : MaskedCircuit σ ι κ nI nO) (I : Interpretation σ V) :
    (c.toGadget I).out = c.out :=
  rfl

/-- A probe on a circuit input that is a share gives that share. -/
theorem toGadget_wire_input_share [Inhabited V] (c : MaskedCircuit σ ι κ nI nO)
    (I : Interpretation σ V) (x : ι → Fin nI → V) (r : Fin c.randCount → V)
    (a : Fin c.inputCount) (p : ι × Fin nI) (h : c.src a = .inl p) :
    (c.toGadget I).wire (some (.input a)) x r = x p.1 p.2 := by
  simp [inputVec, h]

/-- A probe on a circuit input that is a random value gives that random value. -/
theorem toGadget_wire_input_rand [Inhabited V] (c : MaskedCircuit σ ι κ nI nO)
    (I : Interpretation σ V) (x : ι → Fin nI → V) (r : Fin c.randCount → V)
    (a : Fin c.inputCount) (q : Fin c.randCount) (h : c.src a = .inr q) :
    (c.toGadget I).wire (some (.input a)) x r = r q := by
  simp [inputVec, h]

end MaskedCircuit

/-! ### The standard layout -/

/-- The identifier of share `j` of input `i` in the standard layout. -/
def shareId (nI i j : ℕ) : WireId := nI * i + j

/-- The identifier of random value `q` in the standard layout with `m` input sharings. -/
def randId (m nI q : ℕ) : WireId := m * nI + q

/-- The identifiers of all shares of input `i` in the standard layout. -/
def shareIds (nI i : ℕ) : List WireId := (List.range nI).map (shareId nI i)

/-- The source function of the standard layout. -/
def stdSrc (m nI randCount : ℕ) : Fin (m * nI + randCount) → (Fin m × Fin nI) ⊕ Fin randCount :=
  fun a => (finSumFinEquiv.symm a).map finProdFinEquiv.symm id

namespace MaskedCircuit

variable {σ : Signature.{0}}

/-- Make a masked circuit with a `BuildM` program.
The program gives the identifiers of the output shares: one list for each output sharing. -/
def build (m nI nO o randCount : ℕ)
    (body : BuildM σ (m * nI + randCount) (List (List WireId))) :
    MaskedCircuit σ (Fin m) (Fin o) nI nO :=
  let res := body.run'
  { inputCount := m * nI + randCount
    randCount := randCount
    size := res.2.size
    program := res.2.program
    src := stdSrc m nI randCount
    out := fun k j =>
      (res.1[k.val]?.bind (·[j.val]?)).bind (resolve (m * nI + randCount) res.2.size) }

/-- Check that `ok` is true, `nextRand` equals `randCount`, and the result has `o` output
lists of length `nO`. Each output identifier must resolve to a program wire.
This check does not determine which random inputs the program reads. -/
def buildOk (m nI nO o randCount : ℕ)
    (body : BuildM σ (m * nI + randCount) (List (List WireId))) : Bool :=
  let res := body.run'
  res.2.ok && res.2.nextRand == randCount && res.1.length == o &&
    res.1.all (fun l => l.length == nO &&
      l.all fun id => (resolve (m * nI + randCount) res.2.size id).isSome)

@[simp]
theorem build_inputCount (m nI nO o randCount : ℕ)
    (body : BuildM σ (m * nI + randCount) (List (List WireId))) :
    (build m nI nO o randCount body).inputCount = m * nI + randCount := rfl

@[simp]
theorem build_randCount (m nI nO o randCount : ℕ)
    (body : BuildM σ (m * nI + randCount) (List (List WireId))) :
    (build m nI nO o randCount body).randCount = randCount := rfl

/-- A program that passes the check gives a well-formed masked circuit. -/
theorem wellFormed_of_buildOk (m nI nO o randCount : ℕ)
    (body : BuildM σ (m * nI + randCount) (List (List WireId)))
    (h : buildOk m nI nO o randCount body = true) :
    (build m nI nO o randCount body).WellFormed := by
  simp only [buildOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  intro k j
  have hk : k.val < body.run'.1.length := h.1.2.symm ▸ k.isLt
  have hl := h.2 _ (List.getElem_mem hk)
  have hj : j.val < body.run'.1[k.val].length := hl.1.symm ▸ j.isLt
  simp only [build, List.getElem?_eq_getElem hk, Option.bind_some,
    List.getElem?_eq_getElem hj]
  exact hl.2 _ (List.getElem_mem hj)

/-- The standard layout has each share and each random value. -/
theorem complete_build (m nI nO o randCount : ℕ)
    (body : BuildM σ (m * nI + randCount) (List (List WireId))) :
    (build m nI nO o randCount body).Complete := by
  intro y
  cases y with
  | inl p =>
    refine ⟨finSumFinEquiv (.inl (finProdFinEquiv p)), ?_⟩
    simp [build, stdSrc]
  | inr q =>
    refine ⟨finSumFinEquiv (.inr q), ?_⟩
    simp [build, stdSrc]
    rfl

end MaskedCircuit

/-- In the standard layout, the circuit input `shareId nI i j` is share `j` of input `i`. -/
theorem stdSrc_shareId (m nI randCount : ℕ) (i : Fin m) (j : Fin nI)
    (h : shareId nI i j < m * nI + randCount) :
    stdSrc m nI randCount ⟨shareId nI i j, h⟩ = .inl (i, j) := by
  have e : (⟨shareId nI i j, h⟩ : Fin (m * nI + randCount)) =
      Fin.castAdd randCount (finProdFinEquiv (i, j)) := by
    apply Fin.ext
    exact Nat.add_comm _ _
  simp [e, stdSrc]

/-- In the standard layout, the circuit input `randId m nI q` is random value `q`. -/
theorem stdSrc_randId (m nI randCount : ℕ) (q : Fin randCount)
    (h : randId m nI q < m * nI + randCount) :
    stdSrc m nI randCount ⟨randId m nI q, h⟩ = .inr q := by
  change stdSrc m nI randCount (Fin.natAdd (m * nI) q) = _
  simp [stdSrc]

end Masking
