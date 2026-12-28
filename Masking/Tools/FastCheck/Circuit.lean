/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Masked
public import Masking.Tools.FastCheck.Probing

/-!
# Circuit execution for the security checks

A row stores all circuit inputs and gate values for one assignment of the shares
and randomness. The constant wire `none` is part of the probe space.
-/

@[expose] public section

namespace Masking.FastCheck

open Cslib.Circuits

variable {σ : Signature.{0}} {ι κ : Type*} {V : Type} {n o q : ℕ}

/-- Index functions by the base `q` representation of their values. -/
def functionIndex {a : ℕ} (idx : ι ≃ Fin a) (e : V ≃ Fin q) :
    (ι → V) ≃ Fin (q ^ a) :=
  (idx.arrowCongr e).trans finFunctionFinEquiv

/-- Enumerate the constant wire and all input and gate wires. -/
def wires (u g : ℕ) : Samples (Option (Wire u g)) :=
  Samples.ofIndex ((Equiv.optionCongr ((Wire.equiv u g).trans finSumFinEquiv)).trans
    (finSuccEquiv _).symm)

/-- A completed circuit evaluation, stored independently of the choice of probes. -/
structure Row (V : Type) (u g : ℕ) where
  /-- Values of the input wires. -/
  inputs : Vector V u
  /-- Values of the gate wires. -/
  gates : Vector V g

variable [Inhabited V]

/-- Read one wire from a completed evaluation. -/
def Row.read {u g : ℕ} (row : Row V u g) : Option (Wire u g) → V
  | none => default
  | some (.input i) => row.inputs[i.val]
  | some (.gate j) => row.gates[j.val]

/-- Compute a single shared row with CSLib's forward evaluation. -/
def execute (c : MaskedCircuit σ ι κ n o) (I : Interpretation σ V)
    (x : ι → Fin n → V) (r : Fin c.randCount → V) :
    Row V c.inputCount c.size :=
  let inputs := Vector.ofFn (c.inputVec x r)
  let values := c.program.evalVector I (fun i => inputs[i.val])
  ⟨inputs, values⟩

/-- The cached values agree with the semantic gadget on every wire. -/
theorem execute_get (c : MaskedCircuit σ ι κ n o) (I : Interpretation σ V)
    (x : ι → Fin n → V) (r : Fin c.randCount → V)
    (w : Option (Wire c.inputCount c.size)) :
    (execute c I x r).read w = (c.toGadget I).wire w x r := by
  have h : (fun i : Fin c.inputCount => (Vector.ofFn (c.inputVec x r))[i.val]) =
      c.inputVec x r := by funext i; simp
  rcases w with _ | (_ | _)
  · rfl
  · exact congrFun h _
  · simp only [Row.read, execute, h]
    rfl

variable [Fintype ι] [DecidableEq ι] [FinEnum ι] [Fintype V] [DecidableEq V]

/-- Compute least simulation sets for a circuit by full enumeration of the rows. -/
def direct (c : MaskedCircuit σ ι κ n o) (I : Interpretation σ V) (e : V ≃ Fin q) :
    Support (c.toGadget I) :=
  prepare (c.toGadget I) FinEnum.equiv
    (functionIndex FinEnum.equiv (functionIndex (Equiv.refl _) e)) e
    (Samples.ofIndex (functionIndex (Equiv.refl _) e)) (wires _ _)
    (execute c I) Row.read (execute_get c I)

/-- Run the probing check for a circuit, its interpretation and its input encoding. -/
def checkProbing (c : MaskedCircuit σ ι κ n o) (I : Interpretation σ V)
    (e : V ≃ Fin q) (enc : Encoding n V) (t : ℕ) : Bool :=
  probing enc
    (Samples.ofIndex (functionIndex FinEnum.equiv (functionIndex (Equiv.refl _) e)))
    (functionIndex FinEnum.equiv e) e
    (Samples.ofIndex (functionIndex (Equiv.refl _) e)) (wires _ _)
    (execute c I) Row.read t

/-- Probing with shared circuit rows decides the gadget property. -/
theorem checkProbing_iff (c : MaskedCircuit σ ι κ n o) (I : Interpretation σ V)
    (e : V ≃ Fin q) (enc : Encoding n V) (t : ℕ) :
    checkProbing c I e enc t = true ↔ IsProbingSecure (c.toGadget I) enc t :=
  probing_iff (c.toGadget I) enc _ _ e _ _ _ Row.read (execute_get c I) t

end Masking.FastCheck
