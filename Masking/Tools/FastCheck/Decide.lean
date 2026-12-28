/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Tools.FastCheck.Bitwise

/-!
# Fast decisions for the four security notions

The inferred `FastCheck.Model` supplies the interpretation. The input and output
index types can live in independent universes. The value type lives in `Type 0`.
Probing security also takes the input encoding. Each check has an equivalence
with the corresponding gadget property for any layout of the circuit.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

universe u v

/-- An interpretation, an index for each value and a verified simulation check. -/
class FastCheck.Model (σ : Signature.{0}) (V : outParam Type)
    [Inhabited V] [Fintype V] [DecidableEq V] where
  /-- The meaning of each gate. -/
  interp : Interpretation σ V
  /-- The number of possible values. -/
  radix : ℕ
  /-- The digit for each value. -/
  digit : V ≃ Fin radix
  /-- Compute the least simulation sets for this interpretation. -/
  compile : ∀ {ι : Type u} {κ : Type v} {n o : ℕ} [Fintype ι] [DecidableEq ι] [FinEnum ι]
    (c : MaskedCircuit σ ι κ n o), FastCheck.Support (c.toGadget interp)

namespace FastCheck

/-- The word model includes the verified reduction for bitwise programs. -/
instance wordModel (k : ℕ) : Model.{u, v} (wordSignature k) (BitVec k) where
  interp := wordInterp k
  radix := 2 ^ k
  digit := BitVec.equivFin.toEquiv
  compile := wordSupport

/-- The Boolean model uses the two Boolean values as digits. -/
instance boolModel : Model.{u, v} boolSignature Bool where
  interp := boolInterp
  radix := 2
  digit := finTwoEquiv.symm
  compile c := direct c boolInterp finTwoEquiv.symm

end FastCheck

variable {σ : Signature.{0}} {ι : Type u} {κ : Type v} {V : Type} {n o : ℕ}
variable [Fintype ι] [DecidableEq ι] [FinEnum ι]
variable [Inhabited V] [Fintype V] [DecidableEq V] [model : FastCheck.Model.{u, v} σ V]

/-- Check order `t` probing security for the specified input encoding. -/
def fastIsProbingSecure (c : MaskedCircuit σ ι κ n o) (enc : Encoding n V) (t : ℕ) : Bool :=
  FastCheck.checkProbing c model.interp model.digit enc t

/-- The probing check is equivalent to the definition on the semantic gadget. -/
theorem fastIsProbingSecure_iff (c : MaskedCircuit σ ι κ n o) (enc : Encoding n V) (t : ℕ) :
    fastIsProbingSecure c enc t = true ↔ IsProbingSecure (c.toGadget model.interp) enc t :=
  FastCheck.checkProbing_iff c model.interp model.digit enc t

/-- Check order `t` non-interference. -/
def fastIsNI (c : MaskedCircuit σ ι κ n o) (t : ℕ) : Bool :=
  (model.compile c).ni t

/-- The NI check is equivalent to the definition on the semantic gadget. -/
theorem fastIsNI_iff (c : MaskedCircuit σ ι κ n o) (t : ℕ) :
    fastIsNI c t = true ↔ IsNI (c.toGadget model.interp) t :=
  (model.compile c).ni_iff t

variable [Fintype κ]

/-- Check order `t` strong non-interference. -/
def fastIsSNI (c : MaskedCircuit σ ι κ n o) (t : ℕ) : Bool :=
  (model.compile c).sni t

/-- The SNI check is equivalent to the definition on the semantic gadget. -/
theorem fastIsSNI_iff (c : MaskedCircuit σ ι κ n o) (t : ℕ) :
    fastIsSNI c t = true ↔ IsSNI (c.toGadget model.interp) t :=
  (model.compile c).sni_iff t

/-- Check order `t` probe-isolating non-interference. -/
def fastIsPINI (c : MaskedCircuit σ ι κ n n) (t : ℕ) : Bool :=
  (model.compile c).pini t

/-- The PINI check is equivalent to the definition on the semantic gadget. -/
theorem fastIsPINI_iff (c : MaskedCircuit σ ι κ n n) (t : ℕ) :
    fastIsPINI c t = true ↔ IsPINI (c.toGadget model.interp) t :=
  (model.compile c).pini_iff t

end Masking
