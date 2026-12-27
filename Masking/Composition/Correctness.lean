/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Composition.Network
public import Masking.Security.Notions

/-!
# Functional correctness of a network

If each cell of a network computes a function on the secrets, then the network computes the
composition of these functions. The theorem has no condition on the graph.

Each sharing of the network can have its own encoding. All encodings have the same value type and
the same number of shares.

## Main definitions

* `Masking.ImplementsWith`: functional correctness with an encoding for each input sharing and for
  each output sharing. With equal encodings it is `Masking.Implements`
  (`Masking.implementsWith_const`).
* `Masking.Network.Functions`: one function for each cell of a network.
* `Masking.Network.eval`: the composition of these functions along the graph.
* `Masking.Network.CellsImplement`: each cell computes its function.
* `Masking.Cell.KeepsSecret`: the decoding law of a refresh that is functional.

## Main statements

* `Masking.Network.implementsWith`: correct cells give a correct network.
* `Masking.Network.implements`, `Masking.Network.implements_select`: the same statement with one
  encoding for all sharings.

## Implementation notes

The security notion `Masking.Cell.IsRefresh` has no decoding law. A cell with this property can
compute an arbitrary function. Correctness needs the law `Masking.Cell.KeepsSecret` in addition.
-/

@[expose] public section

namespace Masking

/-! ### Correctness with an encoding for each sharing -/

/-- Functional correctness with an encoding for each input sharing and for each output sharing:
the gadget computes `f` on the secrets. -/
def ImplementsWith {ι κ V R W : Type*} {nI nO : ℕ} (G : Gadget ι κ nI nO V R W)
    (encIn : ι → Encoding nI V) (encOut : κ → Encoding nO V) (f : (ι → V) → κ → V) : Prop :=
  ∀ x r k, (encOut k).decode (G.output x r k) = f (fun i => (encIn i).decode (x i)) k

/-- With one encoding for all inputs and one encoding for all outputs, `ImplementsWith` is
`Implements`. -/
theorem implementsWith_const {ι κ V R W : Type*} {nI nO : ℕ} {G : Gadget ι κ nI nO V R W}
    {encIn : Encoding nI V} {encOut : Encoding nO V} {f : (ι → V) → κ → V} :
    ImplementsWith G (fun _ => encIn) (fun _ => encOut) f ↔ Implements G encIn encOut f :=
  Iff.rfl

variable {V : Type} {n : ℕ} {ι κ μ : Type}

/-- The decoding law of a functional refresh: each output sharing has the secret of the input
sharing. The law is for cells with one input. -/
def Cell.KeepsSecret (C : Cell V n) (enc : Encoding n V) : Prop :=
  ∀ x r a b, enc.decode (C.gadget.output x r b) = enc.decode (x a)

/-- A functional refresh computes the identity: each output has the secret of the input `a`. -/
theorem Cell.KeepsSecret.implements {C : Cell V n} {enc : Encoding n V} (h : C.KeepsSecret enc)
    (a : C.In) : Implements C.gadget enc enc fun s _ => s a :=
  fun x r b => h x r a b

namespace Network

/-! ### The function of a network -/

/-- One function on the secrets for each cell of a network. -/
def Functions : {κ : Type} → Network V n ι κ → Type
  | _, .nil => Unit
  | _, .snoc N C _ => N.Functions × ((C.In → V) → C.Out → V)

/-- The composition of the functions of the cells along the graph. The result has a value for each
sharing of the network. The value of a network input is the secret of this input. -/
def eval : {κ : Type} → (N : Network V n ι κ) → N.Functions → (ι → V) → κ → V
  | _, .nil, _ => fun s => s
  | _, .snoc N _ f, φ => fun s => Sum.elim (N.eval φ.1 s) (φ.2 fun a => N.eval φ.1 s (f a))

/-- Each cell computes its function. The encoding of a sharing is the same at its producer and at
each of its uses. -/
def CellsImplement : {κ : Type} → (N : Network V n ι κ) → (κ → Encoding n V) → N.Functions → Prop
  | _, .nil, _, _ => True
  | _, .snoc N C f, enc, φ => N.CellsImplement (fun k => enc (.inl k)) φ.1 ∧
      ImplementsWith C.gadget (fun a => enc (.inl (f a))) (fun b => enc (.inr b)) φ.2

/-- **Correctness of a network.** If each cell computes its function, the network computes the
composition of the functions. Each sharing `k` has its own encoding `enc k`. -/
theorem implementsWith (N : Network V n ι κ) (enc : κ → Encoding n V) (φ : N.Functions)
    (h : N.CellsImplement enc φ) :
    ImplementsWith N.toGadget (fun i => enc (N.input i)) enc (N.eval φ) := by
  revert enc φ
  induction N with
  | nil => exact fun _ _ _ _ _ _ => rfl
  | snoc N C f ih =>
    rintro enc φ ⟨hN, hC⟩ x r (k | b)
    · exact ih _ _ hN x r.1 k
    · exact (hC _ r.2 b).trans
        (congrArg (fun s => φ.2 s b) (funext fun a => ih _ _ hN x r.1 (f a)))

/-- Correctness of a network with the output sharings `g`. -/
theorem implementsWith_select (N : Network V n ι κ) (enc : κ → Encoding n V) (φ : N.Functions)
    (h : N.CellsImplement enc φ) (g : μ → κ) :
    ImplementsWith (N.select g) (fun i => enc (N.input i)) (fun m => enc (g m))
      fun s m => N.eval φ s (g m) :=
  fun x r m => N.implementsWith enc φ h x r (g m)

/-- Correctness of a network with one encoding for all sharings. -/
theorem implements (N : Network V n ι κ) (enc : Encoding n V) (φ : N.Functions)
    (h : N.CellsImplement (fun _ => enc) φ) : Implements N.toGadget enc enc (N.eval φ) :=
  N.implementsWith _ φ h

/-- Correctness of a network with one encoding for all sharings and with the output sharings
`g`. -/
theorem implements_select (N : Network V n ι κ) (enc : Encoding n V) (φ : N.Functions)
    (h : N.CellsImplement (fun _ => enc) φ) (g : μ → κ) :
    Implements (N.select g) enc enc fun s m => N.eval φ s (g m) :=
  N.implementsWith_select _ φ h g

end Network

end Masking
