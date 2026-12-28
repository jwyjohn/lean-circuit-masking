/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Foundations.Count
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image

/-!
# Gadgets

A gadget is the semantic model of a masked circuit.
A gadget has input sharings, random values, and wires.
Each wire has a value that is a function of the input shares and of the random values.
Output positions select wires and can repeat a wire. The model allows arbitrary wire
functions. It requires neither a program nor wires for all inputs and random values.

All security notions in this library are properties of a gadget.
A circuit gives a gadget (see `Masking.MaskedCircuit.toGadget`).
Sequential and parallel composition keep separate wire labels for the two components.
Their product tape models independent draws on nonempty finite spaces.

## Main definitions

* `Masking.Gadget ι κ nI nO V R W`: a gadget with input sharings indexed by `ι`
  (`nI` shares each), output sharings indexed by `κ` (`nO` shares each), values in `V`,
  randomness in `R`, and wires indexed by `W`.
* `Masking.Gadget.obs`: the values that an adversary sees on a set of probed wires.
* `Masking.Gadget.output`: the output shares.
* `Masking.Gadget.outWires`: the wires of a set of output shares.
* `Masking.Gadget.comp`: sequential composition.
* `Masking.Gadget.par`: parallel composition.
* `Masking.Gadget.mapInputs`: re-indexing of the inputs. This operation models fan-out.
* `Masking.Gadget.wiring`: the gadget that has only its input wires.
-/

@[expose] public section

namespace Masking

/-- A gadget. See the module documentation. -/
structure Gadget (ι κ : Type*) (nI nO : ℕ) (V R W : Type*) where
  /-- The value of a wire, as a function of the input shares and of the randomness. -/
  wire : W → (ι → Fin nI → V) → R → V
  /-- The wire that carries share `j` of output `k`. -/
  out : κ → Fin nO → W

namespace Gadget

variable {ι κ μ : Type*} {nI nO nM : ℕ} {V R W : Type*}

/-- The joint observation indexed by `P`, with the same tape for every wire.
Each probe reads one whole value in `V`, including all bits of a word. -/
def obs (G : Gadget ι κ nI nO V R W) (P : Finset W) (x : ι → Fin nI → V) (r : R) : P → V :=
  fun w => G.wire w.1 x r

/-- The output shares. -/
def output (G : Gadget ι κ nI nO V R W) (x : ι → Fin nI → V) (r : R) : κ → Fin nO → V :=
  fun k j => G.wire (G.out k j) x r

/-- The image of the requested output positions. Repeated wires occur only once. -/
def outWires [DecidableEq W] (G : Gadget ι κ nI nO V R W) (O : Finset (κ × Fin nO)) : Finset W :=
  O.image fun p => G.out p.1 p.2

/-- The wires of all output shares that have an index in `A`. -/
def outWiresAt [DecidableEq W] [Fintype κ] (G : Gadget ι κ nI nO V R W) (A : Finset (Fin nO)) :
    Finset W :=
  G.outWires (Finset.univ ×ˢ A)

/-- Sequential composition: the outputs of `G₁` are the inputs of `G₂`.
The two gadgets use independent randomness. -/
def comp {R₁ R₂ W₁ W₂ : Type*} (G₂ : Gadget κ μ nM nO V R₂ W₂) (G₁ : Gadget ι κ nI nM V R₁ W₁) :
    Gadget ι μ nI nO V (R₁ × R₂) (W₁ ⊕ W₂) where
  wire
    | .inl w, x, r => G₁.wire w x r.1
    | .inr w, x, r => G₂.wire w (G₁.output x r.1) r.2
  out k j := .inr (G₂.out k j)

/-- Parallel composition: two gadgets on disjoint inputs with independent randomness. -/
def par {ι₁ ι₂ κ₁ κ₂ R₁ R₂ W₁ W₂ : Type*} (G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁)
    (G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂) :
    Gadget (ι₁ ⊕ ι₂) (κ₁ ⊕ κ₂) nI nO V (R₁ × R₂) (W₁ ⊕ W₂) where
  wire
    | .inl w, x, r => G₁.wire w (fun i => x (.inl i)) r.1
    | .inr w, x, r => G₂.wire w (fun i => x (.inr i)) r.2
  out
    | .inl k, j => .inl (G₁.out k j)
    | .inr k, j => .inr (G₂.out k j)

/-- Re-index the inputs. If `f` is not injective, one sharing goes to two or more inputs.
This is fan-out. -/
def mapInputs {ι' : Type*} (G : Gadget ι κ nI nO V R W) (f : ι → ι') :
    Gadget ι' κ nI nO V R W where
  wire w x r := G.wire w (fun i => x (f i)) r
  out := G.out

/-- Select, repeat or reorder entire output sharings. All original wires remain observable. -/
def comapOutputs {κ' : Type*} (G : Gadget ι κ nI nO V R W) (f : κ' → κ) :
    Gadget ι κ' nI nO V R W where
  wire := G.wire
  out k j := G.out (f k) j

/-- The gadget that has only its input wires. Each output is an input. -/
def wiring (ι : Type*) (n : ℕ) (V : Type*) : Gadget ι ι n n V PUnit (ι × Fin n) where
  wire w x _ := x w.1 w.2
  out i j := (i, j)

/-! ### Basic statements -/

@[simp]
theorem obs_apply (G : Gadget ι κ nI nO V R W) (P : Finset W) (x : ι → Fin nI → V) (r : R)
    (w : P) : G.obs P x r w = G.wire w.1 x r := rfl

/-- The observation on a subset is a restriction of the observation on the larger set. -/
theorem obs_restrict₂ (G : Gadget ι κ nI nO V R W) {P Q : Finset W} (h : P ⊆ Q)
    (x : ι → Fin nI → V) (r : R) :
    Finset.restrict₂ (π := fun _ => V) h (G.obs Q x r) = G.obs P x r := rfl

@[simp]
theorem output_apply (G : Gadget ι κ nI nO V R W) (x : ι → Fin nI → V) (r : R) (k : κ)
    (j : Fin nO) : G.output x r k j = G.wire (G.out k j) x r := rfl

theorem outWires_mono [DecidableEq W] (G : Gadget ι κ nI nO V R W) {O O' : Finset (κ × Fin nO)}
    (h : O ⊆ O') : G.outWires O ⊆ G.outWires O' := by
  exact Finset.image_mono _ h

theorem card_outWires_le [DecidableEq W] (G : Gadget ι κ nI nO V R W)
    (O : Finset (κ × Fin nO)) : (G.outWires O).card ≤ O.card := by
  exact Finset.card_image_le

/-- The number of output wires at the indices in `A` is at most `|κ| * |A|`. -/
theorem card_outWiresAt_le [DecidableEq W] [Fintype κ] (G : Gadget ι κ nI nO V R W)
    (A : Finset (Fin nO)) : (G.outWiresAt A).card ≤ Fintype.card κ * A.card := by
  simpa [outWiresAt] using G.card_outWires_le (Finset.univ ×ˢ A)

/-- The outputs of a composition are the outputs of the second gadget on the outputs of the
first gadget. -/
theorem output_comp {R₁ R₂ W₁ W₂ : Type*} (G₂ : Gadget κ μ nM nO V R₂ W₂)
    (G₁ : Gadget ι κ nI nM V R₁ W₁) (x : ι → Fin nI → V) (r : R₁ × R₂) :
    (G₂.comp G₁).output x r = G₂.output (G₁.output x r.1) r.2 := rfl

@[simp]
theorem output_wiring (ι : Type*) (n : ℕ) (V : Type*) (x : ι → Fin n → V) (r : PUnit) :
    (wiring ι n V).output x r = x := rfl

theorem output_mapInputs {ι' : Type*} (G : Gadget ι κ nI nO V R W) (f : ι → ι')
    (x : ι' → Fin nI → V) (r : R) :
    (G.mapInputs f).output x r = G.output (fun i => x (f i)) r := rfl

end Gadget

end Masking
