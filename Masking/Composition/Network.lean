/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Composition

/-!
# Networks of gadgets

A network is a finite sequence of gadget instances in a topological order.
Each input sharing of an instance is a sharing of the network inputs or an output sharing of an
earlier instance. One sharing can go to any number of inputs (fan-out).

The type follows the gadget composition of Cassiers and Standaert (Definition 1): a directed
acyclic graph of gadgets that all have the same number of shares. The list of the instances in the
sequence is a topological order of the graph. No Lean theorem connects the type with a separate
type of graphs.

## Main definitions

* `Masking.Cell V n`: one gadget instance with `n` shares and values in `V`. The type contains
  the index types of the gadget.
* `Masking.Network V n ι κ`: a network. The network inputs are the sharings with an index in `ι`.
  The type `κ` is the index type of all sharings of the network: the network inputs and the
  outputs of all cells.
* `Masking.Network.toGadget`: the gadget of a network. The wires are the shares of the network
  inputs and the wires of all cells. The randomness is the product of the randomness of all
  cells. Each sharing of the network is an output.
* `Masking.Network.select`: the gadget of a network with a selection of the output sharings.
* `Masking.Network.cells`: the list of the cells.
* `Masking.Network.producer`: the cell that has a given sharing as an output.
* `Masking.Network.Edge`, `Masking.Network.source`, `Masking.Network.target`: the connections of
  the network. An edge is one input of one cell.

## Implementation notes

The operation `Masking.Gadget.append` adds one gadget to a gadget and keeps all output sharings.
Its wires are the wires of `Masking.Gadget.comp` after `Masking.Gadget.mapInputs`
(see `Masking.Gadget.append_comapOutputs_inr`).

The type of the randomness of a cell must be finite. It can be empty. If it is empty for one cell,
it is empty for the network. Then all counts are zero, and each security notion and each
correctness statement holds for an empty reason. Thus the reading as probabilities needs a sample
space that is not empty. `Masking.Network.nonempty_rand` gives this property of a network from the
same property of each cell. Each cell from a masked circuit has the property if the value type is
not empty.

## References

* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets With Probe
  Isolating Non-Interference*, IEEE TIFS 2020.
-/

@[expose] public section

namespace Masking

/-! ### Append one gadget -/

namespace Gadget

variable {ι κ α β : Type*} {nI n : ℕ} {V R₁ R₂ W₁ W₂ : Type*}

/-- Append the gadget `G₂` to the gadget `G₁`. Input `a` of `G₂` is output `f a` of `G₁`.
The outputs are the outputs of `G₁` and the outputs of `G₂`. -/
def append (G₁ : Gadget ι κ nI n V R₁ W₁) (G₂ : Gadget α β n n V R₂ W₂) (f : α → κ) :
    Gadget ι (κ ⊕ β) nI n V (R₁ × R₂) (W₁ ⊕ W₂) where
  wire := ((G₂.mapInputs f).comp G₁).wire
  out
    | .inl k, j => .inl (G₁.out k j)
    | .inr b, j => .inr (G₂.out b j)

/-- The new outputs of `append` are the outputs of a sequential composition with fan-out. -/
theorem append_comapOutputs_inr (G₁ : Gadget ι κ nI n V R₁ W₁) (G₂ : Gadget α β n n V R₂ W₂)
    (f : α → κ) : (G₁.append G₂ f).comapOutputs Sum.inr = (G₂.mapInputs f).comp G₁ := rfl

/-- The old outputs do not change. -/
@[simp]
theorem output_append_inl (G₁ : Gadget ι κ nI n V R₁ W₁) (G₂ : Gadget α β n n V R₂ W₂)
    (f : α → κ) (x : ι → Fin nI → V) (r : R₁ × R₂) (k : κ) :
    (G₁.append G₂ f).output x r (.inl k) = G₁.output x r.1 k := rfl

/-- The new outputs are the outputs of `G₂` on the selected outputs of `G₁`. -/
@[simp]
theorem output_append_inr (G₁ : Gadget ι κ nI n V R₁ W₁) (G₂ : Gadget α β n n V R₂ W₂)
    (f : α → κ) (x : ι → Fin nI → V) (r : R₁ × R₂) (b : β) :
    (G₁.append G₂ f).output x r (.inr b) =
      G₂.output (fun a => G₁.output x r.1 (f a)) r.2 b := rfl

/-- The wire of an output share in `O` is in `outWires O`. -/
theorem out_mem_outWires [DecidableEq W₁] (G : Gadget ι κ nI n V R₁ W₁)
    {O : Finset (κ × Fin n)} {k : κ} {j : Fin n} (h : (k, j) ∈ O) : G.out k j ∈ G.outWires O :=
  Finset.mem_image.mpr ⟨(k, j), h, rfl⟩

end Gadget

/-- The simulation step for `Masking.Gadget.append`.
The set `P` contains the probed wires and the set `O` contains the observed output shares.
The simulation of `G₂` needs the shares in `U`. The set `T` contains these shares and the
observed output shares of `G₁`. If `G₁` is simulatable with the output shares in `T`, then the
composition is simulatable from the same input shares. -/
theorem Simulatable.append {ι κ α β : Type*} {nI n : ℕ} {V R₁ R₂ W₁ W₂ : Type*}
    [Fintype R₁] [Fintype R₂] [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
    {G₁ : Gadget ι κ nI n V R₁ W₁} {G₂ : Gadget α β n n V R₂ W₂} {f : α → κ}
    {P : Finset (W₁ ⊕ W₂)} {O : Finset ((κ ⊕ β) × Fin n)} {O₂ : Finset (β × Fin n)}
    {T : Finset (κ × Fin n)} {U : α → Finset (Fin n)} {S : ι → Finset (Fin nI)}
    (h₁ : Simulatable (G₁.obs (P.toLeft ∪ G₁.outWires T)) S)
    (h₂ : Simulatable (G₂.obs (P.toRight ∪ G₂.outWires O₂)) U)
    (hO₂ : ∀ b j, (Sum.inr b, j) ∈ O → (b, j) ∈ O₂)
    (hO : ∀ k j, (Sum.inl k, j) ∈ O → (k, j) ∈ T)
    (hU : ∀ a, ∀ j ∈ U a, (f a, j) ∈ T) :
    Simulatable ((G₁.append G₂ f).obs (P ∪ (G₁.append G₂ f).outWires O)) S := by
  classical
  have h₂' : Simulatable ((G₂.mapInputs f).obs (P.toRight ∪ G₂.outWires O₂))
      (fun k => Finset.univ.filter fun j => (k, j) ∈ T) := by
    intro x x' hx
    exact h₂ _ _ fun a j hj => hx (f a) j (by simpa using hU a j hj)
  refine h₁.comp_obs h₂' ?_ Finset.subset_union_left Finset.subset_union_left ?_
  · intro k j hj
    exact Finset.mem_union_right _ (G₁.out_mem_outWires (by simpa using hj))
  · intro w hw
    obtain ⟨⟨k | b, j⟩, hj, rfl⟩ := Finset.mem_image.mp hw
    · exact Finset.inl_mem_disjSum.mpr
        (Finset.mem_union_right _ (G₁.out_mem_outWires (hO k j hj)))
    · exact Finset.inr_mem_disjSum.mpr
        (Finset.mem_union_right _ (G₂.out_mem_outWires (hO₂ b j hj)))

/-! ### Cells -/

/-- A gadget instance with `n` shares and values in `V`, together with its index types. -/
structure Cell (V : Type) (n : ℕ) where
  /-- The index type of the input sharings. -/
  In : Type
  /-- The index type of the output sharings. -/
  Out : Type
  /-- The type of the randomness. -/
  Rand : Type
  /-- The index type of the wires. -/
  Wire : Type
  [fintypeIn : Fintype In]
  [fintypeOut : Fintype Out]
  [fintypeRand : Fintype Rand]
  [fintypeWire : Fintype Wire]
  [decidableEqIn : DecidableEq In]
  [decidableEqOut : DecidableEq Out]
  [decidableEqWire : DecidableEq Wire]
  /-- The gadget. -/
  gadget : Gadget In Out n n V Rand Wire

namespace Cell

attribute [instance] fintypeIn fintypeOut fintypeRand fintypeWire
attribute [instance] decidableEqIn decidableEqOut decidableEqWire

variable {V : Type} {n : ℕ} [DecidableEq V]

/-- The gadget of the cell is `t`-non-interfering. -/
def IsNI (C : Cell V n) (t : ℕ) : Prop := Masking.IsNI C.gadget t

/-- The gadget of the cell is `t`-strongly non-interfering. -/
def IsSNI (C : Cell V n) (t : ℕ) : Prop := Masking.IsSNI C.gadget t

/-- The gadget of the cell is `t`-probe-isolating non-interfering. -/
def IsPINI (C : Cell V n) (t : ℕ) : Prop := Masking.IsPINI C.gadget t

/-- The cell is usable as a `t`-SNI refresh: it is `t`-SNI and it has at most one input sharing.
The composition theorems do not use that a refresh keeps the secret. Thus the definition does
not ask for it. -/
def IsRefresh (C : Cell V n) (t : ℕ) : Prop := Subsingleton C.In ∧ C.IsSNI t

theorem IsSNI.isNI {C : Cell V n} {t : ℕ} (h : C.IsSNI t) : C.IsNI t := Masking.IsSNI.isNI h

instance IsNI.decidable [Fintype V] (C : Cell V n) (t : ℕ) : Decidable (C.IsNI t) :=
  inferInstanceAs (Decidable (Masking.IsNI C.gadget t))

instance IsSNI.decidable [Fintype V] (C : Cell V n) (t : ℕ) : Decidable (C.IsSNI t) :=
  inferInstanceAs (Decidable (Masking.IsSNI C.gadget t))

instance IsPINI.decidable [Fintype V] (C : Cell V n) (t : ℕ) : Decidable (C.IsPINI t) :=
  inferInstanceAs (Decidable (Masking.IsPINI C.gadget t))

instance IsRefresh.decidable [Fintype V] (C : Cell V n) (t : ℕ) : Decidable (C.IsRefresh t) :=
  decidable_of_iff ((∀ a b : C.In, a = b) ∧ C.IsSNI t)
    (and_congr_left fun _ => (subsingleton_iff (α := C.In)).symm)

end Cell

/-! ### Networks -/

/-- A network of gadgets with the network inputs `ι`. The type `κ` is the index type of all
sharings of the network. See the module documentation. -/
inductive Network (V : Type) (n : ℕ) (ι : Type) : Type → Type 1
  /-- The network without cells. Its sharings are the network inputs. -/
  | nil : Network V n ι ι
  /-- Append the cell `C` to the network `N`. Input `a` of `C` is the sharing `f a` of `N`. -/
  | snoc {κ : Type} (N : Network V n ι κ) (C : Cell V n) (f : C.In → κ) :
      Network V n ι (κ ⊕ C.Out)

namespace Network

variable {V : Type} {n : ℕ} {ι κ μ : Type}

/-- The type of the randomness of a network: the product for all cells. -/
def Rand : {κ : Type} → Network V n ι κ → Type
  | _, .nil => PUnit
  | _, .snoc N C _ => N.Rand × C.Rand

/-- The index type of the wires of a network: the shares of the network inputs and the wires of
all cells. -/
def Wire : {κ : Type} → Network V n ι κ → Type
  | _, .nil => ι × Fin n
  | _, .snoc N C _ => N.Wire ⊕ C.Wire

/-- The randomness of a network is finite. -/
instance fintypeRand : {κ : Type} → (N : Network V n ι κ) → Fintype N.Rand
  | _, .nil => inferInstanceAs (Fintype PUnit)
  | _, .snoc N C _ =>
    have := N.fintypeRand
    inferInstanceAs (Fintype (N.Rand × C.Rand))

/-- The wires of a network have decidable equality. -/
instance decidableEqWire [DecidableEq ι] :
    {κ : Type} → (N : Network V n ι κ) → DecidableEq N.Wire
  | _, .nil => inferInstanceAs (DecidableEq (ι × Fin n))
  | _, .snoc N C _ =>
    have := N.decidableEqWire
    inferInstanceAs (DecidableEq (N.Wire ⊕ C.Wire))

/-- The number of wires of a network is finite. -/
instance fintypeWire [Fintype ι] : {κ : Type} → (N : Network V n ι κ) → Fintype N.Wire
  | _, .nil => inferInstanceAs (Fintype (ι × Fin n))
  | _, .snoc N C _ =>
    have := N.fintypeWire
    inferInstanceAs (Fintype (N.Wire ⊕ C.Wire))

/-- The gadget of a network. Each sharing of the network is an output. -/
def toGadget : {κ : Type} → (N : Network V n ι κ) → Gadget ι κ n n V N.Rand N.Wire
  | _, .nil => Gadget.wiring ι n V
  | _, .snoc N C f => N.toGadget.append C.gadget f

/-- The gadget of a network with the output sharings `g`. -/
def select (N : Network V n ι κ) (g : μ → κ) : Gadget ι μ n n V N.Rand N.Wire :=
  N.toGadget.comapOutputs g

/-- The cells of a network in the topological order. -/
def cells : {κ : Type} → Network V n ι κ → List (Cell V n)
  | _, .nil => []
  | _, .snoc N C _ => N.cells ++ [C]

/-- The cell that has the sharing as an output. The value is `none` for a network input. -/
def producer : {κ : Type} → Network V n ι κ → κ → Option (Cell V n)
  | _, .nil => fun _ => none
  | _, .snoc N C _ => Sum.elim N.producer fun _ => some C

/-! ### The edges of a network -/

/-- The edges of a network. An edge is one input of one cell. -/
def Edge : {κ : Type} → Network V n ι κ → Type
  | _, .nil => Empty
  | _, .snoc N C _ => N.Edge ⊕ C.In

/-- The sharing at the start of an edge. -/
def source : {κ : Type} → (N : Network V n ι κ) → N.Edge → κ
  | _, .nil => Empty.elim
  | _, .snoc N _ f => Sum.elim (fun e => .inl (N.source e)) fun a => .inl (f a)

/-- The cell at the end of an edge. -/
def target : {κ : Type} → (N : Network V n ι κ) → N.Edge → Cell V n
  | _, .nil => Empty.elim
  | _, .snoc N C _ => Sum.elim N.target fun _ => C

/-- The number of edges of a network is finite. -/
instance fintypeEdge : {κ : Type} → (N : Network V n ι κ) → Fintype N.Edge
  | _, .nil => inferInstanceAs (Fintype Empty)
  | _, .snoc N C _ =>
    have := N.fintypeEdge
    inferInstanceAs (Fintype (N.Edge ⊕ C.In))

/-- The edges of a network have decidable equality. -/
instance decidableEqEdge : {κ : Type} → (N : Network V n ι κ) → DecidableEq N.Edge
  | _, .nil => inferInstanceAs (DecidableEq Empty)
  | _, .snoc N C _ =>
    have := N.decidableEqEdge
    inferInstanceAs (DecidableEq (N.Edge ⊕ C.In))

/-! ### Basic statements -/

@[simp]
theorem cells_nil : (nil : Network V n ι ι).cells = [] := rfl

@[simp]
theorem cells_snoc (N : Network V n ι κ) (C : Cell V n) (f : C.In → κ) :
    (N.snoc C f).cells = N.cells ++ [C] := rfl

/-- A property holds for all cells of `N.snoc C f` if it holds for all cells of `N` and for
`C`. -/
theorem forall_cells_snoc {p : Cell V n → Prop} {N : Network V n ι κ} {C : Cell V n}
    {f : C.In → κ} : (∀ D ∈ (N.snoc C f).cells, p D) ↔ (∀ D ∈ N.cells, p D) ∧ p C := by
  simp [or_imp, forall_and]

/-- If the sample space of each cell is not empty, the sample space of the network is not empty.
Then the counts of the library have their usual reading as probabilities. -/
theorem nonempty_rand (N : Network V n ι κ) (h : ∀ C ∈ N.cells, Nonempty C.Rand) :
    Nonempty N.Rand := by
  induction N with
  | nil => exact ⟨PUnit.unit⟩
  | snoc N C f ih =>
    obtain ⟨hN, ⟨q⟩⟩ := (forall_cells_snoc (p := fun D => Nonempty D.Rand)).mp h
    obtain ⟨r⟩ := ih hN
    exact ⟨(r, q)⟩

/-- The network inputs are sharings of the network. -/
def input : {κ : Type} → Network V n ι κ → ι → κ
  | _, .nil => id
  | _, .snoc N _ _ => fun i => .inl (N.input i)

/-- The gadget gives the network inputs without a change. -/
@[simp]
theorem output_input (N : Network V n ι κ) (x : ι → Fin n → V) (r : N.Rand) (i : ι) :
    N.toGadget.output x r (N.input i) = x i := by
  induction N with
  | nil => rfl
  | snoc N C f ih => exact ih r.1

/-- The outputs of an old cell do not change when the network gets a new cell. -/
theorem output_snoc_inl (N : Network V n ι κ) (C : Cell V n) (f : C.In → κ) (x : ι → Fin n → V)
    (r : (N.snoc C f).Rand) (k : κ) :
    (N.snoc C f).toGadget.output x r (.inl k) = N.toGadget.output x r.1 k := rfl

/-- The outputs of the last cell are the outputs of its gadget on the selected sharings. -/
theorem output_snoc_inr (N : Network V n ι κ) (C : Cell V n) (f : C.In → κ) (x : ι → Fin n → V)
    (r : (N.snoc C f).Rand) (b : C.Out) :
    (N.snoc C f).toGadget.output x r (.inr b) =
      C.gadget.output (fun a => N.toGadget.output x r.1 (f a)) r.2 b := rfl

end Network

end Masking
