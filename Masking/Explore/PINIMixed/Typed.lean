/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Composition.PINI
public import Masking.Composition.Correctness
public import Masking.Composition.CircuitCell
public import Masking.Security.Relations

/-!
# Typed networks for mixed Boolean and arithmetic masking

A network of the library (`Masking.Network`) has one share count and one value type. A circuit
that mixes Boolean masking and arithmetic masking has two encodings of the same words. This file
adds a typing: each sharing of a network has a domain, `Dom.bool` or `Dom.arith`.

## Main definitions

* `Masking.PINIMixed.Dom`: the two domains. `Dom.enc` gives the encoding of a domain.
* `Masking.PINIMixed.IsProbingSecureWith`: probing security with an encoding for each input.
* `Masking.PINIMixed.MCell`: a cell with a domain for each input and each output, a function on
  the secrets, and a declared cost.
* `Masking.PINIMixed.MNet`: a network of typed cells. `MNet.toNetwork` gives the network of the
  library. `MNet.dom` gives the domain of each sharing. `MNet.WellTyped` says that each cell input
  reads a sharing of the correct domain. `MNet.eval` is the composed function.

## Main statements

* `Masking.PINIMixed.MNet.isPINI`: a network of `t`-PINI cells is `t`-PINI. The typing is not
  necessary for this statement.
* `Masking.PINIMixed.MNet.implementsWith`: a well-typed network of correct cells computes
  `MNet.eval`. Each sharing decodes with the encoding of its domain.
* `Masking.PINIMixed.MNet.isProbingSecureWith`: a network of `n`-PINI cells with `n + 1` shares
  is `n`-probing secure, for each assignment of domains to the network inputs.
* `Masking.PINIMixed.MNet.card_rand`: if each cell satisfies `RandOk`, the random space has
  `(2 ^ k) ^ N.rands` elements.
-/

@[expose] public section

namespace Masking

namespace PINIMixed

/-! ### Probing security with an encoding for each input -/

section Probing

variable {ι κ : Type*} {nI nO : ℕ} {V R W : Type*} [Fintype R] [DecidableEq V] [DecidableEq W]

/-- Probing security with an encoding for each input sharing. For one encoding it is
`Masking.IsProbingSecure` (`isProbingSecureWith_const`). -/
def IsProbingSecureWith [Fintype ι] [DecidableEq ι] [Fintype V] (G : Gadget ι κ nI nO V R W)
    (enc : ι → Encoding nI V) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t → ∀ s s' : ι → V,
    SameDist
      (fun p : ((i : ι) → (enc i).Sharing (s i)) × R => G.obs P (fun i => (p.1 i).1) p.2)
      (fun p : ((i : ι) → (enc i).Sharing (s' i)) × R => G.obs P (fun i => (p.1 i).1) p.2)

instance IsProbingSecureWith.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (G : Gadget ι κ nI nO V R W) (enc : ι → Encoding nI V) (t : ℕ) :
    Decidable (IsProbingSecureWith G enc t) := by
  unfold IsProbingSecureWith
  infer_instance

omit [DecidableEq W] in
/-- With one encoding for all inputs, `IsProbingSecureWith` is `IsProbingSecure`. -/
theorem isProbingSecureWith_const [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} :
    IsProbingSecureWith G (fun _ => enc) t ↔ IsProbingSecure G enc t :=
  Iff.rfl

omit [DecidableEq W] in
/-- A selection of the outputs does not change the wires. Thus it does not change probing
security. -/
theorem isProbingSecureWith_comapOutputs [Fintype ι] [DecidableEq ι] [Fintype V] {κ' : Type*}
    {G : Gadget ι κ nI nO V R W} {enc : ι → Encoding nI V} {t : ℕ} (g : κ' → κ) :
    IsProbingSecureWith (G.comapOutputs g) enc t ↔ IsProbingSecureWith G enc t :=
  Iff.rfl

omit [DecidableEq W] in
/-- The selected shares and the simulated observations have the same joint distribution for each
secret. This is `Masking.Simulatable.joint_sharing` with an encoding for each input. -/
theorem joint_sharing_with [Fintype ι] [DecidableEq ι] [Fintype V]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {obs : (ι → Fin nI → V) → R → Ω} {S : ι → Finset (Fin nI)}
    {enc : ι → Encoding nI V} {t : ℕ} (hs : Simulatable obs S) (hS : ∀ i, (S i).card ≤ t)
    (henc : ∀ i, (enc i).IsPrivate t) (s s' : ι → V) :
    SameDist (fun p : (∀ i, (enc i).Sharing (s i)) × R =>
      ((fun i => (S i).restrict (p.1 i).val), obs (fun i => (p.1 i).val) p.2))
      (fun p : (∀ i, (enc i).Sharing (s' i)) × R =>
      ((fun i => (S i).restrict (p.1 i).val), obs (fun i => (p.1 i).val) p.2)) := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    rw [show s = s' from funext (fun i => isEmptyElim (s i))]
  | inr hV =>
    let : Inhabited V := Classical.inhabited_of_nonempty hV
    obtain ⟨sim, hsim⟩ := (simulatable_iff_exists_simulator _ _).mp hs
    let proj (a : ι → V) (i : ι) (x : (enc i).Sharing (a i)) := (S i).restrict x.val
    have hp : ∀ i, SameDist (proj s i) (proj s' i) := fun i => henc i (S i) (hS i) _ _
    let select (x : ι → Fin nI → V) := fun i => (S i).restrict (x i)
    have he (a : ι → V) := sameDist_bind_congr
      (fun (x : ∀ i, (enc i).Sharing (a i)) i => (x i).val)
      (g := fun x r => (select x, obs x r)) (g' := fun x r => (select x, sim (select x) r))
      (fun x => (hsim x).comp (Prod.mk (select x)))
    intro v
    rw [(he s).count_eq v, (he s').count_eq v]
    exact (sameDist_pi hp).bind (fun y r => (y, sim y r)) v

/-- Non-interference and private encodings give probing security. Each input can have its own
encoding. -/
theorem isProbingSecureWith_of_isNI [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : ι → Encoding nI V} {t : ℕ} (h : IsNI G t)
    (henc : ∀ i, (enc i).IsPrivate t) : IsProbingSecureWith G enc t := by
  intro P hP s s'
  obtain ⟨S, hS, hs⟩ := h P hP
  exact (joint_sharing_with hs (fun i => (hS i).trans hP) henc s s').comp Prod.snd

end Probing

/-! ### Domains -/

/-- The two masking domains of a word. -/
inductive Dom where
  /-- Boolean masking: the secret is the XOR of the shares. -/
  | bool
  /-- Arithmetic masking: the secret is the sum of the shares modulo `2 ^ k`. -/
  | arith
  deriving DecidableEq, Repr

/-- The encoding of a domain. -/
def Dom.enc (n k : ℕ) : Dom → Encoding n (BitVec k)
  | .bool => xorEncoding n k
  | .arith => addEncoding n (BitVec k)

@[simp]
theorem Dom.enc_bool (n k : ℕ) : Dom.bool.enc n k = xorEncoding n k := rfl

@[simp]
theorem Dom.enc_arith (n k : ℕ) : Dom.arith.enc n k = addEncoding n (BitVec k) := rfl

/-- Each of the two encodings with `n + 1` shares is private for the order `n`. -/
theorem Dom.enc_isPrivate (n k : ℕ) (d : Dom) : (d.enc (n + 1) k).IsPrivate n := by
  cases d
  · exact xorEncoding_isPrivate n k
  · exact addEncoding_isPrivate n (BitVec k)

/-! ### Typed cells -/

/-- A cell for `n` shares of `k`-bit words with a domain for each input sharing and each output
sharing, a function on the secrets, and a declared cost. The fields `gates` and `rands` are
declarations. For a cell from a circuit they are the gate count and the number of random words
of the circuit (`MCell.ofCircuit`). -/
structure MCell (n k : ℕ) where
  /-- The cell of the library. -/
  cell : Cell (BitVec k) n
  /-- The domain of each input sharing. -/
  dIn : cell.In → Dom
  /-- The domain of each output sharing. -/
  dOut : cell.Out → Dom
  /-- The function on the secrets. -/
  fn : (cell.In → BitVec k) → cell.Out → BitVec k
  /-- The number of gates. -/
  gates : ℕ
  /-- The number of random words. -/
  rands : ℕ

namespace MCell

variable {n k : ℕ}

/-- The gadget of the cell is `t`-PINI. -/
def IsPINI (C : MCell n k) (t : ℕ) : Prop := C.cell.IsPINI t

/-- The cell computes its function. Each sharing decodes with the encoding of its domain. -/
def Correct (C : MCell n k) : Prop :=
  ImplementsWith C.cell.gadget (fun a => (C.dIn a).enc n k) (fun b => (C.dOut b).enc n k) C.fn

/-- The tape cardinality agrees with the declared count. At width zero all counts
give the same cardinality. -/
def RandOk (C : MCell n k) : Prop := Fintype.card C.cell.Rand = (2 ^ k) ^ C.rands

instance IsPINI.decidable (C : MCell n k) (t : ℕ) : Decidable (C.IsPINI t) :=
  inferInstanceAs (Decidable (C.cell.IsPINI t))

instance RandOk.decidable (C : MCell n k) : Decidable C.RandOk :=
  inferInstanceAs (Decidable (_ = _))

/-- The typed cell of a word-level circuit. The cost is the cost of the circuit. -/
abbrev ofCircuit {a b : ℕ} (c : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n)
    (dIn : Fin a → Dom) (dOut : Fin b → Dom) (fn : (Fin a → BitVec k) → Fin b → BitVec k) :
    MCell n k :=
  ⟨wordCell c, dIn, dOut, fn, c.size, c.randCount⟩

/-- The declared random count of a circuit cell is correct. -/
theorem ofCircuit_randOk {a b : ℕ} (c : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n)
    (dIn : Fin a → Dom) (dOut : Fin b → Dom) (fn : (Fin a → BitVec k) → Fin b → BitVec k) :
    (ofCircuit c dIn dOut fn).RandOk := by
  change Fintype.card (Fin c.randCount → BitVec k) = _
  rw [Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin]

/-- A circuit with one encoding for the inputs and one encoding for the outputs is a correct
typed cell if it implements its function. -/
theorem ofCircuit_correct {a b : ℕ} {c : MaskedCircuit (wordSignature k) (Fin a) (Fin b) n n}
    {dI dO : Dom} {fn : (Fin a → BitVec k) → Fin b → BitVec k}
    (h : Implements (c.toGadget (wordInterp k)) (dI.enc n k) (dO.enc n k) fn) :
    (ofCircuit c (fun _ => dI) (fun _ => dO) fn).Correct :=
  h

end MCell

/-! ### Typed networks -/

/-- A network of typed cells. The network inputs are the sharings with an index in `ι`. The type
`κ` is the index type of all sharings of the network. -/
inductive MNet (n k : ℕ) (ι : Type) : Type → Type 1
  /-- The network without cells. -/
  | nil : MNet n k ι ι
  /-- Append the cell `C`. Input `a` of `C` is the sharing `f a`. -/
  | snoc {κ : Type} (N : MNet n k ι κ) (C : MCell n k) (f : C.cell.In → κ) :
      MNet n k ι (κ ⊕ C.cell.Out)

namespace MNet

variable {n k : ℕ} {ι κ μ : Type}

/-- The network of the library. -/
def toNetwork : {κ : Type} → MNet n k ι κ → Network (BitVec k) n ι κ
  | _, .nil => .nil
  | _, .snoc N C f => N.toNetwork.snoc C.cell f

/-- The typed cells in the topological order. -/
def cells : {κ : Type} → MNet n k ι κ → List (MCell n k)
  | _, .nil => []
  | _, .snoc N C _ => N.cells ++ [C]

/-- The domain of each sharing, from the domains `dι` of the network inputs. -/
def dom (dι : ι → Dom) : {κ : Type} → MNet n k ι κ → κ → Dom
  | _, .nil => dι
  | _, .snoc N C _ => Sum.elim (N.dom dι) C.dOut

/-- Each input of each cell reads a sharing of the domain that the cell expects. -/
def WellTyped (dι : ι → Dom) : {κ : Type} → MNet n k ι κ → Prop
  | _, .nil => True
  | _, .snoc N C f => N.WellTyped dι ∧ ∀ a, N.dom dι (f a) = C.dIn a

/-- The composed function: the secret of each sharing as a function of the secrets of the
network inputs. -/
def eval : {κ : Type} → MNet n k ι κ → (ι → BitVec k) → κ → BitVec k
  | _, .nil => fun s => s
  | _, .snoc N C f => fun s => Sum.elim (N.eval s) (C.fn fun a => N.eval s (f a))

/-- The number of gates: the sum for all cells. -/
def gates : {κ : Type} → MNet n k ι κ → ℕ
  | _, .nil => 0
  | _, .snoc N C _ => N.gates + C.gates

/-- The number of random words: the sum for all cells. -/
def rands : {κ : Type} → MNet n k ι κ → ℕ
  | _, .nil => 0
  | _, .snoc N C _ => N.rands + C.rands

/-- The gadget with output sharings `g` retains the input shares and all cell wires. -/
abbrev gadget (N : MNet n k ι κ) (g : μ → κ) :
    Gadget ι μ n n (BitVec k) N.toNetwork.Rand N.toNetwork.Wire :=
  N.toNetwork.select g

instance WellTyped.decidable (dι : ι → Dom) :
    {κ : Type} → (N : MNet n k ι κ) → Decidable (N.WellTyped dι)
  | _, .nil => .isTrue trivial
  | _, .snoc N C f =>
    have := WellTyped.decidable dι N
    inferInstanceAs (Decidable (_ ∧ ∀ a, N.dom dι (f a) = C.dIn a))

@[simp]
theorem cells_nil : (nil : MNet n k ι ι).cells = [] := rfl

@[simp]
theorem cells_snoc (N : MNet n k ι κ) (C : MCell n k) (f : C.cell.In → κ) :
    (N.snoc C f).cells = N.cells ++ [C] := rfl

@[simp]
theorem gates_snoc (N : MNet n k ι κ) (C : MCell n k) (f : C.cell.In → κ) :
    (N.snoc C f).gates = N.gates + C.gates := rfl

@[simp]
theorem rands_snoc (N : MNet n k ι κ) (C : MCell n k) (f : C.cell.In → κ) :
    (N.snoc C f).rands = N.rands + C.rands := rfl

@[simp]
theorem gates_nil : (nil : MNet n k ι ι).gates = 0 := rfl

@[simp]
theorem rands_nil : (nil : MNet n k ι ι).rands = 0 := rfl

/-- The cells of the library network are the cells of the typed cells. -/
theorem cells_toNetwork (N : MNet n k ι κ) : N.toNetwork.cells = N.cells.map MCell.cell := by
  induction N with
  | nil => rfl
  | snoc N C f ih => simp [toNetwork, ih]

/-- The cost is the sum of the declared costs of the cells. -/
theorem gates_eq_sum (N : MNet n k ι κ) : N.gates = (N.cells.map MCell.gates).sum := by
  induction N with
  | nil => rfl
  | snoc N C f ih => simp [ih]

/-- The random count is the sum of the declared random counts of the cells. -/
theorem rands_eq_sum (N : MNet n k ι κ) : N.rands = (N.cells.map MCell.rands).sum := by
  induction N with
  | nil => rfl
  | snoc N C f ih => simp [ih]

/-- A network input has the domain that `dι` gives. -/
@[simp]
theorem dom_input (dι : ι → Dom) (N : MNet n k ι κ) (i : ι) :
    N.dom dι (N.toNetwork.input i) = dι i := by
  induction N with
  | nil => rfl
  | snoc N C f ih => exact ih

/-- The composed function gives the secret of a network input without a change. -/
@[simp]
theorem eval_input (N : MNet n k ι κ) (s : ι → BitVec k) (i : ι) :
    N.eval s (N.toNetwork.input i) = s i := by
  induction N with
  | nil => rfl
  | snoc N C f ih => exact ih

/-- **Composition.** A typed network of `t`-PINI cells is `t`-PINI, for each graph. All sharings
of the network are outputs. The statement needs no typing. -/
theorem isPINI [DecidableEq ι] [Fintype κ] (N : MNet n k ι κ) {t : ℕ}
    (h : ∀ C ∈ N.cells, C.IsPINI t) : Masking.IsPINI N.toNetwork.toGadget t := by
  refine N.toNetwork.isPINI fun C hC => ?_
  rw [cells_toNetwork] at hC
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  exact h D hD

/-- A typed network of `t`-PINI cells with a selection of the outputs is `t`-PINI. -/
theorem isPINI_gadget [DecidableEq ι] [Fintype κ] [Fintype μ] (N : MNet n k ι κ) {t : ℕ}
    (h : ∀ C ∈ N.cells, C.IsPINI t) (g : μ → κ) : Masking.IsPINI (N.gadget g) t :=
  (N.isPINI h).comapOutputs g

/-- **Typed correctness.** A well-typed network of correct cells computes the composed function
`eval`. The sharing `k` decodes with the encoding of its domain `N.dom dι k`. -/
theorem implementsWith (dι : ι → Dom) (N : MNet n k ι κ) (hT : N.WellTyped dι)
    (h : ∀ C ∈ N.cells, C.Correct) :
    ImplementsWith N.toNetwork.toGadget (fun i => (dι i).enc n k)
      (fun c => (N.dom dι c).enc n k) N.eval := by
  induction N with
  | nil => exact fun _ _ _ => rfl
  | snoc N C f ih =>
    obtain ⟨hTN, hf⟩ := hT
    have hN := ih hTN fun D hD => h D (by simp [hD])
    have hC : C.Correct := h C (by simp)
    have key (x : ι → Fin n → BitVec k) (q : N.toNetwork.Rand) (a : C.cell.In) :
        ((C.dIn a).enc n k).decode (N.toNetwork.toGadget.output x q (f a)) =
          N.eval (fun i => ((dι i).enc n k).decode (x i)) (f a) := by
      rw [← hf a]
      exact hN x q (f a)
    rintro x r (c | b)
    · exact hN x r.1 c
    · exact (hC _ r.2 b).trans (congrArg (fun s => C.fn s b) (funext fun a => key x r.1 a))

/-- Typed correctness with a selection of the outputs. -/
theorem implementsWith_gadget (dι : ι → Dom) (N : MNet n k ι κ) (hT : N.WellTyped dι)
    (h : ∀ C ∈ N.cells, C.Correct) (g : μ → κ) :
    ImplementsWith (N.gadget g) (fun i => (dι i).enc n k)
      (fun m => (N.dom dι (g m)).enc n k) fun s m => N.eval s (g m) :=
  fun x r m => N.implementsWith dι hT h x r (g m)

/-- **Probing security.** A typed network of `t`-PINI cells with `n + 1` shares and `t ≤ n` is
`t`-probing secure. Probes cover network inputs and all cell wires. Each input can have its own
domain. The statement needs no typing of the cells. -/
theorem isProbingSecureWith [Fintype ι] [DecidableEq ι] [Fintype κ] {n : ℕ}
    (N : MNet (n + 1) k ι κ) {t : ℕ} (ht : t ≤ n) (h : ∀ C ∈ N.cells, C.IsPINI t)
    (dι : ι → Dom) :
    IsProbingSecureWith N.toNetwork.toGadget (fun i => (dι i).enc (n + 1) k) t :=
  isProbingSecureWith_of_isNI (N.isPINI h).isNI fun i => (Dom.enc_isPrivate n k (dι i)).mono ht

/-- Probing security with a selection of the outputs. -/
theorem isProbingSecureWith_gadget [Fintype ι] [DecidableEq ι] [Fintype κ] {n : ℕ}
    (N : MNet (n + 1) k ι κ) {t : ℕ} (ht : t ≤ n) (h : ∀ C ∈ N.cells, C.IsPINI t)
    (dι : ι → Dom) (g : μ → κ) :
    IsProbingSecureWith (N.gadget g) (fun i => (dι i).enc (n + 1) k) t :=
  N.isProbingSecureWith ht h dι

/-- Probing security of a network with Boolean inputs only, as `Masking.IsProbingSecure`. -/
theorem isProbingSecure_bool [Fintype ι] [DecidableEq ι] [Fintype κ] {n : ℕ}
    (N : MNet (n + 1) k ι κ) {t : ℕ} (ht : t ≤ n) (h : ∀ C ∈ N.cells, C.IsPINI t)
    (g : μ → κ) : IsProbingSecure (N.gadget g) (xorEncoding (n + 1) k) t :=
  N.isProbingSecureWith ht h fun _ => Dom.bool

/-- **Random cost.** If the declared random count of each cell is correct, the random space of
the network has `(2 ^ k) ^ N.rands` elements. -/
theorem card_rand (N : MNet n k ι κ) (h : ∀ C ∈ N.cells, C.RandOk) :
    Fintype.card N.toNetwork.Rand = (2 ^ k) ^ N.rands := by
  induction N with
  | nil => exact Fintype.card_punit
  | snoc N C f ih =>
    have hN := ih fun D hD => h D (by simp [hD])
    have hC : C.RandOk := h C (by simp)
    change Fintype.card (N.toNetwork.Rand × C.cell.Rand) = _
    rw [Fintype.card_prod, hN, hC, rands_snoc, pow_add]

end MNet

end PINIMixed

end Masking
