/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Composition
public import Masking.Circuit.Masked

/-!
# Sequential composition of two circuits as one circuit

The gadget `G₂.comp G₁` is a semantic object. It has separate wires for the two gadgets. This file
gives the related syntactic object: one `MaskedCircuit` that has the gates of the first circuit and
then the gates of the second circuit. The share inputs of the second circuit are the output wires
of the first circuit. The construction assumes `c₁.WellFormed`. Correctness transfers
directly. The security transfer uses `ReadsRands c₂`. The proof of well-formed
outputs assumes `c₂.WellFormed`.

## Main definitions

* `Masking.PINIConv.liftProgram`: a program with more circuit inputs.
* `Masking.PINIConv.appendProgram`: the gates of a second program after a first program.
* `Masking.PINIConv.seqCircuit c₂ c₁ h`: the circuit of `c₁`, then the circuit of `c₂`. The proof `h`
  says that each output position of `c₁` selects a program wire.
* `Masking.PINIConv.seqMap`: the map from the wires of the gadget composition to the wires of the
  circuit.

## Main statements

* `Masking.PINIConv.seqCircuit_size`, `Masking.PINIConv.seqCircuit_randCount`: the costs are sums.
* `Masking.PINIConv.isNI_of_wireMap`, `Masking.PINIConv.isSNI_of_wireMap`,
  `Masking.PINIConv.isPINI_of_wireMap`: a surjective map of the wires that keeps the values and
  the outputs keeps the three notions.
* `Masking.PINIConv.seqCircuit_isNI_of_comp`, `Masking.PINIConv.seqCircuit_isSNI_of_comp`,
  `Masking.PINIConv.seqCircuit_isPINI_of_comp`, `Masking.PINIConv.seqCircuit_implements_of_comp`: the transfer
  from the gadget composition to the circuit.

## Implementation notes

The proof uses `Masking.PINIConv.ReadsRands` to show that `seqMap` covers every circuit wire.
Each declared random word of `c₂` must have a program input. The condition concerns the input
layout. A gate may leave the word unused. Every circuit from `MaskedCircuit.build` satisfies it.
`seqMap_surjective_iff` in `Contracts.lean` gives the converse for this map.

A share input of `c₂` is not a new wire of the circuit. A probe on it is a probe on the output wire
of `c₁`. The gadget composition has the two wires, with the same value.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

/-! ### Programs -/

section Program

variable {σ : Signature.{0}} {N G n g m : ℕ} {V : Type*}

/-- A wire of a program, as a wire of the program with `m` more inputs. -/
def liftWire (m : ℕ) : Wire n g → Wire (n + m) g
  | .input a => .input (Fin.castAdd m a)
  | .gate j => .gate j

/-- The same gates in a program with `m` more inputs. The new inputs are after the old inputs. -/
def liftProgram (m : ℕ) : {g : ℕ} → Program σ n g → Program σ (n + m) g
  | _, .empty => .empty
  | _, .gate p line => (liftProgram m p).gate (line.mapWires (liftWire m))

/-- The lift of wires commutes with the step to a program with one more gate. -/
theorem liftWire_castSucc (w : Wire n g) : liftWire m w.castSucc = (liftWire m w).castSucc := by
  cases w <;> rfl

/-- The lifted program has the values of the original program on the old inputs. -/
theorem liftProgram_trace (I : Interpretation σ V) (p : Program σ n g) (y : Fin (n + m) → V)
    (w : Wire n g) :
    (liftProgram m p).trace I y (liftWire m w) = p.trace I (fun a => y (Fin.castAdd m a)) w := by
  induction p with
  | empty =>
    cases w with
    | input a => rfl
    | gate j => exact j.elim0
  | gate p line ih =>
    cases w with
    | input a => rfl
    | gate j =>
      induction j using Fin.lastCases with
      | cast j =>
        rw [← Wire.castSucc_gate, liftWire_castSucc]
        exact (Program.trace_gate_castSucc _ _ _ _ _).trans
          ((ih _).trans (Program.trace_gate_castSucc _ _ _ _ _).symm)
      | last =>
        change ((liftProgram m p).gate _).eval I y (Fin.last _) =
          (p.gate line).eval I _ (Fin.last _)
        rw [Program.eval_gate_last, Program.eval_gate_last]
        exact Line.eval_mapWires _ _ _ _ _ _ _ ih

/-- A wire of the first program, as a wire of the program with `g` more gates. -/
def oldWire (g : ℕ) : Wire N G → Wire N (G + g)
  | .input a => .input a
  | .gate j => .gate (Fin.castAdd g j)

/-- A wire of the second program, as a wire of the appended program. The map `inp` gives the wire
of the first program for each input of the second program. -/
def appWire (inp : Fin n → Wire N G) : Wire n g → Wire N (G + g)
  | .input a => oldWire g (inp a)
  | .gate j => .gate (Fin.natAdd G j)

/-- The gates of the program `p` after the gates of the program `q`. The map `inp` gives the wire
of `q` for each input of `p`. -/
def appendProgram (q : Program σ N G) (inp : Fin n → Wire N G) :
    {g : ℕ} → Program σ n g → Program σ N (G + g)
  | _, .empty => q
  | _, .gate p line => (appendProgram q inp p).gate (line.mapWires (appWire inp))

/-- An old wire in a program with one more appended gate. -/
theorem oldWire_succ (w : Wire N G) : oldWire (g + 1) w = (oldWire g w).castSucc := by
  cases w <;> rfl

/-- Without appended gates an old wire does not change. -/
theorem oldWire_zero (w : Wire N G) : oldWire 0 w = w := by
  cases w <;> rfl

/-- The map of the wires of the second program commutes with the step to one more gate. -/
theorem appWire_castSucc (inp : Fin n → Wire N G) (w : Wire n g) :
    appWire inp w.castSucc = (appWire inp w).castSucc := by
  cases w with
  | input a => exact oldWire_succ _
  | gate j => rfl

/-- The appended program keeps the values of the first program. -/
theorem appendProgram_trace_old (I : Interpretation σ V) (q : Program σ N G)
    (inp : Fin n → Wire N G) (p : Program σ n g) (y : Fin N → V) (w : Wire N G) :
    (appendProgram q inp p).trace I y (oldWire g w) = q.trace I y w := by
  induction p with
  | empty => rw [oldWire_zero]; rfl
  | gate p line ih =>
    rw [oldWire_succ]
    exact (Program.trace_gate_castSucc _ _ _ _ _).trans ih

/-- The gates of the second program have the values of the second program, on the inputs that the
map `inp` selects. -/
theorem appendProgram_trace_new (I : Interpretation σ V) (q : Program σ N G)
    (inp : Fin n → Wire N G) (p : Program σ n g) (y : Fin N → V) (w : Wire n g) :
    (appendProgram q inp p).trace I y (appWire inp w) =
      p.trace I (fun a => q.trace I y (inp a)) w := by
  induction p with
  | empty =>
    cases w with
    | input a => exact appendProgram_trace_old I q inp .empty y (inp a)
    | gate j => exact j.elim0
  | gate p line ih =>
    cases w with
    | input a => exact appendProgram_trace_old I q inp (p.gate line) y (inp a)
    | gate j =>
      induction j using Fin.lastCases with
      | cast j =>
        rw [← Wire.castSucc_gate, appWire_castSucc]
        exact (Program.trace_gate_castSucc _ _ _ _ _).trans
          ((ih _).trans (Program.trace_gate_castSucc _ _ _ _ _).symm)
      | last =>
        change ((appendProgram q inp p).gate _).eval I y (Fin.last _) =
          (p.gate line).eval I _ (Fin.last _)
        rw [Program.eval_gate_last, Program.eval_gate_last]
        exact Line.eval_mapWires _ _ _ _ _ _ _ ih

end Program

/-! ### Maps of wires between two gadgets -/

section WireMap

variable {ι κ : Type*} {nI nO n : ℕ} {V R R' W W' : Type*}
variable [Fintype R] [Fintype R'] [DecidableEq V] [DecidableEq W] [DecidableEq W']

omit [DecidableEq W] in
/-- A map of the wires that keeps the values keeps the simulations. -/
theorem simulatable_of_wireMap {G : Gadget ι κ nI nO V R W} {G' : Gadget ι κ nI nO V R' W'}
    (φ : W → W') (e : R' ≃ R) (hw : ∀ w x r, G'.wire (φ w) x r = G.wire w x (e r))
    {P : Finset W} {S : ι → Finset (Fin nI)} (hs : Simulatable (G.obs P) S) :
    Simulatable (G'.obs (P.image φ)) S := by
  intro x x' hx
  obtain ⟨E, hE⟩ := (hs x x' hx).exists_equiv
  refine sameDist_of_equiv ((e.trans E).trans e.symm) fun r => funext fun v => ?_
  obtain ⟨w, hwP, hv⟩ := Finset.mem_image.mp v.2
  change G'.wire v.1 x' _ = G'.wire v.1 x r
  rw [← hv, hw, hw]
  have hr : e (((e.trans E).trans e.symm) r) = E (e r) := e.apply_symm_apply _
  rw [hr]
  exact congrFun (hE (e r)) ⟨w, hwP⟩

variable {G : Gadget ι κ nI nO V R W} {G' : Gadget ι κ nI nO V R' W'} {φ : W → W'} {e : R' ≃ R}

omit [Fintype R] [Fintype R'] [DecidableEq V] in
private theorem image_outWires (hout : ∀ k j, G'.out k j = φ (G.out k j))
    (O : Finset (κ × Fin nO)) : (G.outWires O).image φ = G'.outWires O := by
  unfold Gadget.outWires
  rw [Finset.image_image]
  exact Finset.image_congr fun p _ => (hout p.1 p.2).symm

/-- A surjective map of the wires that keeps the values keeps non-interference. -/
theorem isNI_of_wireMap (φ : W → W') (e : R' ≃ R)
    (hw : ∀ w x r, G'.wire (φ w) x r = G.wire w x (e r)) (hφ : Function.Surjective φ) {t : ℕ}
    (hG : IsNI G t) : IsNI G' t := by
  intro P hP
  obtain ⟨ψ, hψ⟩ := hφ.hasRightInverse
  have hc : (P.image ψ).card ≤ P.card := Finset.card_image_le
  obtain ⟨S, hS, hs⟩ := hG (P.image ψ) (hc.trans hP)
  refine ⟨S, fun i => (hS i).trans hc, ?_⟩
  have h := simulatable_of_wireMap φ e hw hs
  rwa [Finset.image_image, hψ.comp_eq_id, Finset.image_id] at h

/-- A surjective map of the wires that keeps the values and the outputs keeps strong
non-interference. -/
theorem isSNI_of_wireMap (φ : W → W') (e : R' ≃ R)
    (hw : ∀ w x r, G'.wire (φ w) x r = G.wire w x (e r)) (hφ : Function.Surjective φ)
    (hout : ∀ k j, G'.out k j = φ (G.out k j)) {t : ℕ} (hG : IsSNI G t) : IsSNI G' t := by
  intro P O hP
  obtain ⟨ψ, hψ⟩ := hφ.hasRightInverse
  have hc : (P.image ψ).card ≤ P.card := Finset.card_image_le
  obtain ⟨S, hS, hs⟩ := hG (P.image ψ) O ((Nat.add_le_add_right hc _).trans hP)
  refine ⟨S, fun i => (hS i).trans hc, ?_⟩
  have h := simulatable_of_wireMap φ e hw hs
  rwa [Finset.image_union, Finset.image_image, hψ.comp_eq_id, Finset.image_id,
    image_outWires hout] at h

/-- A surjective map of the wires that keeps the values and the outputs keeps PINI. -/
theorem isPINI_of_wireMap [Fintype κ] {G : Gadget ι κ n n V R W} {G' : Gadget ι κ n n V R' W'}
    (φ : W → W') (e : R' ≃ R) (hw : ∀ w x r, G'.wire (φ w) x r = G.wire w x (e r))
    (hφ : Function.Surjective φ) (hout : ∀ k j, G'.out k j = φ (G.out k j)) {t : ℕ}
    (hG : IsPINI G t) : IsPINI G' t := by
  intro P A hP
  obtain ⟨ψ, hψ⟩ := hφ.hasRightInverse
  have hc : (P.image ψ).card ≤ P.card := Finset.card_image_le
  obtain ⟨B, hB, hs⟩ := hG (P.image ψ) A ((Nat.add_le_add_right hc _).trans hP)
  refine ⟨B, hB.trans hc, ?_⟩
  have h := simulatable_of_wireMap φ e hw hs
  rwa [Finset.image_union, Finset.image_image, hψ.comp_eq_id, Finset.image_id,
    Gadget.outWiresAt, image_outWires hout] at h

omit [Fintype R] [Fintype R'] [DecidableEq V] [DecidableEq W] [DecidableEq W'] in
/-- A map of the wires that keeps the values and the outputs keeps the correctness. -/
theorem implements_of_wireMap (φ : W → W') (e : R' ≃ R)
    (hw : ∀ w x r, G'.wire (φ w) x r = G.wire w x (e r))
    (hout : ∀ k j, G'.out k j = φ (G.out k j)) {encIn : Encoding nI V} {encOut : Encoding nO V}
    {f : (ι → V) → κ → V} (hG : Implements G encIn encOut f) : Implements G' encIn encOut f := by
  intro x r k
  refine Eq.trans (congrArg encOut.decode (funext fun j => ?_)) (hG x (e r) k)
  change G'.wire (G'.out k j) x r = G.wire (G.out k j) x (e r)
  rw [hout, hw]

end WireMap

/-! ### The circuit -/

section Circuit

variable {σ : Signature.{0}} {ι κ μ : Type*} {nI nM nO : ℕ}

/-- Each random value of the circuit has a program input. A circuit of `MaskedCircuit.build` has
this property. -/
def ReadsRands (c : MaskedCircuit σ κ μ nM nO) : Prop :=
  ∀ q : Fin c.randCount, ∃ a, c.src a = .inr q

/-- A complete circuit has a program input for each random value. -/
theorem readsRands_of_complete {c : MaskedCircuit σ κ μ nM nO} (h : c.Complete) : ReadsRands c :=
  fun q => h (.inr q)

/-- A circuit of the builder has a program input for each random value. -/
theorem readsRands_build (m nI nO o r : ℕ) (body : BuildM σ (m * nI + r) (List (List WireId))) :
    ReadsRands (MaskedCircuit.build m nI nO o r body) :=
  readsRands_of_complete (MaskedCircuit.complete_build m nI nO o r body)

variable (c₂ : MaskedCircuit σ κ μ nM nO) (c₁ : MaskedCircuit σ ι κ nI nM) (h : c₁.WellFormed)

/-- The wire of the first circuit for each input of the second circuit. A share input is the wire of
the related output share of the first circuit. A random input is a new circuit input. -/
def seqInp (a : Fin c₂.inputCount) : Wire (c₁.inputCount + c₂.randCount) c₁.size :=
  match c₂.src a with
  | .inl p => liftWire c₂.randCount ((c₁.out p.1 p.2).get (h p.1 p.2))
  | .inr q => .input (Fin.natAdd c₁.inputCount q)

/-- The source of each input of the composed circuit. -/
def seqSrc : Fin (c₁.inputCount + c₂.randCount) →
    (ι × Fin nI) ⊕ Fin (c₁.randCount + c₂.randCount) :=
  Fin.addCases (fun a => (c₁.src a).map id (Fin.castAdd c₂.randCount))
    fun q => .inr (Fin.natAdd c₁.randCount q)

/-- The circuit `c₁`, then the circuit `c₂`, as one circuit. The inputs are the inputs of `c₁` and
one new input for each random value of `c₂`. The gates are the gates of `c₁` and then the gates of
`c₂`. -/
def seqCircuit : MaskedCircuit σ ι μ nI nO where
  inputCount := c₁.inputCount + c₂.randCount
  randCount := c₁.randCount + c₂.randCount
  size := c₁.size + c₂.size
  program := appendProgram (liftProgram c₂.randCount c₁.program) (seqInp c₂ c₁ h) c₂.program
  src := seqSrc c₂ c₁
  out := fun k j => (c₂.out k j).map (appWire (seqInp c₂ c₁ h))

/-- The number of gates is the sum of the two numbers of gates. -/
@[simp]
theorem seqCircuit_size : (seqCircuit c₂ c₁ h).size = c₁.size + c₂.size := rfl

/-- The declared random input counts add. -/
@[simp]
theorem seqCircuit_randCount : (seqCircuit c₂ c₁ h).randCount = c₁.randCount + c₂.randCount :=
  rfl

/-- The composed circuit is well-formed if the second circuit is well-formed. -/
theorem seqCircuit_wellFormed (h₂ : c₂.WellFormed) : (seqCircuit c₂ c₁ h).WellFormed := by
  intro k j
  have h' := h₂ k j
  change ((c₂.out k j).map (appWire (seqInp c₂ c₁ h))).isSome = true
  cases hc : c₂.out k j with
  | none => rw [hc] at h'; cases h'
  | some w => rfl

/-- The map from the wires of the gadget composition to the wires of the circuit. -/
def seqMap : Option (Wire c₁.inputCount c₁.size) ⊕ Option (Wire c₂.inputCount c₂.size) →
    Option (Wire (c₁.inputCount + c₂.randCount) (c₁.size + c₂.size))
  | .inl w => w.map fun w => oldWire c₂.size (liftWire c₂.randCount w)
  | .inr w => w.map (appWire (seqInp c₂ c₁ h))

variable {V : Type*}

/-- The random values of the circuit, as the pair of the random values of the two circuits. -/
def seqRand : (Fin (c₁.randCount + c₂.randCount) → V) ≃
    (Fin c₁.randCount → V) × (Fin c₂.randCount → V) :=
  (Fin.appendEquiv c₁.randCount c₂.randCount).symm

variable {c₂ c₁ h}

/-- A share input of the second circuit is an output wire of the first circuit. -/
theorem seqInp_share {a : Fin c₂.inputCount} {p : κ × Fin nM} (ha : c₂.src a = .inl p) :
    seqInp c₂ c₁ h a = liftWire c₂.randCount ((c₁.out p.1 p.2).get (h p.1 p.2)) := by
  simp only [seqInp, ha]

/-- A random input of the second circuit is a new program input of the composed circuit. -/
theorem seqInp_rand {a : Fin c₂.inputCount} {q : Fin c₂.randCount} (ha : c₂.src a = .inr q) :
    seqInp c₂ c₁ h a = .input (Fin.natAdd c₁.inputCount q) := by
  simp only [seqInp, ha]

/-- The value of a circuit input, with `Sum.elim`. -/
theorem inputVec_eq_elim (c : MaskedCircuit σ ι κ nI nM) (x : ι → Fin nI → V)
    (r : Fin c.randCount → V) (a : Fin c.inputCount) :
    c.inputVec x r a = Sum.elim (fun p : ι × Fin nI => x p.1 p.2) r (c.src a) := by
  unfold MaskedCircuit.inputVec
  cases c.src a <;> rfl

/-- The inputs of the composed circuit: first the inputs of `c₁`, then the random values of `c₂`. -/
def seqVec (c₂ : MaskedCircuit σ κ μ nM nO) (c₁ : MaskedCircuit σ ι κ nI nM)
    (x : ι → Fin nI → V) (r : Fin (c₁.randCount + c₂.randCount) → V) :
    Fin (c₁.inputCount + c₂.randCount) → V :=
  fun a => Sum.elim (fun p : ι × Fin nI => x p.1 p.2) r (seqSrc c₂ c₁ a)

/-- The first inputs of the composed circuit are the inputs of the first circuit. -/
theorem seqVec_left (x : ι → Fin nI → V) (r : Fin (c₁.randCount + c₂.randCount) → V) :
    (fun a => seqVec c₂ c₁ x r (Fin.castAdd c₂.randCount a)) =
      c₁.inputVec x (seqRand c₂ c₁ r).1 := by
  funext a
  have hs : seqSrc c₂ c₁ (Fin.castAdd c₂.randCount a) =
      (c₁.src a).map id (Fin.castAdd c₂.randCount) := Fin.addCases_left _
  rw [inputVec_eq_elim]
  unfold seqVec
  rw [hs]
  cases c₁.src a <;> rfl

/-- The last inputs of the composed circuit are the random values of the second circuit. -/
theorem seqVec_right (x : ι → Fin nI → V) (r : Fin (c₁.randCount + c₂.randCount) → V)
    (q : Fin c₂.randCount) :
    seqVec c₂ c₁ x r (Fin.natAdd c₁.inputCount q) = (seqRand c₂ c₁ r).2 q := by
  have hs : seqSrc c₂ c₁ (Fin.natAdd c₁.inputCount q) = .inr (Fin.natAdd c₁.randCount q) :=
    Fin.addCases_right _
  unfold seqVec
  rw [hs]
  rfl

variable [Inhabited V] (I : Interpretation σ V)

omit [Inhabited V] in
/-- The values of the wires of the first program inside the composed circuit. -/
theorem trace_lift (x : ι → Fin nI → V) (r : Fin (c₁.randCount + c₂.randCount) → V)
    (w : Wire c₁.inputCount c₁.size) :
    (liftProgram c₂.randCount c₁.program).trace I (seqVec c₂ c₁ x r)
      (liftWire c₂.randCount w) = c₁.program.trace I (c₁.inputVec x (seqRand c₂ c₁ r).1) w :=
  (liftProgram_trace I c₁.program _ w).trans
    (congrArg (fun y => c₁.program.trace I y w) (seqVec_left x r))

/-- The value of a wire that an output position selects. -/
theorem trace_get (c : MaskedCircuit σ ι κ nI nM) (x : ι → Fin nI → V)
    (r : Fin c.randCount → V) (o : Option (Wire c.inputCount c.size)) (ho : o.isSome) :
    c.program.trace I (c.inputVec x r) (o.get ho) = c.wireValue I x r o := by
  cases o with
  | none => cases ho
  | some w => rfl

/-- The values of the inputs of the second program inside the composed circuit. -/
theorem trace_seqInp (x : ι → Fin nI → V) (r : Fin (c₁.randCount + c₂.randCount) → V)
    (a : Fin c₂.inputCount) :
    (liftProgram c₂.randCount c₁.program).trace I (seqVec c₂ c₁ x r) (seqInp c₂ c₁ h a) =
      c₂.inputVec ((c₁.toGadget I).output x (seqRand c₂ c₁ r).1) (seqRand c₂ c₁ r).2 a := by
  rw [inputVec_eq_elim]
  cases hs : c₂.src a with
  | inl p =>
    rw [seqInp_share hs]
    exact (trace_lift I x r _).trans (trace_get I c₁ x _ _ _)
  | inr q =>
    rw [seqInp_rand hs]
    exact seqVec_right x r q

omit [Inhabited V] in
/-- The input vector of the composed circuit. -/
theorem seqCircuit_inputVec (x : ι → Fin nI → V) (r : Fin (c₁.randCount + c₂.randCount) → V) :
    (seqCircuit c₂ c₁ h).inputVec x r = seqVec c₂ c₁ x r :=
  funext fun a => inputVec_eq_elim (seqCircuit c₂ c₁ h) x r a

/-- The map `seqMap` keeps the values of the wires. -/
theorem seqMap_wire (x : ι → Fin nI → V) (r : Fin (c₁.randCount + c₂.randCount) → V)
    (w : Option (Wire c₁.inputCount c₁.size) ⊕ Option (Wire c₂.inputCount c₂.size)) :
    ((seqCircuit c₂ c₁ h).toGadget I).wire (seqMap c₂ c₁ h w) x r =
      ((c₂.toGadget I).comp (c₁.toGadget I)).wire w x (seqRand c₂ c₁ r) := by
  rcases w with (_ | w) | (_ | w)
  · rfl
  · change (appendProgram (liftProgram c₂.randCount c₁.program) (seqInp c₂ c₁ h)
      c₂.program).trace I ((seqCircuit c₂ c₁ h).inputVec x r)
      (oldWire c₂.size (liftWire c₂.randCount w)) = _
    rw [seqCircuit_inputVec, appendProgram_trace_old]
    exact trace_lift I x r w
  · rfl
  · change (appendProgram (liftProgram c₂.randCount c₁.program) (seqInp c₂ c₁ h)
      c₂.program).trace I ((seqCircuit c₂ c₁ h).inputVec x r)
      (appWire (seqInp c₂ c₁ h) w) = _
    rw [seqCircuit_inputVec, appendProgram_trace_new]
    exact congrArg (fun y => c₂.program.trace I y w) (funext fun a => trace_seqInp I x r a)

/-- The map `seqMap` reaches each wire of the circuit, if the second circuit has a program input for
each of its random values. -/
theorem seqMap_surjective (hr : ReadsRands c₂) : Function.Surjective (seqMap c₂ c₁ h) := by
  rintro (_ | w | j)
  · exact ⟨.inl none, rfl⟩
  · induction w using Fin.addCases with
    | left a => exact ⟨.inl (some (.input a)), rfl⟩
    | right q =>
      obtain ⟨a, ha⟩ := hr q
      refine ⟨.inr (some (.input a)), ?_⟩
      change some (oldWire c₂.size (seqInp c₂ c₁ h a)) = _
      rw [seqInp_rand ha]
      rfl
  · induction j using Fin.addCases with
    | left j => exact ⟨.inl (some (.gate j)), rfl⟩
    | right j => exact ⟨.inr (some (.gate j)), rfl⟩

omit [Inhabited V] in
/-- Correctness of two gadgets gives correctness of the gadget composition. -/
theorem implements_comp {R₁ R₂ W₁ W₂ : Type*} {G₂ : Gadget κ μ nM nO V R₂ W₂}
    {G₁ : Gadget ι κ nI nM V R₁ W₁} {encIn : Encoding nI V} {encM : Encoding nM V}
    {encOut : Encoding nO V} {f : (ι → V) → κ → V} {g : (κ → V) → μ → V}
    (h₂ : Implements G₂ encM encOut g) (h₁ : Implements G₁ encIn encM f) :
    Implements (G₂.comp G₁) encIn encOut fun s => g (f s) := by
  intro x r k
  refine (h₂ _ r.2 k).trans (congrArg (fun s => g s k) (funext fun i => ?_))
  exact h₁ x r.1 i

/-- Correctness of the gadget composition gives correctness of the circuit. -/
theorem seqCircuit_implements_of_comp {encIn : Encoding nI V} {encOut : Encoding nO V}
    {f : (ι → V) → μ → V}
    (hG : Implements ((c₂.toGadget I).comp (c₁.toGadget I)) encIn encOut f) :
    Implements ((seqCircuit c₂ c₁ h).toGadget I) encIn encOut f :=
  implements_of_wireMap (seqMap c₂ c₁ h) (seqRand c₂ c₁) (fun w x r => seqMap_wire I x r w)
    (fun _ _ => rfl) hG

/-- The correctness of the two circuits gives the correctness of the composed circuit. -/
theorem seqCircuit_implements {encIn : Encoding nI V} {encM : Encoding nM V}
    {encOut : Encoding nO V} {f : (ι → V) → κ → V} {g : (κ → V) → μ → V}
    (h₂ : Implements (c₂.toGadget I) encM encOut g)
    (h₁ : Implements (c₁.toGadget I) encIn encM f) :
    Implements ((seqCircuit c₂ c₁ h).toGadget I) encIn encOut fun s => g (f s) :=
  seqCircuit_implements_of_comp I (implements_comp h₂ h₁)

variable [Fintype V] [DecidableEq V]

/-- With `c₁.WellFormed` and `ReadsRands c₂`, NI transfers from the gadget composition. -/
theorem seqCircuit_isNI_of_comp (hr : ReadsRands c₂) {t : ℕ}
    (hG : IsNI ((c₂.toGadget I).comp (c₁.toGadget I)) t) :
    IsNI ((seqCircuit c₂ c₁ h).toGadget I) t :=
  isNI_of_wireMap (seqMap c₂ c₁ h) (seqRand c₂ c₁) (fun w x r => seqMap_wire I x r w)
    (seqMap_surjective hr) hG

/-- With `c₁.WellFormed` and `ReadsRands c₂`, SNI transfers from the gadget composition. -/
theorem seqCircuit_isSNI_of_comp (hr : ReadsRands c₂) {t : ℕ}
    (hG : IsSNI ((c₂.toGadget I).comp (c₁.toGadget I)) t) :
    IsSNI ((seqCircuit c₂ c₁ h).toGadget I) t :=
  isSNI_of_wireMap (seqMap c₂ c₁ h) (seqRand c₂ c₁) (fun w x r => seqMap_wire I x r w)
    (seqMap_surjective hr) (fun _ _ => rfl) hG

end Circuit

section PINI

variable {σ : Signature.{0}} {ι κ μ : Type*} {n : ℕ} {V : Type*} [Inhabited V] [Fintype V]
  [DecidableEq V] [Fintype κ] [Fintype μ]
  {c₂ : MaskedCircuit σ κ μ n n} {c₁ : MaskedCircuit σ ι κ n n} {h : c₁.WellFormed}
  (I : Interpretation σ V)

omit [Fintype κ] in
/-- With `c₁.WellFormed` and `ReadsRands c₂`, PINI transfers from the gadget composition. -/
theorem seqCircuit_isPINI_of_comp (hr : ReadsRands c₂) {t : ℕ}
    (hG : IsPINI ((c₂.toGadget I).comp (c₁.toGadget I)) t) :
    IsPINI ((seqCircuit c₂ c₁ h).toGadget I) t :=
  isPINI_of_wireMap (seqMap c₂ c₁ h) (seqRand c₂ c₁) (fun w x r => seqMap_wire I x r w)
    (seqMap_surjective hr) (fun _ _ => rfl) hG

/-- Two PINI circuits at a common order compose with independent tapes,
`c₁.WellFormed` and `ReadsRands c₂`. The intermediate family may have several sharings. -/
theorem seqCircuit_isPINI (hr : ReadsRands c₂) {t : ℕ} (h₂ : IsPINI (c₂.toGadget I) t)
    (h₁ : IsPINI (c₁.toGadget I) t) : IsPINI ((seqCircuit c₂ c₁ h).toGadget I) t :=
  seqCircuit_isPINI_of_comp I hr (h₂.comp h₁)

end PINI

end Masking.PINIConv
