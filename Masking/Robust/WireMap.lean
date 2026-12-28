/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Robust.Composition

/-!
# Wire maps from a composition to a flat circuit

The composition `G₂.comp G₁` has separate wires for the outputs of `G₁` and the inputs of `G₂`. A
flat circuit has one wire for the two. This file connects the two forms with a map of the wires.

## Main definitions

* `Masking.Embeds p isReg p' isReg' inp γ`: the gates of the program `p` are gates of the program
  `p'`. The map `γ` gives the gates, and the map `inp` gives a wire of `p'` for each input of `p`.
* `Masking.SubCircuit c₂ c inp γ ρ`: the circuit `c₂` is a part of the circuit `c`.
* `Masking.WireMap G ext G' ext' φ f e`: the map `φ` from the wires of `G` to the wires of `G'`
  keeps the values and the extended probes.

## Main statements

* `Masking.Embeds.trace_eq` and `Masking.Embeds.glitchWire_eq`: an embedding of a program keeps the
  values and the glitch cones.
* `Masking.WireMap.circuit`, `Masking.WireMap.wiring`, `Masking.WireMap.par`,
  `Masking.WireMap.comp`: the construction of a wire map for a composition, one gadget after the
  other.
* `Masking.WireMap.isRobustPINI` and `Masking.WireMap.implements`: a wire map gives robust PINI and
  correctness of the flat circuit from the same statements on the composition.

## Method

The condition `Masking.Embeds` compares the gates only. It does not compare the values. Thus the
check for a concrete circuit has one step for each gate.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Embeddings of programs -/

section Program

variable {σ : Signature.{0}} {n g n' g' : ℕ}

/-- The map of the wires for a map `inp` of the inputs and a map `γ` of the gates. -/
def embed (inp : Fin n → Wire n' g') (γ : Fin g → Fin g') : Wire n g → Wire n' g' :=
  Wire.elim inp fun j => .gate (γ j)

/-- The gates of the program `p` are gates of the program `p'`: gate `γ j` of `p'` is gate `j` of
`p` after the map `embed inp γ` of the wires, and it is a register if and only if gate `j` is a
register. -/
structure Embeds (p : Program σ n g) (isReg : Fin g → Bool) (p' : Program σ n' g')
    (isReg' : Fin g' → Bool) (inp : Fin n → Wire n' g') (γ : Fin g → Fin g') : Prop where
  /-- The operation and the input wires of each gate. -/
  line : ∀ j, p'.lines (γ j) = (p.lines j).mapWires (embed inp γ)
  /-- The registers. -/
  reg : ∀ j, isReg' (γ j) = isReg j

/-- A form of the condition `Embeds.line` that has a decision procedure. -/
theorem Embeds.of_check {p : Program σ n g} {isReg : Fin g → Bool} {p' : Program σ n' g'}
    {isReg' : Fin g' → Bool} {inp : Fin n → Wire n' g'} {γ : Fin g → Fin g'}
    (h : ∀ j, (p'.lines (γ j)).op = (p.lines j).op ∧
      List.ofFn (p'.lines (γ j)).wires = List.ofFn fun i => embed inp γ ((p.lines j).wires i))
    (hr : ∀ j, isReg' (γ j) = isReg j) : Embeds p isReg p' isReg' inp γ := by
  refine ⟨fun j => ?_, hr⟩
  have key (l l' : Line σ n' g') (ho : l.op = l'.op)
      (hw : List.ofFn l.wires = List.ofFn l'.wires) : l = l' := by
    obtain ⟨op, wires⟩ := l
    obtain ⟨op', wires'⟩ := l'
    obtain rfl : op = op' := ho
    obtain rfl : wires = wires' := List.ofFn_injective hw
    rfl
  exact key _ _ (h j).1 (h j).2

/-- The map of the wires for a program without its last gate. -/
theorem embed_castSucc (inp : Fin n → Wire n' g') (γ : Fin (g + 1) → Fin g') (w : Wire n g) :
    embed inp γ w.castSucc = embed inp (fun j => γ j.castSucc) w := by
  cases w <;> rfl

/-- An embedding of a program gives an embedding of the program without its last gate. -/
theorem Embeds.init {p : Program σ n g} {line : Line σ n g} {isReg : Fin (g + 1) → Bool}
    {p' : Program σ n' g'} {isReg' : Fin g' → Bool} {inp : Fin n → Wire n' g'}
    {γ : Fin (g + 1) → Fin g'} (h : Embeds (p.gate line) isReg p' isReg' inp γ) :
    Embeds p (fun j => isReg j.castSucc) p' isReg' inp fun j => γ j.castSucc := by
  refine ⟨fun j => ?_, fun j => h.reg j.castSucc⟩
  rw [h.line, Program.lines_gate_castSucc]
  refine congrArg (Line.mk (p.lines j).op) (funext fun i => ?_)
  change embed inp γ (Wire.Renaming.castSucc.apply ((p.lines j).wires i)) = _
  rw [Wire.Renaming.castSucc_apply]
  exact embed_castSucc inp γ _

/-- The last gate of an embedded program. -/
theorem Embeds.last {p : Program σ n g} {line : Line σ n g} {isReg : Fin (g + 1) → Bool}
    {p' : Program σ n' g'} {isReg' : Fin g' → Bool} {inp : Fin n → Wire n' g'}
    {γ : Fin (g + 1) → Fin g'} (h : Embeds (p.gate line) isReg p' isReg' inp γ) :
    p'.lines (γ (Fin.last g)) = line.mapWires (embed inp fun j => γ j.castSucc) := by
  rw [h.line, Program.lines_gate_last]
  refine congrArg (Line.mk line.op) (funext fun i => ?_)
  change embed inp γ (Wire.Renaming.castSucc.apply (line.wires i)) = _
  rw [Wire.Renaming.castSucc_apply]
  exact embed_castSucc inp γ _

/-- An embedding keeps the values. The inputs of `p` have the values of their wires in `p'`. -/
theorem Embeds.trace_eq {V : Type*} {p : Program σ n g} {isReg : Fin g → Bool}
    {p' : Program σ n' g'} {isReg' : Fin g' → Bool} {inp : Fin n → Wire n' g'}
    {γ : Fin g → Fin g'} (h : Embeds p isReg p' isReg' inp γ) (I : Interpretation σ V)
    (y : Fin n' → V) (w : Wire n g) :
    p'.trace I y (embed inp γ w) = p.trace I (fun a => p'.trace I y (inp a)) w := by
  induction p with
  | empty =>
    cases w with
    | input a => rfl
    | gate j => exact j.elim0
  | gate p line ih =>
    have old := ih h.init
    cases w with
    | input a => rfl
    | gate j =>
      induction j using Fin.lastCases with
      | cast j =>
        rw [← Wire.castSucc_gate, embed_castSucc, Program.trace_gate_castSucc]
        exact old _
      | last =>
        change p'.eval I y (γ (Fin.last _)) = (p.gate line).eval I _ (Fin.last _)
        rw [Program.eval_gate_last, ← Program.lines_eval, h.last]
        exact Line.eval_mapWires _ _ _ _ _ _ _ old

/-- An embedding keeps the glitch cones. The cone of a wire in `p'` is the cone in `p`, where the
cone of the related wire in `p'` replaces each input of `p`. -/
theorem Embeds.glitchWire_eq {p : Program σ n g} {isReg : Fin g → Bool} {p' : Program σ n' g'}
    {isReg' : Fin g' → Bool} {inp : Fin n → Wire n' g'} {γ : Fin g → Fin g'}
    (h : Embeds p isReg p' isReg' inp γ) (w : Wire n g) :
    glitchWire p' isReg' (embed inp γ w) = (glitchWire p isReg w).biUnion
      (Wire.elim (fun a => glitchWire p' isReg' (inp a)) fun j => {.gate (γ j)}) := by
  induction p with
  | empty =>
    cases w with
    | input a => exact Finset.singleton_biUnion.symm
    | gate j => exact j.elim0
  | gate p line ih =>
    have old (w : Wire n _) : glitchWire p' isReg' (embed inp (fun j => γ j.castSucc) w) =
        (glitchWire (p.gate line) isReg w.castSucc).biUnion
          (Wire.elim (fun a => glitchWire p' isReg' (inp a)) fun j => {.gate (γ j)}) := by
      rw [ih h.init, glitchWire_castSucc, Finset.image_biUnion]
      refine Finset.biUnion_congr rfl fun v _ => ?_
      cases v <;> rfl
    cases w with
    | input a => exact Finset.singleton_biUnion.symm
    | gate j =>
      induction j using Fin.lastCases with
      | cast j =>
        rw [← Wire.castSucc_gate, embed_castSucc]
        exact old _
      | last =>
        change glitchCone p' isReg' (γ (Fin.last _)) = (glitchCone _ isReg (Fin.last _)).biUnion _
        by_cases hr : isReg (Fin.last _) = true
        · rw [glitchCone_of_isReg _ _ _ ((h.reg _).trans hr), glitchCone_of_isReg _ _ _ hr,
            Finset.singleton_biUnion]
          rfl
        · have hr : isReg (Fin.last _) = false := by simpa using hr
          rw [glitchCone_of_not_isReg _ _ _ ((h.reg _).trans hr), h.last, glitchCone_last,
            ite_eq_right (by simp [hr]), Finset.biUnion_biUnion]
          refine Finset.biUnion_congr rfl fun i _ => ?_
          rw [← glitchWire_castSucc p line isReg]
          exact old _

end Program

/-! ### Parts of a circuit -/

/-- The circuit `c₂` is a part of the circuit `c`. The map `inp` gives a wire of `c` for each input
of `c₂`, and the map `γ` gives the gates. The map `ρ` gives the random value of `c` for each random
value of `c₂`. The condition says nothing about the inputs of `c₂` that carry a share. -/
structure SubCircuit {σ : Signature.{0}} {κ μ ι ν : Type*} {nM nO nI nQ : ℕ}
    (c₂ : RegisterCircuit σ κ μ nM nO) (c : RegisterCircuit σ ι ν nI nQ)
    (inp : Fin c₂.inputCount → Wire c.inputCount c.size) (γ : Fin c₂.size → Fin c.size)
    (ρ : Fin c₂.randCount → Fin c.randCount) : Prop where
  /-- The gates of `c₂` are gates of `c`. -/
  embeds : Embeds c₂.program c₂.isReg c.program c.isReg inp γ
  /-- The random inputs of `c₂` are random inputs of `c`. -/
  rand : ∀ a q, c₂.src a = .inr q → ∃ a', inp a = .input a' ∧ c.src a' = .inr (ρ q)

/-! ### Wire maps -/

/-- The map `φ` from the wires of `G` to the wires of `G'` keeps the values and the extended probes.
The map `f` gives the input of `G'` for each input of `G`. The map `e` gives the random value of `G`
for each random value of `G'`. -/
structure WireMap {ι ι' κ κ' V R R' W W' : Type*} {nI nO nO' : ℕ} [DecidableEq W']
    (G : Gadget ι κ nI nO V R W) (ext : W → Finset W) (G' : Gadget ι' κ' nI nO' V R' W')
    (ext' : W' → Finset W') (φ : W → W') (f : ι → ι') (e : R' → R) : Prop where
  /-- The values. -/
  wire : ∀ w x r, G'.wire (φ w) x r = G.wire w (fun i => x (f i)) (e r)
  /-- The extended probes. -/
  ext_eq : ∀ w, ext' (φ w) = (ext w).image φ

namespace WireMap

section Build

variable {σ : Signature.{0}} {ι ι' ι₁ ι₂ κ κ₁ κ₂ κ' μ ν V R R₁ R₂ W W₁ W₂ : Type*}
variable {nI nM nO nQ : ℕ} [Inhabited V] {I : Interpretation σ V}
variable {c : RegisterCircuit σ ι' ν nI nQ}

/-- The wire map for one part `c₁` of the circuit `c`. The share inputs of `c₁` are share inputs of
`c`. -/
theorem circuit {c₁ : RegisterCircuit σ ι κ nI nO}
    {inp : Fin c₁.inputCount → Wire c.inputCount c.size} {γ : Fin c₁.size → Fin c.size}
    {ρ : Fin c₁.randCount → Fin c.randCount} (h : SubCircuit c₁ c inp γ ρ) {f : ι → ι'}
    (hin : ∀ a i j, c₁.src a = .inl (i, j) → ∃ a', inp a = .input a' ∧ c.src a' = .inl (f i, j)) :
    WireMap (c₁.toGadget I) c₁.glitchExt (c.toGadget I) c.glitchExt (Option.map (embed inp γ)) f
      (fun r q => r (ρ q)) := by
  constructor
  · rintro (_ | w) x r
    · rfl
    · refine (h.embeds.trace_eq I (c.inputVec x r) w).trans
        (congrArg (fun y => c₁.program.trace I y w) (funext fun a => ?_))
      cases hs : c₁.src a with
      | inl p =>
        obtain ⟨a', ha, hc⟩ := hin a p.1 p.2 hs
        rw [ha]
        exact (c.toGadget_wire_input_share I x r a' (f p.1, p.2) hc).trans
          (c₁.toGadget_wire_input_share I (fun i => x (f i)) (fun q => r (ρ q)) a p hs).symm
      | inr q =>
        obtain ⟨a', ha, hc⟩ := h.rand a q hs
        rw [ha]
        exact (c.toGadget_wire_input_rand I x r a' (ρ q) hc).trans
          (c₁.toGadget_wire_input_rand I (fun i => x (f i)) (fun q => r (ρ q)) a q hs).symm
  · rintro (_ | w)
    · rfl
    · change (glitchWire _ _ (embed inp γ w)).image some = _
      rw [h.embeds.glitchWire_eq, RegisterCircuit.glitchExt, Finset.image_image,
        Finset.biUnion_image, ← Finset.biUnion_singleton]
      refine Finset.biUnion_congr rfl fun v _ => ?_
      cases v with
      | gate j => rfl
      | input a =>
        have hi : ∃ a', inp a = .input a' := by
          cases hs : c₁.src a with
          | inl p => exact (hin a p.1 p.2 hs).imp fun _ => And.left
          | inr q => exact (h.rand a q hs).imp fun _ => And.left
        obtain ⟨a', ha⟩ := hi
        change (glitchWire _ _ (inp a)).image some = {some (inp a)}
        rw [ha]
        rfl

/-- The wire map for input sharings of the circuit `c` that go to a later gadget with no gate. -/
theorem wiring {a : ι × Fin nI → Fin c.inputCount} {f : ι → ι'}
    (h : ∀ i j, c.src (a (i, j)) = .inl (f i, j)) :
    WireMap (Gadget.wiring ι nI V) (fun w => {w}) (c.toGadget I) c.glitchExt
      (fun w => some (.input (a w))) f (fun _ => ()) :=
  ⟨fun w x r => c.toGadget_wire_input_share I x r (a w) (f w.1, w.2) (h w.1 w.2), fun _ => rfl⟩

omit [Inhabited V] in
/-- The wire map for a parallel composition. -/
theorem par [DecidableEq W] [DecidableEq W₁] [DecidableEq W₂] {G₁ : Gadget ι₁ κ₁ nI nO V R₁ W₁}
    {ext₁ : W₁ → Finset W₁} {G₂ : Gadget ι₂ κ₂ nI nO V R₂ W₂} {ext₂ : W₂ → Finset W₂}
    {G : Gadget ι' κ' nI nQ V R W} {ext : W → Finset W} {φ₁ : W₁ → W} {φ₂ : W₂ → W}
    {f₁ : ι₁ → ι'} {f₂ : ι₂ → ι'} {e₁ : R → R₁} {e₂ : R → R₂}
    (h₁ : WireMap G₁ ext₁ G ext φ₁ f₁ e₁) (h₂ : WireMap G₂ ext₂ G ext φ₂ f₂ e₂) :
    WireMap (G₁.par G₂) (parExt ext₁ ext₂) G ext (Sum.elim φ₁ φ₂) (Sum.elim f₁ f₂)
      (fun r => (e₁ r, e₂ r)) := by
  constructor
  · rintro (w | w) x r
    · exact h₁.wire w x r
    · exact h₂.wire w x r
  · rintro (w | w)
    · change ext (φ₁ w) = ((ext₁ w).image .inl).image (Sum.elim φ₁ φ₂)
      rw [Finset.image_image, h₁.ext_eq]
      rfl
    · change ext (φ₂ w) = ((ext₂ w).image .inr).image (Sum.elim φ₁ φ₂)
      rw [Finset.image_image, h₂.ext_eq]
      rfl

/-- The wire map for a sequential composition. The first gadget `G₁` has a wire map to the circuit
`c`. The circuit `c₂` is a part of `c`. The condition `hin` says that each share input of `c₂` is
the wire of the related output share of `G₁`. The map `sel` selects the output sharings of `G₁`. -/
theorem comp [DecidableEq W₁] {G₁ : Gadget ι κ nI nM V R₁ W₁} {ext₁ : W₁ → Finset W₁}
    {φ₁ : W₁ → Option (Wire c.inputCount c.size)} {f : ι → ι'} {e₁ : (Fin c.randCount → V) → R₁}
    (h₁ : WireMap G₁ ext₁ (c.toGadget I) c.glitchExt φ₁ f e₁) {c₂ : RegisterCircuit σ κ' μ nM nO}
    {inp : Fin c₂.inputCount → Wire c.inputCount c.size} {γ : Fin c₂.size → Fin c.size}
    {ρ : Fin c₂.randCount → Fin c.randCount} (h₂ : SubCircuit c₂ c inp γ ρ) (sel : κ' → κ)
    (hin : ∀ a k j, c₂.src a = .inl (k, j) → φ₁ (G₁.out (sel k) j) = some (inp a)) :
    WireMap (((c₂.toGadget I).mapInputs sel).comp G₁)
      (compExt G₁ ext₁ c₂.glitchExt fun w => (c₂.inputSrc w).map (Prod.map sel id))
      (c.toGadget I) c.glitchExt (Sum.elim φ₁ (Option.map (embed inp γ))) f
      (fun r => (e₁ r, fun q => r (ρ q))) := by
  constructor
  · rintro (w | (_ | w)) x r
    · exact h₁.wire w x r
    · rfl
    · refine (h₂.embeds.trace_eq I (c.inputVec x r) w).trans
        (congrArg (fun y => c₂.program.trace I y w) (funext fun a => ?_))
      let z : κ' → Fin nM → V := fun k => G₁.output (fun i => x (f i)) (e₁ r) (sel k)
      cases hs : c₂.src a with
      | inl p =>
        have hw := h₁.wire (G₁.out (sel p.1) p.2) x r
        rw [hin a p.1 p.2 hs] at hw
        exact hw.trans (c₂.toGadget_wire_input_share I z (fun q => r (ρ q)) a p hs).symm
      | inr q =>
        obtain ⟨a', ha, hc⟩ := h₂.rand a q hs
        rw [ha]
        exact (c.toGadget_wire_input_rand I x r a' (ρ q) hc).trans
          (c₂.toGadget_wire_input_rand I z (fun q => r (ρ q)) a q hs).symm
  · rintro (w | (_ | w))
    · change c.glitchExt (φ₁ w) = ((ext₁ w).image .inl).image (Sum.elim φ₁ _)
      rw [Finset.image_image, h₁.ext_eq]
      rfl
    · rfl
    · change (glitchWire _ _ (embed inp γ w)).image some =
        (((glitchWire _ _ w).image some).biUnion _).image _
      rw [h₂.embeds.glitchWire_eq, Finset.biUnion_image, Finset.image_biUnion,
        Finset.biUnion_image]
      refine Finset.biUnion_congr rfl fun v _ => ?_
      cases v with
      | gate j => rfl
      | input a =>
        cases hs : c₂.src a with
        | inl p =>
          have hp : (c₂.inputSrc (some (.input a))).map (Prod.map sel id) =
              some (sel p.1, p.2) := by
            rw [RegisterCircuit.inputSrc, hs]
            rfl
          simp only [hp]
          rw [Finset.image_image]
          have hw := h₁.ext_eq (G₁.out (sel p.1) p.2)
          rw [hin a p.1 p.2 hs] at hw
          exact hw
        | inr q =>
          have hp : (c₂.inputSrc (some (.input a))).map (Prod.map sel id) = none := by
            simp [RegisterCircuit.inputSrc, hs]
          simp only [hp]
          obtain ⟨a', ha, _⟩ := h₂.rand a q hs
          change (glitchWire _ _ (inp a)).image some = {some (inp a)}
          rw [ha]
          rfl

end Build

/-! ### The transfer of the statements -/

section Transfer

variable {ι ι' κ V R R' W W' : Type*} {nI nO n : ℕ} [DecidableEq W']

/-- A wire map keeps the simulations. The map `e` of the random values must be a bijection. -/
theorem simulatable [Fintype R] [Fintype R'] [DecidableEq V] [DecidableEq W]
    {G : Gadget ι κ nI nO V R W} {ext : W → Finset W} {G' : Gadget ι' κ nI nO V R' W'}
    {ext' : W' → Finset W'} {φ : W → W'} {f : ι → ι'} {e : R' → R}
    (h : WireMap G ext G' ext' φ f e) (he : Function.Bijective e) {P : Finset W}
    {S : ι → Finset (Fin nI)} {S' : ι' → Finset (Fin nI)} (hS : ∀ i, S i ⊆ S' (f i))
    (hs : Simulatable (G.obs (P.biUnion ext)) S) :
    Simulatable (G'.obs ((P.image φ).biUnion ext')) S' := by
  intro x x' hx
  obtain ⟨E, hE⟩ := (hs (fun i => x (f i)) (fun i => x' (f i))
    fun i j hj => hx (f i) j (hS i hj)).exists_equiv
  let e' := Equiv.ofBijective e he
  refine sameDist_of_equiv ((e'.trans E).trans e'.symm) fun r => funext fun v => ?_
  obtain ⟨w', hw', hv⟩ := Finset.mem_biUnion.mp v.2
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
  rw [h.ext_eq] at hv
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hv
  change G'.wire v.1 x' _ = G'.wire v.1 x r
  rw [← huv, h.wire, h.wire]
  have hr : e (((e'.trans E).trans e'.symm) r) = E (e r) := e'.apply_symm_apply _
  rw [hr]
  exact congrFun (hE (e r)) ⟨u, Finset.mem_biUnion.mpr ⟨w, hw, hu⟩⟩

/-- A wire map gives robust PINI of the second gadget from robust PINI of the first gadget. The map
`φ` must reach each wire, and it must keep the outputs. -/
theorem isRobustPINI [Fintype R] [Fintype R'] [DecidableEq V] [DecidableEq W] [Fintype κ]
    {G : Gadget ι κ n n V R W} {ext : W → Finset W} {G' : Gadget ι' κ n n V R' W'}
    {ext' : W' → Finset W'} {φ : W → W'} {f : ι → ι'} {e : R' → R}
    (h : WireMap G ext G' ext' φ f e) (he : Function.Bijective e) (hφ : Function.Surjective φ)
    (hout : ∀ k j, G'.out k j = φ (G.out k j)) {t : ℕ} (hG : IsRobustPINI G ext t) :
    IsRobustPINI G' ext' t := by
  intro P A hP
  obtain ⟨ψ, hψ⟩ := hφ.hasRightInverse
  have hc : (P.image ψ).card ≤ P.card := Finset.card_image_le
  obtain ⟨B, hB, hs⟩ := hG (P.image ψ) A ((Nat.add_le_add_right hc _).trans hP)
  refine ⟨B, hB.trans hc, ?_⟩
  have hi : (P.image ψ ∪ G.outWiresAt A).image φ = P ∪ G'.outWiresAt A := by
    rw [Finset.image_union, Finset.image_image, hψ.comp_eq_id, Finset.image_id]
    refine congrArg (P ∪ ·) ?_
    unfold Gadget.outWiresAt Gadget.outWires
    rw [Finset.image_image]
    exact Finset.image_congr fun p _ => (hout p.1 p.2).symm
  rw [← hi]
  exact h.simulatable he (S' := fun _ => A ∪ B) (fun _ => Finset.Subset.refl _) hs

/-- A wire map gives the correctness of the second gadget from the correctness of the first
gadget. -/
theorem implements {G : Gadget ι κ nI nO V R W} {ext : W → Finset W}
    {G' : Gadget ι' κ nI nO V R' W'} {ext' : W' → Finset W'} {φ : W → W'} {f : ι → ι'}
    {e : R' → R} (h : WireMap G ext G' ext' φ f e) (hout : ∀ k j, G'.out k j = φ (G.out k j))
    {encIn : Encoding nI V} {encOut : Encoding nO V} {F : (ι → V) → κ → V}
    (hG : Implements G encIn encOut F) :
    Implements G' encIn encOut fun s => F fun i => s (f i) := by
  intro x r k
  refine Eq.trans (congrArg encOut.decode (funext fun j => ?_)) (hG (fun i => x (f i)) (e r) k)
  change G'.wire (G'.out k j) x r = G.wire (G.out k j) _ _
  rw [hout, h.wire]

end Transfer

end WireMap

end Masking
