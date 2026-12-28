/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Three
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# A bound on the random words needed for a first-order A2B

Keep the random sources of the two outputs. The support bound leaves at most `g - 1`
such sources in a program with `g` gates. Redirect unused inputs to an existing share.
Replace each gate that depends on a removed source by a constant gate. This keeps the
gate indices and both outputs. Each new probe agrees with an original probe after
projection of the random tuple. The discarded coordinates give a common factor in
the sample counts.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

namespace A2BCost

variable {n g k m : ℕ}

private theorem prune (p : Program (wordSignature k) n g) (I : Finset (Fin n)) :
    ∃ q : Program (wordSignature k) n g, ∀ x y : Fin n → BitVec k,
      (∀ i ∈ I, x i = y i) → ∀ w,
      q.trace (wordInterp k) y w =
        if p.wireSupport w ⊆ I then p.trace (wordInterp k) x w
        else w.elim y (fun _ => 0) := by
  induction p with
  | empty =>
    refine ⟨.empty, fun x y he w => ?_⟩
    cases w with
    | input i =>
      by_cases hi : i ∈ I
      · simp [hi, he i hi]
      · simp [hi]
    | gate j => exact j.elim0
  | @gate g p l ih =>
    obtain ⟨q, hq⟩ := ih
    let line : Line (wordSignature k) n g :=
      if l.inputSupport p.wireSupport ⊆ I then l else ⟨.const 0, Fin.elim0⟩
    refine ⟨q.gate line, fun x y he w => ?_⟩
    induction w using Wire.lastCases with
    | castSucc w =>
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc,
        Program.wireSupport_gate_castSucc, hq x y he]
      cases w <;> rfl
    | last =>
      rw [Program.wireSupport_gate_last]
      change (q.gate line).eval _ _ (Fin.last g) =
        if l.inputSupport p.wireSupport ⊆ I then (p.gate l).eval _ _ (Fin.last g) else 0
      rw [Program.eval_gate_last, Program.eval_gate_last]
      by_cases hl : l.inputSupport p.wireSupport ⊆ I
      · rw [ite_eq_left hl, show line = l by simp [line, hl]]
        unfold Line.eval
        apply congrArg (wordInterp k l.op)
        funext j
        have hj : p.wireSupport (l.wires j) ⊆ I :=
          fun _ hi => hl (Line.mem_inputSupport.mpr ⟨j, hi⟩)
        exact (hq x y he (l.wires j)).trans (ite_eq_left hj)
      · rw [ite_eq_right hl, show line = ⟨.const 0, Fin.elim0⟩ by simp [line, hl]]
        rfl

private def project {R : Finset (Fin m)} (e : R ≃ Fin R.card)
    (ρ : Fin m → BitVec k) (i : Fin R.card) := ρ (e.symm i).val

private theorem project_dist {R : Finset (Fin m)} (e : R ≃ Fin R.card)
    {X : Type} [Fintype X] [Nonempty X] (f : X × (Fin R.card → BitVec k) → BitVec k) :
    SameDist (fun p : X × (Fin m → BitVec k) => f (p.1, project e p.2)) f := by
  let unused := {i : Fin m // i ∉ R} → BitVec k
  let split := (Equiv.piEquivPiSubtypeProd (· ∈ R) (fun _ => BitVec k)).trans
    ((e.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl unused))
  let d := ((Equiv.refl X).prodCongr split).trans (Equiv.prodAssoc _ _ _).symm
  exact (sameDist_comp_equiv d (fun p => f p.1)).trans (sameDist_fst f)

private theorem secure_project {c d : A2BCircuit k} (R : Finset (Fin c.randCount))
    (e : R ≃ Fin R.card) (hr : d.randCount = R.card)
    (hs : IsSecureA2B c)
    (hw : ∀ w, ∃ v, ∀ x ρ, (d.toGadget (wordInterp k)).wire w x
        (fun i => project e ρ (i.cast hr)) = (c.toGadget (wordInterp k)).wire v x ρ) :
    IsProbingSecure (d.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 := by
  apply isProbingSecure_one_of_wire
  intro w a b
  obtain ⟨v, hv⟩ := hw w
  let enc := addEncoding 2 (BitVec k)
  let X (s : Fin 1 → BitVec k) := (i : Fin 1) → enc.Sharing (s i)
  have xn (s : Fin 1 → BitVec k) : Nonempty (X s) :=
    ⟨fun i => ⟨![s i, 0], by simp [enc, addEncoding, Fin.sum_univ_two]⟩⟩
  let f (s : Fin 1 → BitVec k) (p : X s × (Fin d.randCount → BitVec k)) :=
    (d.toGadget (wordInterp k)).wire w (fun i => (p.1 i).1) p.2
  let g (s : Fin 1 → BitVec k) (p : X s × (Fin c.randCount → BitVec k)) :=
    (c.toGadget (wordInterp k)).wire v (fun i => (p.1 i).1) p.2
  have link (s : Fin 1 → BitVec k) : SameDist (g s) (f s) := by
    have := xn s
    let ren := (Equiv.refl (X s)).prodCongr
      ((finCongr hr).symm.arrowCongr (Equiv.refl (BitVec k)))
    have hh := (project_dist e (f s ∘ ren)).trans (sameDist_comp_equiv ren (f s))
    have eq : g s = fun p => (f s ∘ ren) (p.1, project e p.2) := by
      funext p
      exact (hv _ _).symm
    rw [eq]
    exact hh
  have ha := xn a
  have hb := xn b
  have hg : SameDist (g a) (g b) :=
    (hs.2.2 {v} (by simp) a b).comp (fun f => f ⟨v, Finset.mem_singleton_self _⟩)
  exact (link a).symm.trans (hg.trans (link b))

private theorem reduce {c : A2BCircuit k} (hc : IsSecureA2B c)
    (R : Finset (Fin c.randCount)) (i₀ : Fin c.inputCount) (h₀ : c.src i₀ = .inl (0, 0))
    (hout : ∀ j w, c.out 0 j = some w → ∀ i ∈ c.program.wireSupport w,
      ∀ a, c.src i = .inr a → a ∈ R) :
    ∃ d : A2BCircuit k, IsSecureA2B d ∧ d.size = c.size ∧ d.randCount = R.card := by
  let e : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let I := Finset.univ.filter fun i => ∀ a, c.src i = .inr a → a ∈ R
  obtain ⟨q, hq⟩ := prune c.program I
  let src (i : Fin c.inputCount) : (Fin 1 × Fin 2) ⊕ Fin R.card :=
    match c.src i with
    | .inl p => .inl p
    | .inr a => if h : a ∈ R then .inr (e ⟨a, h⟩) else .inl (0, 0)
  let d : A2BCircuit k := ⟨c.inputCount, R.card, c.size, q, src, c.out⟩
  have agree (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin c.randCount → BitVec k)
      (i) (hi : i ∈ I) : c.inputVec x ρ i = d.inputVec x (project e ρ) i := by
    simp only [MaskedCircuit.inputVec, d, src]
    cases h : c.src i with
    | inl => rfl
    | inr a =>
      have ha := (Finset.mem_filter.mp hi).2 a h
      simp [ha, project]
  have run (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin c.randCount → BitVec k)
      (w : Wire c.inputCount c.size) :
      (d.toGadget (wordInterp k)).wire (some w) x (project e ρ) =
        if c.program.wireSupport w ⊆ I then (c.toGadget (wordInterp k)).wire (some w) x ρ
        else w.elim (d.inputVec x (project e ρ)) (fun _ => 0) :=
    hq _ _ (agree x ρ) w
  refine ⟨d, ⟨hc.1, ?_, secure_project R e rfl hc ?_⟩, rfl, rfl⟩
  · intro x σ j
    rw [Subsingleton.elim j 0]
    change Fin R.card → BitVec k at σ
    let ρ (a : Fin c.randCount) := if h : a ∈ R then σ (e ⟨a, h⟩) else 0
    have he : project e ρ = σ := by
      funext i
      simp [project, ρ, (e.symm i).property]
    have heq : (d.toGadget (wordInterp k)).output x σ 0 =
        (c.toGadget (wordInterp k)).output x ρ 0 := by
      funext l
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hc.1 0 l)
      have hw' : c.program.wireSupport w ⊆ I :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout l w hw i hi⟩
      change (d.toGadget (wordInterp k)).wire (c.out 0 l) x σ =
        (c.toGadget (wordInterp k)).wire (c.out 0 l) x ρ
      rw [hw, ← he, run, ite_eq_left hw']
    rw [heq]
    exact hc.2.1 x ρ 0
  · intro w
    change Option (Wire c.inputCount c.size) at w
    cases w with
    | none => exact ⟨none, fun _ _ => rfl⟩
    | some w =>
      by_cases hw : c.program.wireSupport w ⊆ I
      · exact ⟨some w, fun x ρ => (run x ρ w).trans (ite_eq_left hw)⟩
      cases w with
      | gate j => exact ⟨none, fun x ρ => (run x ρ (.gate j)).trans (ite_eq_right hw)⟩
      | input i =>
        have hi : i ∉ I := by simpa using hw
        have hsrc : src i = .inl (0, 0) := by
          unfold src
          cases h : c.src i with
          | inl => simp [I, h] at hi
          | inr a =>
            have ha : a ∉ R := by simpa [I, h] using hi
            simp [ha]
        refine ⟨some (.input i₀), fun x ρ => ?_⟩
        exact (MaskedCircuit.toGadget_wire_input_share d _ x _ i _ hsrc).trans
          (MaskedCircuit.toGadget_wire_input_share c _ x ρ i₀ _ h₀).symm

end A2BCost

open A2BCost

/-- A secure A2B on words of at least two bits can use at most `g - 1` random words
without increasing its gate count `g`. The new circuit keeps the same number of gates. -/
theorem IsSecureA2B.reduce_randomness {k : ℕ} (hk : 2 ≤ k) {c : A2BCircuit k}
    (hc : IsSecureA2B c) :
    ∃ d : A2BCircuit k, IsSecureA2B d ∧ d.size = c.size ∧ d.randCount ≤ c.size - 1 := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hc.1 0 0)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hc.1 0 1)
  let S := (c.program.wireSupport w).image c.src ∪ (c.program.wireSupport v).image c.src
  let R := Finset.univ.filter fun a => Sum.inr a ∈ S
  obtain ⟨bound, shares⟩ := output_sources hk hc hw hv
  change S.card ≤ c.size + 1 at bound
  have h₀ : ∃ i, c.src i = .inl (0, 0) := by
    rcases Finset.mem_union.mp (shares 0) with h | h <;>
      obtain ⟨i, _, e⟩ := Finset.mem_image.mp h <;> exact ⟨i, e⟩
  obtain ⟨i, hi⟩ := h₀
  have out (j) (u) (e : c.out 0 j = some u) (l) (hl : l ∈ c.program.wireSupport u)
      (a) (ha : c.src l = .inr a) : a ∈ R := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    fin_cases j
    · have eq : w = u := Option.some.inj (hw.symm.trans e)
      subst u
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, hl, ha⟩)
    · have eq : v = u := Option.some.inj (hv.symm.trans e)
      subst u
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, ha⟩)
  obtain ⟨d, hd, sz, hr⟩ := reduce hc R i hi out
  let f : Fin c.randCount → (Fin 1 × Fin 2) ⊕ Fin c.randCount := Sum.inr
  have hin : insert (.inl (0, 0)) (insert (.inl (0, 1)) (R.image f)) ⊆ S := by
    refine Finset.insert_subset (shares 0) (Finset.insert_subset (shares 1) ?_)
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp ha).2
  have hcard := Finset.card_le_card hin
  rw [Finset.card_insert_of_notMem (by simp [f]), Finset.card_insert_of_notMem (by simp [f]),
    Finset.card_image_of_injective _ (show Function.Injective f from Sum.inr_injective)] at hcard
  exact ⟨d, hd, sz, by omega⟩

end Masking
