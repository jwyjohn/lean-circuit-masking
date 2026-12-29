/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Certificates for two probes on three shares

Two observations can be matched by a permutation of the tape when two input
indices agree. A repeated index represents the budget for a single probe.
The output requests prescribe their own indices. A second layer can use
independent randomness and all the data available at each index of the first.
-/

@[expose] public section

namespace Masking.PINILimits.Layers

variable {X V U Y R T W : Type}

/-- A pair of observations whose values can be preserved by a permutation. -/
def Match (i j : Fin 3) (f : (Fin 3 → X) → R → V) (g : (Fin 3 → X) → R → U) : Prop :=
  ∀ x y, x i = y i → x j = y j → ∃ e : R ≃ R, ∀ r, f y (e r) = f x r ∧ g y (e r) = g x r

/-- Internal observations at one and two probes, mixed probes and output probes. -/
structure Valid (P : ((Fin 3 → X) → R → V) → Prop)
    (out : Fin 3 → (Fin 3 → X) → R → Y) : Prop where
  /-- One internal wire. -/
  one : ∀ f, P f → ∃ i, Match i i f f
  /-- Two internal wires. -/
  two : ∀ f g, P f → P g → ∃ i j, Match i j f g
  /-- An output index and an internal wire. -/
  mixed : ∀ i f, P f → ∃ j, Match i j (out i) f
  /-- Two output indices, possibly equal. -/
  outputs : ∀ i j, Match i j (out i) (out j)

variable {P : ((Fin 3 → X) → R → V) → Prop} {out : Fin 3 → (Fin 3 → X) → R → Y}
  {Q : ((Fin 3 → Y) → T → V) → Prop} {last : Fin 3 → (Fin 3 → Y) → T → V}

/-- Keep an observation of the first layer. -/
def early (f : (Fin 3 → X) → R → V) (x : Fin 3 → X) (r : R × T) : V := f x r.1

/-- Feed the values at the three indices to the second layer. -/
def late (a : Fin 3 → (Fin 3 → X) → R → Y) (f : (Fin 3 → Y) → T → V)
    (x : Fin 3 → X) (r : R × T) : V := f (fun i => a i x r.1) r.2

/-- An observation of either layer. -/
def Both (p : ((Fin 3 → X) → R → V) → Prop) (a : Fin 3 → (Fin 3 → X) → R → Y)
    (q : ((Fin 3 → Y) → T → V) → Prop) (f : (Fin 3 → X) → R × T → V) : Prop :=
  (∃ g, p g ∧ f = early g) ∨ ∃ g, q g ∧ f = late a g

private theorem forward (hp : Valid P out) {i j : Fin 3}
    {f g : (Fin 3 → Y) → T → V} (h : Match i j f g) :
    Match i j (late out f) (late out g) := by
  intro x y hi hj
  obtain ⟨e, he⟩ := hp.outputs i j x y hi hj
  choose d hd using fun r =>
    h (fun l => out l x r) (fun l => out l y (e r)) (he r).1.symm (he r).2.symm
  exact ⟨Equiv.prodShear e d, fun r => hd r.1 r.2⟩

private theorem liftEarly {i j : Fin 3} {f g : (Fin 3 → X) → R → V} (h : Match i j f g) :
    Match i j (early (T := T) f) (early g) := by
  intro x y hi hj
  obtain ⟨e, he⟩ := h x y hi hj
  exact ⟨e.prodCongr (Equiv.refl T), fun r => he r.1⟩

private theorem cross (hp : Valid P out) {i : Fin 3} {f : (Fin 3 → Y) → T → V}
    (h : Match i i f f) {g} (hg : P g) :
    ∃ j, Match i j (late out f) (early g) := by
  obtain ⟨j,hj⟩ := hp.mixed i g hg
  refine ⟨j, fun x y h₁ h₂ => ?_⟩
  obtain ⟨e,he⟩ := hj x y h₁ h₂
  choose d hd using fun r =>
    h (fun l => out l x r) (fun l => out l y (e r)) (he r).1.symm (he r).1.symm
  exact ⟨Equiv.prodShear e d, fun r => ⟨(hd r.1 r.2).1,(he r.1).2⟩⟩

/-- Compose two layers. The intermediate value at each index may be a tuple. -/
theorem Valid.comp (hp : Valid P out) (hq : Valid Q last) :
    Valid (Both P out Q) (fun i => late out (last i)) := by
  constructor
  · rintro _ (⟨f,h,rfl⟩ | ⟨f,h,rfl⟩)
    · obtain ⟨i,hi⟩ := hp.one f h
      exact ⟨i,liftEarly hi⟩
    · obtain ⟨i,hi⟩ := hq.one f h
      exact ⟨i,forward hp hi⟩
  · rintro _ _ (⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩) (⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩)
    · obtain ⟨i,j,h⟩ := hp.two f g hf hg
      exact ⟨i,j,liftEarly h⟩
    · obtain ⟨i,hi⟩ := hq.one g hg
      obtain ⟨j,hj⟩ := cross hp hi hf
      refine ⟨i,j,fun x y h₁ h₂ => ?_⟩
      obtain ⟨e,he⟩ := hj x y h₁ h₂
      exact ⟨e,fun r => (he r).symm⟩
    · obtain ⟨i,hi⟩ := hq.one f hf
      exact ⟨i,cross hp hi hg⟩
    · obtain ⟨i,j,h⟩ := hq.two f g hf hg
      exact ⟨i,j,forward hp h⟩
  · rintro i _ (⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩)
    · exact cross hp (hq.outputs i i) hf
    · obtain ⟨j,hj⟩ := hq.mixed i f hf
      exact ⟨j,forward hp hj⟩
  · exact fun i j => forward hp (hq.outputs i j)

section Gadget

variable [Fintype T] [DecidableEq W] [DecidableEq V]
  {P₀ : ((Fin 3 → V) → R → V) → Prop} {y : Fin 3 → (Fin 3 → V) → R → V}
  (G : Gadget (Fin 1) (Fin 1) 3 3 V T W) (e : R ≃ T)

/-- A wire as a function of the three shares and the chosen tape representation. -/
def value (w : W) (x : Fin 3 → V) (r : R) : V := G.wire w (fun _ => x) (e r)

omit [DecidableEq W] in
private theorem simulate {i j : Fin 3} {w v : W} (h : Match i j (value G e w) (value G e v))
    {S : Finset (Fin 3)} (hi : i ∈ S) (hj : j ∈ S) {L : Finset W}
    (hl : ∀ l ∈ L, l = w ∨ l = v) : Simulatable (G.obs L) (fun _ => S) := by
  intro x x' hx
  obtain ⟨d,hd⟩ := h (x 0) (x' 0) (hx 0 i hi) (hx 0 j hj)
  have same (a : Fin 1 → Fin 3 → V) : (fun _ : Fin 1 => a 0) = a :=
    funext fun i => congrArg a (Subsingleton.elim _ _)
  refine sameDist_of_equiv (e.symm.trans (d.trans e)) fun r => ?_
  have h' := hd (e.symm r)
  simp only [value, same, Equiv.apply_symm_apply] at h'
  funext l
  change G.wire l.val x' (e (d (e.symm r))) = G.wire l.val x r
  rcases hl l l.property with he | he
  · rw [he]
    exact h'.1
  · rw [he]
    exact h'.2

/-- Discharge the PINI definition by the four probe cases. -/
theorem Valid.isPINI (h : Valid P₀ y) (hw : ∀ w, P₀ (value G e w))
    (ho : ∀ i, value G e (G.out 0 i) = y i) : IsPINI G 2 := by
  intro L A ha
  have mem (w : W) (hw : w ∈ G.outWiresAt A) : ∃ i ∈ A, G.out 0 i = w := by
    obtain ⟨⟨l,i⟩,hi,rfl⟩ := Finset.mem_image.mp hw
    rw [Subsingleton.elim l 0]
    exact ⟨i,(Finset.mem_product.mp hi).2,rfl⟩
  have casesL : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 := by omega
  rcases casesL with hL | hL | hL
  · obtain rfl := Finset.card_eq_zero.mp hL
    refine ⟨∅, le_rfl, ?_⟩
    have casesA : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
    rcases casesA with hA | hA | hA
    · obtain rfl := Finset.card_eq_zero.mp hA
      exact fun _ _ _ => sameDist_of_equiv (Equiv.refl _) fun r => funext fun w => by
        obtain ⟨i,hi,_⟩ := mem w (by simpa using w.property)
        exact (Finset.notMem_empty i hi).elim
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hA
      have hp := h.outputs i i
      rw [← ho] at hp
      apply simulate G e hp (by simp) (by simp)
      intro w h'
      obtain ⟨j,hj,rfl⟩ := mem w (by simpa using h')
      rw [Finset.mem_singleton.mp hj]
      exact .inl rfl
    · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp hA
      have hp := h.outputs i j
      rw [← ho, ← ho] at hp
      apply simulate G e hp (by simp) (by simp)
      intro w h'
      obtain ⟨a,ha',rfl⟩ := mem w (by simpa using h')
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      exact ha'.imp (congrArg (G.out 0)) (congrArg (G.out 0))
  · obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp hL
    have casesA : A.card = 0 ∨ A.card = 1 := by omega
    rcases casesA with hA | hA
    · obtain rfl := Finset.card_eq_zero.mp hA
      obtain ⟨i,hi⟩ := h.one _ (hw w)
      refine ⟨{i}, by simp, simulate G e hi (by simp) (by simp) ?_⟩
      intro v hv
      rcases Finset.mem_union.mp hv with he | hm
      · exact .inl (Finset.mem_singleton.mp he)
      · obtain ⟨j,hj,_⟩ := mem v hm
        exact (Finset.notMem_empty j hj).elim
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hA
      obtain ⟨j,hj⟩ := h.mixed i _ (hw w)
      rw [← ho] at hj
      refine ⟨{j}, by simp, simulate G e hj (by simp) (by simp) ?_⟩
      intro v hv
      rcases Finset.mem_union.mp hv with he | hm
      · exact .inr (Finset.mem_singleton.mp he)
      · obtain ⟨a,ha',rfl⟩ := mem v hm
        rw [Finset.mem_singleton.mp ha']
        exact .inl rfl
  · obtain rfl := Finset.card_eq_zero.mp (show A.card = 0 by omega)
    obtain ⟨w,v,_,rfl⟩ := Finset.card_eq_two.mp hL
    obtain ⟨i,j,hij⟩ := h.two _ _ (hw w) (hw v)
    refine ⟨{i,j}, ?_, simulate G e hij (by simp) (by simp) ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp [← hL])
    · intro l hl
      rcases Finset.mem_union.mp hl with hm | hm
      · simpa using hm
      · obtain ⟨j,hj,_⟩ := mem l hm
        exact (Finset.notMem_empty j hj).elim

end Gadget

end Masking.PINILimits.Layers
