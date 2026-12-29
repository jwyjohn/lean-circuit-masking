/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Four
import Masking.Explore.PINILimits.Condition

/-!
# Output positions and random sources of PINI conversions

The first check concerns arbitrary share counts. The second checks the
source count used to reduce the search for two-share conversions.
-/

namespace MaskingTest.Review.P1b

open Masking Masking.PINILimits Cslib.Circuits

variable {n k : ℕ}

/-- At positive width each output position needs a different program wire.
The input decoder must determine each missing share. -/
theorem output_positions (hk : 1 ≤ k)
    {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n}
    {D E : Encoding n (BitVec k)} (hd : MixedPINI.FixesShare D)
    (hc : Implements (c.toGadget (wordInterp k)) D E (fun s => s))
    (hp : IsPINI (c.toGadget (wordInterp k)) (n - 1)) :
    c.WellFormed ∧ Function.Injective (c.out 0) := by
  let G := c.toGadget (wordInterp k)
  have vary (i : Fin n) :
      ∃ x y r s, G.output x r 0 i ≠ G.output y s 0 i ∧
        ∀ j, j ≠ i → G.output x r 0 j = G.output y s 0 j := by
    let x : Fin 1 → Fin n → BitVec k := fun _ _ => 0
    let y : Fin 1 → Fin n → BitVec k := fun _ => Function.update (x 0) i 1
    let A := Finset.univ.erase i
    have ha (j : Fin n) (hj : j ≠ i) : y 0 j = x 0 j := Function.update_of_ne hj _ _
    obtain ⟨e,he⟩ := (simulatable_outputs_of_isPINI hp A (by simp [A]) x y (by
      intro l j hj
      rw [Subsingleton.elim l 0]
      exact (ha j (Finset.ne_of_mem_erase hj)).symm)).exists_equiv
    have same (j : Fin n) (hj : j ≠ i) : G.output y (e 0) 0 j = G.output x 0 0 j :=
      congrFun (he 0) (0,⟨j, Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩)
    refine ⟨x,y,0,e 0,?_,fun j hj => (same j hj).symm⟩
    intro hi
    have h : G.output y (e 0) 0 = G.output x 0 0 := by
      funext j
      exact if hj : j = i then hj.symm ▸ hi.symm else same j hj
    have hxy := hd i _ _ ((hc y (e 0) 0).symm.trans
      ((congrArg E.decode h).trans (hc x 0 0))) ha
    exact one_ne_zero_bitVec hk (by simpa [y,x] using congrFun hxy i)
  constructor
  · intro l i
    rw [Subsingleton.elim l 0]
    obtain ⟨x,y,r,s,hi,_⟩ := vary i
    cases h : c.out 0 i with
    | some => rfl
    | none =>
      change G.wire (c.out 0 i) x r ≠ G.wire (c.out 0 i) y s at hi
      rw [h] at hi
      exact (hi rfl).elim
  · intro i j he
    by_contra h
    obtain ⟨x,y,r,s,hi,hs⟩ := vary i
    apply hi
    change G.wire (c.out 0 i) x r = G.wire (c.out 0 i) y s
    rw [he]
    exact hs j (Ne.symm h)

private theorem varies (hk : 2 ≤ k) {R : Type} [Fintype R] [Nonempty R]
    {f : R → Fin 1 → BitVec k} (h : EvenInvariant f) :
    ∃ r s, f r 0 ≠ f s 0 := by
  obtain ⟨r⟩ := ‹Nonempty R›
  let v := fun i => f r i + (1 + 1)
  have hc := h (f r) v (fun i => by simp [v,par_add])
  have hz : count f (f r) ≠ 0 := fun he => (count_eq_zero_iff _ _).mp he r rfl
  rw [hc, Ne, count_eq_zero_iff] at hz
  push Not at hz
  obtain ⟨s,hs⟩ := hz
  refine ⟨s,r,?_⟩
  rw [hs]
  exact fun he => word_two_ne_zero hk (add_left_cancel (he.trans (add_zero _).symm))

/-- Both output cones contain a common random source. Together they
include both input shares and at most one fewer random source than gates. -/
theorem source_bound (hk : 2 ≤ k) {c : A2BCircuit k} {D E : Encoding 2 (BitVec k)}
    (dir : (D = xorEncoding 2 k ∧ E = addEncoding 2 (BitVec k)) ∨
      (D = addEncoding 2 (BitVec k) ∧ E = xorEncoding 2 k))
    (hc : Implements (c.toGadget (wordInterp k)) D E (fun s => s))
    (hp : IsPINI (c.toGadget (wordInterp k)) 1) :
    ∃ w v, c.out 0 0 = some w ∧ c.out 0 1 = some v ∧
      let A := (c.program.wireSupport w).image c.src
      let B := (c.program.wireSupport v).image c.src
      (A.toRight ∩ B.toRight).Nonempty ∧ (A ∪ B).toLeft = Finset.univ ∧
        (A ∪ B).toRight.card ≤ c.size - 1 := by
  let G := c.toGadget (wordInterp k)
  have specs : MixedPINI.FixesShare D ∧ MixedPINI.FixesShare E ∧
      EvenInvariant (fun r (i : Fin 1) => G.output 0 r 0 i.succ) := by
    rcases dir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨MixedPINI.xorEncoding_fixesShare _ _, MixedPINI.addEncoding_fixesShare _ _,
        evenInvariant_outputs_b2a hc hp 0⟩
    · exact ⟨MixedPINI.addEncoding_fixesShare _ _, MixedPINI.xorEncoding_fixesShare _ _,
        evenInvariant_outputs_a2b hc hp 0⟩
  obtain ⟨hd,he,hinv⟩ := specs
  have wf := (output_positions (by omega) hd hc hp).1
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (wf 0 0)
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (wf 0 1)
  let A := (c.program.wireSupport w).image c.src
  let B := (c.program.wireSupport v).image c.src
  have shared : (A.toRight ∩ B.toRight).Nonempty := by
    obtain ⟨r,s,hrs⟩ := varies hk hinv
    by_contra hn
    let u := fun a : Fin c.randCount => if a ∈ A.toRight then r a else s a
    have h₀ : G.output 0 u 0 0 = G.output 0 r 0 0 := by
      change G.wire (c.out 0 0) 0 u = G.wire (c.out 0 0) 0 r
      rw [hw]
      apply c.program.trace_congr
      intro i hi
      unfold MaskedCircuit.inputVec
      cases e : c.src i with
      | inl => rfl
      | inr a => exact ite_eq_left (Finset.mem_toRight.mpr (Finset.mem_image.mpr ⟨i,hi,e⟩))
    have h₁ : G.output 0 u 0 1 = G.output 0 s 0 1 := by
      change G.wire (c.out 0 1) 0 u = G.wire (c.out 0 1) 0 s
      rw [hv]
      apply c.program.trace_congr
      intro i hi
      unfold MaskedCircuit.inputVec
      cases e : c.src i with
      | inl => rfl
      | inr a =>
        have hb : a ∈ B.toRight := Finset.mem_toRight.mpr (Finset.mem_image.mpr ⟨i,hi,e⟩)
        exact ite_eq_right (fun ha => hn ⟨a,Finset.mem_inter.mpr ⟨ha,hb⟩⟩)
    have eq := he 1 _ _ ((hc 0 u 0).trans (hc 0 r 0).symm) (by
      intro i hi
      rw [show i = 0 by omega]
      exact h₀)
    exact hrs ((congrFun eq 1).symm.trans h₁)
  have shares : (A ∪ B).toLeft = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨l,j⟩
    rw [Subsingleton.elim l 0, Finset.mem_toLeft]
    by_contra hn
    let y : Fin 1 → Fin 2 → BitVec k := fun _ => Function.update 0 j 1
    have same (i) (hi : c.src i ∈ A ∪ B) : c.inputVec y 0 i = c.inputVec 0 0 i := by
      unfold MaskedCircuit.inputVec
      cases e : c.src i with
      | inr => rfl
      | inl p =>
        obtain ⟨a,b⟩ := p
        have hbj : b ≠ j := by
          rintro rfl
          rw [e,Subsingleton.elim a 0] at hi
          exact hn hi
        exact Function.update_of_ne hbj _ _
    have eq : G.output y 0 0 = G.output 0 0 0 := by
      funext i
      change G.wire (c.out 0 i) y 0 = G.wire (c.out 0 i) 0 0
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
      · rw [hw]
        exact c.program.trace_congr _ _ _ _ fun a ha =>
          same a (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
      · rw [hv]
        exact c.program.trace_congr _ _ _ _ fun a ha =>
          same a (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
    have hx := hd j _ _ ((hc y 0 0).symm.trans
      ((congrArg E.decode eq).trans (hc 0 0 0))) (fun i hi => Function.update_of_ne hi _ _)
    exact one_ne_zero_bitVec (by omega : 1 ≤ k) (by simpa [y] using congrFun hx j)
  refine ⟨w,v,hw,hv,shared,shares,?_⟩
  obtain ⟨a,ha⟩ := shared
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp ha
  have cap : (A ∪ B).card ≤ c.size + 1 := A2BCost.card_union_support_le c.program c.src
    w v (.inr a) (Finset.mem_toRight.mp ha) (Finset.mem_toRight.mp hb)
  rw [← Finset.card_toLeft_add_card_toRight, shares] at cap
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at cap
  change (A ∪ B).toRight.card ≤ _
  omega

end MaskingTest.Review.P1b
