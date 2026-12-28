/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.Refresh4.Rigidity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Functions of the masks for words of two bits

This file is the combinatorial part of the proof that three random words of two bits are not
sufficient for a 3-SNI refresh of four shares with masks that a circuit computes before it reads the
shares (`Masking.not_isSNI_of_precomputesMasks`).

The four masks have the XOR zero, and each three masks are independent and uniform. With three random
words of two bits, the first three masks `u 0`, `u 1`, `u 2` determine the random words. Thus each
word that a circuit computes from the random words is a function `F` of a point `u`.

## Main definitions

* `Masking.WidthTwo.component c u`: six words of two bits. The components 0 to 3 are the four masks. The
  components 4 and 5 use all masks. Let `M` be the multiplication by an element of order 3 in the
  field with four elements. The components 4 and 5 are `M (M (u 0)) ⊕ M (u 1) ⊕ u 2` and
  `M (u 0) ⊕ M (M (u 1)) ⊕ u 2`.
* `Masking.WidthTwo.Shiftable F`: the condition that 3-strong non-interference gives for a word `F`. One
  probe on `F` together with two output shares needs at most one input share.

## Main statement

* `Masking.WidthTwo.Shiftable.exists_component`: a word with this condition is a function of one
  component.

## The proof

The proof uses the 64 characters of the group of the points. A character is a sign
`u ↦ (-1) ^ (b · u)`.

1. Let `f` be the sign of a bit of `F`. The condition gives that the coefficient of `f` is zero for
   each character that is the product of a nonzero character of one mask and a nonzero character of a
   different mask. There are 45 such characters. The other characters are the 18 nonzero characters of
   the six components, and zero.
2. The condition gives also that the coefficients are not zero for the characters of at most one of the
   four masks. Thus `64 * f` is a constant plus a sum of three functions: one function of one mask and
   one function of each of the components 4 and 5.
3. Each three components are independent. The sum has only the values `64` and `-64`. Thus at most
   one of the three functions is not constant.
4. This holds for each bit of `F`, and for the XOR of two bits. Thus all bits use the same
   component.
-/

@[expose] public section

namespace Masking

namespace WidthTwo

open Finset

/-- The first three masks. -/
abbrev Point := Fin 3 → BitVec 2

/-- The multiplication by an element of order 3 in the field with four elements. -/
def twist (v : BitVec 2) : BitVec 2 := (v <<< 1) ^^^ ((v ^^^ (v <<< 1)) >>> 1)

/-- The six components of a point. The components 0 to 3 are the four masks. -/
def component (c : Fin 6) (u : Point) : BitVec 2 :=
  match c with
  | 0 => u 0
  | 1 => u 1
  | 2 => u 2
  | 3 => u 0 ^^^ u 1 ^^^ u 2
  | 4 => twist (twist (u 0)) ^^^ twist (u 1) ^^^ u 2
  | 5 => twist (u 0) ^^^ twist (twist (u 1)) ^^^ u 2

/-- The mask of the output share `i`. -/
def mask (i : Fin 4) (u : Point) : BitVec 2 := component (Fin.castAdd 2 i) u

/-- The condition that 3-strong non-interference gives for a word that does not use the shares.
For each two masks `i` and `j` there is a share `s` with this property: each change `D` of the shares
other than `s` has a permutation of the points that keeps `F` and that changes the masks `i` and `j`
by `D i` and `D j`. -/
def Shiftable {Ω : Type*} (F : Point → Ω) : Prop :=
  ∀ i j : Fin 4, ∃ s : Fin 4, ∀ D : Fin 4 → BitVec 2, D s = 0 → ∃ e : Point ≃ Point, ∀ u,
    F (e u) = F u ∧ mask i (e u) = mask i u ^^^ D i ∧ mask j (e u) = mask j u ^^^ D j

/-! ### Linear algebra -/

private theorem twist_xor : ∀ v w : BitVec 2, twist (v ^^^ w) = twist v ^^^ twist w := by
  decide

theorem component_xor (c : Fin 6) (u v : Point) :
    component c (fun i => u i ^^^ v i) = component c u ^^^ component c v := by
  match c with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => simp only [component]; ac_rfl
  | 4 => simp only [component, twist_xor]; ac_rfl
  | 5 => simp only [component, twist_xor]; ac_rfl

/-- A component can have an arbitrary value while two other components are zero. -/
theorem exists_component_eq : ∀ j a b : Fin 6, j ≠ a → j ≠ b → ∀ d : BitVec 2,
    ∃ u : Point, component j u = d ∧ component a u = 0 ∧ component b u = 0 := by
  decide +kernel

/-- **Each three components are independent.** A component can have an arbitrary value without a
change of two other components. -/
theorem exists_point {j a b : Fin 6} (ha : j ≠ a) (hb : j ≠ b) (u v : Point) :
    ∃ w, component j w = component j u ∧ component a w = component a v ∧
      component b w = component b v := by
  obtain ⟨z, h1, h2, h3⟩ := exists_component_eq j a b ha hb (component j v ^^^ component j u)
  refine ⟨fun i => v i ^^^ z i, ?_, ?_, ?_⟩
  · rw [component_xor, h1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rw [component_xor, h2]
    exact BitVec.xor_zero
  · rw [component_xor, h3]
    exact BitVec.xor_zero

/-- The scalar product of two words of two bits. -/
private def dotWord (p v : BitVec 2) : Bool :=
  (p.getLsbD 0 && v.getLsbD 0) ^^ (p.getLsbD 1 && v.getLsbD 1)

/-- The scalar product of two points. -/
private def dot (b u : Point) : Bool :=
  dotWord (b 0) (u 0) ^^ dotWord (b 1) (u 1) ^^ dotWord (b 2) (u 2)

private theorem dotWord_xor_right : ∀ p v w, dotWord p (v ^^^ w) = (dotWord p v ^^ dotWord p w) := by
  decide

private theorem dotWord_xor_left : ∀ p q v, dotWord (p ^^^ q) v = (dotWord p v ^^ dotWord q v) := by
  decide

private theorem dotWord_zero : ∀ v, dotWord 0 v = false := by decide

private theorem exists_dotWord : ∀ p : BitVec 2, p ≠ 0 → ∃ d, dotWord p d = true := by decide

private theorem xor_shuffle : ∀ a a' b b' c c' : Bool,
    ((a ^^ a') ^^ (b ^^ b') ^^ (c ^^ c')) = ((a ^^ b ^^ c) ^^ (a' ^^ b' ^^ c')) := by
  decide

private theorem dot_xor_right (b u v : Point) :
    dot b (fun i => u i ^^^ v i) = (dot b u ^^ dot b v) := by
  simp only [dot, dotWord_xor_right]
  exact xor_shuffle _ _ _ _ _ _

private theorem dot_xor_left (b b' u : Point) :
    dot (fun i => b i ^^^ b' i) u = (dot b u ^^ dot b' u) := by
  simp only [dot, dotWord_xor_left]
  exact xor_shuffle _ _ _ _ _ _

/-- The point whose character is the character `p` of the component `c`. -/
private def dual (c : Fin 6) (p : BitVec 2) : Point :=
  match c with
  | 0 => ![p, 0, 0]
  | 1 => ![0, p, 0]
  | 2 => ![0, 0, p]
  | 3 => ![p, p, p]
  | 4 => ![twist (twist p), twist p, p]
  | 5 => ![twist p, twist (twist p), p]

private theorem dot_dual : ∀ c p u, dot (dual c p) u = dotWord p (component c u) := by
  decide +kernel

private theorem dual_zero : ∀ c, dual c 0 = fun _ => 0 := by decide +kernel

private theorem dual_ne_zero : ∀ c p, p ≠ 0 → dual c p ≠ fun _ => 0 := by decide +kernel

private theorem dual_injective : ∀ c p c' p', p ≠ 0 → p' ≠ 0 → dual c p = dual c' p' →
    c = c' ∧ p = p' := by
  decide +kernel

/-- The product of a character of the mask `i` and a character of the mask `j`. -/
private def mixed (i j : Fin 4) (p q : BitVec 2) : Point :=
  fun l => dual (Fin.castAdd 2 i) p l ^^^ dual (Fin.castAdd 2 j) q l

/-- Each point is zero, or a character of one component, or a product of two different masks. -/
private theorem classification : ∀ b : Point, b = (fun _ => 0) ∨
    (∃ c p, p ≠ 0 ∧ dual c p = b) ∨
    ∃ i j, i ≠ j ∧ ∃ p q, p ≠ 0 ∧ q ≠ 0 ∧ b = mixed i j p q := by
  decide +kernel

/-! ### The coefficients -/

open Rigidity (sg sg_xor sg_not sg_inj)

private theorem sum_character : ∀ w : Point,
    ∑ b, sg (dot b w) = if w = (fun _ => 0) then 64 else 0 := by
  decide +kernel

/-- The coefficient of a function for the character of the point `b`. -/
private def coef (f : Point → ℤ) (b : Point) : ℤ := ∑ u, f u * sg (dot b u)

private theorem inversion (f : Point → ℤ) (v : Point) :
    64 * f v = ∑ b, coef f b * sg (dot b v) := by
  have e : ∀ u, (fun i => u i ^^^ v i) = (fun _ => (0 : BitVec 2)) ↔ u = v := fun u =>
    ⟨fun h => funext fun i => BitVec.xor_eq_zero_iff.mp (congrFun h i),
      fun h => funext fun i => BitVec.xor_eq_zero_iff.mpr (congrFun h i)⟩
  calc 64 * f v = ∑ u, f u * ∑ b, sg (dot b fun i => u i ^^^ v i) := by
        simp only [sum_character, e, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        exact mul_comm _ _
    _ = ∑ b, coef f b * sg (dot b v) := by
        simp only [coef, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => ?_
        rw [dot_xor_right, sg_xor, mul_assoc]

variable {f : Point → ℤ}

private theorem coef_eq_zero {b : Point} (e : Point ≃ Point)
    (he : ∀ u, f (e u) = f u ∧ dot b (e u) = !dot b u) : coef f b = 0 := by
  have h : coef f b = -coef f b := by
    conv_lhs => rw [coef, ← Equiv.sum_comp e]
    rw [coef, ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [(he u).1, (he u).2, sg_not, mul_neg]
  omega

/-- The condition removes the characters of the mask `i`, or the characters of the mask `j`. -/
private theorem coef_mixed (hf : Shiftable f) {i j : Fin 4} (hij : i ≠ j) :
    (∀ p q, p ≠ 0 → coef f (mixed i j p q) = 0) ∨ (∀ p q, q ≠ 0 → coef f (mixed i j p q) = 0) := by
  obtain ⟨s, hs⟩ := hf i j
  have value : ∀ p q u, dot (mixed i j p q) u =
      (dotWord p (mask i u) ^^ dotWord q (mask j u)) := by
    intro p q u
    refine (dot_xor_left (dual (Fin.castAdd 2 i) p) (dual (Fin.castAdd 2 j) q) u).trans ?_
    rw [dot_dual, dot_dual]
    rfl
  by_cases hsi : s = i
  · right
    intro p q hq
    obtain ⟨d, hd⟩ := exists_dotWord q hq
    obtain ⟨e, he⟩ := hs (Function.update (fun _ => 0) j d) (by simp [hsi, hij])
    refine coef_eq_zero e fun u => ⟨(he u).1, ?_⟩
    rw [value, value, (he u).2.1, (he u).2.2, Function.update_self, Function.update_of_ne hij,
      dotWord_xor_right, dotWord_xor_right, hd, show dotWord p (0 : BitVec 2) = false by
        revert p; decide]
    cases dotWord p (mask i u) <;> cases dotWord q (mask j u) <;> rfl
  · left
    intro p q hp
    obtain ⟨d, hd⟩ := exists_dotWord p hp
    obtain ⟨e, he⟩ := hs (Function.update (fun _ => 0) i d) (by simp [hsi])
    refine coef_eq_zero e fun u => ⟨(he u).1, ?_⟩
    rw [value, value, (he u).2.1, (he u).2.2, Function.update_self,
      Function.update_of_ne (Ne.symm hij), dotWord_xor_right, dotWord_xor_right, hd,
      show dotWord q (0 : BitVec 2) = false by revert q; decide]
    cases dotWord p (mask i u) <;> cases dotWord q (mask j u) <;> rfl

/-- The characters of at most one mask have a coefficient that is not zero. -/
private theorem exists_mask (hf : Shiftable f) :
    ∃ i₀ : Fin 4, ∀ i, i ≠ i₀ → ∀ p, p ≠ 0 → coef f (dual (Fin.castAdd 2 i) p) = 0 := by
  by_cases h : ∀ i : Fin 4, ∀ p, p ≠ 0 → coef f (dual (Fin.castAdd 2 i) p) = 0
  · exact ⟨0, fun i _ => h i⟩
  · push Not at h
    obtain ⟨i₀, p₀, hp₀, h₀⟩ := h
    refine ⟨i₀, fun i hi p hp => ?_⟩
    have left : ∀ p, mixed i₀ i p 0 = dual (Fin.castAdd 2 i₀) p := fun p => funext fun l => by
      rw [mixed, dual_zero]
      exact BitVec.xor_zero
    have right : ∀ q, mixed i₀ i 0 q = dual (Fin.castAdd 2 i) q := fun q => funext fun l => by
      rw [mixed, dual_zero]
      exact BitVec.zero_xor
    rcases coef_mixed hf (Ne.symm hi) with h | h
    · exact absurd (left p₀ ▸ h p₀ 0 hp₀) h₀
    · exact right p ▸ h 0 p hp

/-- The part of the function that uses the component `c`. -/
private def part (f : Point → ℤ) (c : Fin 6) (x : BitVec 2) : ℤ :=
  ∑ p ∈ univ.erase 0, coef f (dual c p) * sg (dotWord p x)

/-- A function with the condition is a constant plus a sum of functions of the components. -/
private theorem expansion (hf : Shiftable f) (v : Point) :
    64 * f v = coef f (fun _ => 0) + ∑ c, part f c (component c v) := by
  classical
  let I : Finset (Fin 6 × BitVec 2) := univ ×ˢ univ.erase 0
  have inj : Set.InjOn (fun a : Fin 6 × BitVec 2 => dual a.1 a.2) I := by
    intro a ha b hb e
    have ha := (mem_erase.mp (mem_product.mp ha).2).1
    have hb := (mem_erase.mp (mem_product.mp hb).2).1
    exact Prod.ext_iff.mpr (dual_injective _ _ _ _ ha hb e)
  have hzero : (fun _ => 0) ∉ I.image fun a => dual a.1 a.2 := by
    intro h
    obtain ⟨a, ha, e⟩ := mem_image.mp h
    exact dual_ne_zero _ _ (mem_erase.mp (mem_product.mp ha).2).1 e
  rw [inversion, ← sum_subset (subset_univ (insert (fun _ => 0) (I.image fun a => dual a.1 a.2)))
    (fun b _ hb => ?_), sum_insert hzero, sum_image inj, sum_product]
  · congr 1
    · have : dot (fun _ => 0) v = false := by
        change (dotWord 0 (v 0) ^^ dotWord 0 (v 1) ^^ dotWord 0 (v 2)) = false
        rw [dotWord_zero, dotWord_zero, dotWord_zero]
        rfl
      rw [this]
      exact mul_one _
    · refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => ?_
      rw [dot_dual]
  · rw [mem_insert, not_or] at hb
    rcases classification b with h | ⟨c, p, hp, h⟩ | ⟨i, j, hij, p, q, hp, hq, rfl⟩
    · exact absurd h hb.1
    · exact absurd (mem_image.mpr ⟨(c, p), mem_product.mpr ⟨mem_univ c,
        mem_erase.mpr ⟨hp, mem_univ p⟩⟩, h⟩) hb.2
    · rcases coef_mixed hf hij with h | h
      · rw [h p q hp, zero_mul]
      · rw [h p q hq, zero_mul]

/-- A sum of three functions of independent words that has only the values `64` and `-64` uses at
most one of the three words. -/
private theorem two_const {A B : BitVec 2 → ℤ} {k : ℤ}
    (h : ∀ x y, k + A x + B y = 64 ∨ k + A x + B y = -64) :
    (∀ x x', A x = A x') ∨ ∀ y y', B y = B y' := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨x, x', hx⟩, y, y', hy⟩ := hne
  have h1 := h x y
  have h2 := h x' y
  have h3 := h x y'
  have h4 := h x' y'
  omega

/-- A bit with the condition is a function of one component. -/
private theorem exists_component_bit {g : Point → Bool} (hg : Shiftable g) :
    ∃ c, ∀ u v, component c u = component c v → g u = g v := by
  let f : Point → ℤ := fun u => sg (g u)
  have hf : Shiftable f := fun i j => by
    obtain ⟨s, hs⟩ := hg i j
    refine ⟨s, fun D hD => ?_⟩
    obtain ⟨e, he⟩ := hs D hD
    exact ⟨e, fun u => ⟨congrArg sg (he u).1, (he u).2⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_mask hf
  let c₀ : Fin 6 := Fin.castAdd 2 i₀
  have h04 : c₀ ≠ 4 := fun h => by
    have := congrArg Fin.val h
    simp [c₀] at this
    omega
  have h05 : c₀ ≠ 5 := fun h => by
    have := congrArg Fin.val h
    simp [c₀] at this
    omega
  let k := coef f fun _ => 0
  have sum : ∀ v, 64 * f v = k + part f c₀ (component c₀ v) + part f 4 (component 4 v) +
      part f 5 (component 5 v) := by
    intro v
    have split : ∀ G : Fin 6 → ℤ, ∑ c, G c = (∑ i : Fin 4, G (Fin.castAdd 2 i)) + (G 4 + G 5) := by
      intro G
      rw [Fin.sum_univ_six, Fin.sum_univ_four]
      exact add_assoc _ _ _
    have zero : ∀ i, i ≠ i₀ → part f (Fin.castAdd 2 i) (component (Fin.castAdd 2 i) v) = 0 :=
      fun i hi => sum_eq_zero fun p hp => by rw [hi₀ i hi p (mem_erase.mp hp).1, zero_mul]
    rw [expansion hf v, split, sum_eq_single i₀ (fun i _ hi => zero i hi)
      (fun h => absurd (mem_univ _) h)]
    change k + (part f c₀ _ + (part f 4 _ + part f 5 _)) = _
    ring
  have sign : ∀ v, 64 * f v = 64 ∨ 64 * f v = -64 := fun v => by
    change 64 * sg (g v) = 64 ∨ 64 * sg (g v) = -64
    cases g v
    · exact .inl rfl
    · exact .inr rfl
  have values : ∀ x y z, k + part f c₀ x + part f 4 y + part f 5 z = 64 ∨
      k + part f c₀ x + part f 4 y + part f 5 z = -64 := by
    intro x y z
    obtain ⟨u1, a1, a2, a3⟩ := exists_component_eq c₀ 4 5 h04 h05 x
    obtain ⟨u2, b1, b2, b3⟩ := exists_component_eq 4 c₀ 5 (Ne.symm h04) (by decide) y
    obtain ⟨u3, d1, d2, d3⟩ := exists_component_eq 5 c₀ 4 (Ne.symm h05) (by decide) z
    have z1 : ∀ a : BitVec 2, a ^^^ 0 = a := fun a => BitVec.xor_zero
    have z2 : ∀ a : BitVec 2, 0 ^^^ a = a := fun a => BitVec.zero_xor
    have h := sum fun i => (u1 i ^^^ u2 i) ^^^ u3 i
    rw [component_xor c₀ (fun i => u1 i ^^^ u2 i), component_xor 4 (fun i => u1 i ^^^ u2 i),
      component_xor 5 (fun i => u1 i ^^^ u2 i), component_xor c₀ u1, component_xor 4 u1,
      component_xor 5 u1, a1, a2, a3, b1, b2, b3, d1, d2, d3] at h
    simp only [z1, z2] at h
    rw [← h]
    exact sign _
  have finish : ∀ u v, 64 * f u = 64 * f v → g u = g v := fun u v h =>
    sg_inj.mp (by change f u = f v; omega)
  -- At most one of the three functions is not constant.
  have ab := two_const (k := k + part f 5 0) (A := part f c₀) (B := part f 4) fun x y => by
    have := values x y 0
    omega
  have ac := two_const (k := k + part f 4 0) (A := part f c₀) (B := part f 5) fun x z => by
    have := values x 0 z
    omega
  have bc := two_const (k := k + part f c₀ 0) (A := part f 4) (B := part f 5) fun y z => by
    have := values 0 y z
    omega
  by_cases ha : ∀ x x', part f c₀ x = part f c₀ x'
  · by_cases hb : ∀ x x', part f 4 x = part f 4 x'
    · refine ⟨5, fun u v h => finish u v ?_⟩
      rw [sum, sum, h, ha _ (component c₀ v), hb _ (component 4 v)]
    · refine ⟨4, fun u v h => finish u v ?_⟩
      rw [sum, sum, h, ha _ (component c₀ v), bc.resolve_left hb _ (component 5 v)]
  · refine ⟨c₀, fun u v h => finish u v ?_⟩
    rw [sum, sum, h, ab.resolve_left ha _ (component 4 v), ac.resolve_left ha _ (component 5 v)]

/-- **A word with the condition is a function of one component.** -/
theorem Shiftable.exists_component {Ω : Type*} {F : Point → Ω} (hF : Shiftable F) :
    ∃ c, ∀ u v, component c u = component c v → F u = F v := by
  classical
  have bit : ∀ φ : Ω → Bool, ∃ c, ∀ u v, component c u = component c v → φ (F u) = φ (F v) := by
    intro φ
    refine exists_component_bit (g := fun u => φ (F u)) fun i j => ?_
    obtain ⟨s, hs⟩ := hF i j
    refine ⟨s, fun D hD => ?_⟩
    obtain ⟨e, he⟩ := hs D hD
    exact ⟨e, fun u => ⟨congrArg φ (he u).1, (he u).2⟩⟩
  by_contra hall
  push Not at hall
  -- A bit `φ₀` that is not constant uses the component `c₀`.
  obtain ⟨u₀, v₀, -, h₀⟩ := hall 0
  let φ₀ : Ω → Bool := fun w => decide (w = F u₀)
  have n₀ : φ₀ (F u₀) ≠ φ₀ (F v₀) := by simp [φ₀, Ne.symm h₀]
  obtain ⟨c₀, hc₀⟩ := bit φ₀
  -- A second bit `φ₁` uses a different component `c₁`.
  obtain ⟨u₁, v₁, e₁, h₁⟩ := hall c₀
  let φ₁ : Ω → Bool := fun w => decide (w = F u₁)
  have n₁ : φ₁ (F u₁) ≠ φ₁ (F v₁) := by simp [φ₁, Ne.symm h₁]
  obtain ⟨c₁, hc₁⟩ := bit φ₁
  have hne : c₁ ≠ c₀ := by
    rintro rfl
    exact n₁ (hc₁ _ _ e₁)
  -- The XOR of the two bits uses one component only.
  obtain ⟨c₂, hc₂⟩ := bit fun w => φ₀ w ^^ φ₁ w
  by_cases h : c₂ = c₀
  · obtain ⟨w, w1, w2, w3⟩ := exists_point hne (fun e => hne (e.trans h)) u₁ v₁
    have a := hc₀ _ _ w2
    have b := hc₂ _ _ w3
    rw [a] at b
    exact n₁ ((hc₁ _ _ w1).symm.trans (Bool.xor_right_inj.mp b))
  · obtain ⟨w, w1, w2, w3⟩ := exists_point (Ne.symm hne) (Ne.symm h) u₀ v₀
    have a := hc₁ _ _ w2
    have b := hc₂ _ _ w3
    rw [a] at b
    exact n₀ ((hc₀ _ _ w1).symm.trans (Bool.xor_left_inj.mp b))

end WidthTwo

end Masking
