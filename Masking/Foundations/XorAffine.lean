/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Card

/-!
# XOR-affine functions on bit vectors

A function `f : BitVec k → BitVec m` is XOR-affine when it is an affine map over `GF(2)`.
Goubin's conversion from Boolean masking to arithmetic masking uses a function of this type.

This file gives elementary definitions that use only `^^^` (XOR).
For fixed widths the library supplies decision procedures for `IsXorLinear` and
`IsXorAffine`. The degree predicate quantifies over lists of a specified length.

## Main definitions

* `Masking.IsXorLinear f`: `f (a ⊕ b) = f a ⊕ f b`.
* `Masking.IsXorAffine f`: `f (a ⊕ b) = f a ⊕ f b ⊕ f 0`.
* `Masking.xorDefect f a b`: the value that is zero exactly when `f` is XOR-affine at `(a, b)`.
* `Masking.xorDeriv a f`: the derivative `x ↦ f (x ⊕ a) ⊕ f x`.
* `Masking.xorDerivs as f`: the iterated derivative along the directions in the list `as`.
* `Masking.HasXorDegreeLE d f`: all derivatives of order `d + 1` are zero.
  This is the usual bound `deg f ≤ d` on the algebraic degree.
-/

@[expose] public section

namespace Masking

variable {k m n : ℕ}

/-- `f` is XOR-linear: `f (a ⊕ b) = f a ⊕ f b`. -/
def IsXorLinear (f : BitVec k → BitVec m) : Prop :=
  ∀ a b, f (a ^^^ b) = f a ^^^ f b

/-- `f` is XOR-affine: `f (a ⊕ b) = f a ⊕ f b ⊕ f 0`. -/
def IsXorAffine (f : BitVec k → BitVec m) : Prop :=
  ∀ a b, f (a ^^^ b) = f a ^^^ f b ^^^ f 0

/-- The affinity defect of `f` at `(a, b)`. It is zero for all `(a, b)` exactly when `f` is
XOR-affine. -/
def xorDefect (f : BitVec k → BitVec m) (a b : BitVec k) : BitVec m :=
  f (a ^^^ b) ^^^ f a ^^^ f b ^^^ f 0

/-- The XOR-derivative of `f` in the direction `a`. -/
def xorDeriv (a : BitVec k) (f : BitVec k → BitVec m) : BitVec k → BitVec m :=
  fun x => f (x ^^^ a) ^^^ f x

/-- The iterated XOR-derivative of `f` along all directions in the list `as`. -/
def xorDerivs (as : List (BitVec k)) (f : BitVec k → BitVec m) : BitVec k → BitVec m :=
  as.foldr xorDeriv f

/-- `HasXorDegreeLE d f`: all XOR-derivatives of order `d + 1` are zero.
This is the bound `deg f ≤ d` on the algebraic degree of each output bit. -/
def HasXorDegreeLE (d : ℕ) (f : BitVec k → BitVec m) : Prop :=
  ∀ as : List (BitVec k), as.length = d + 1 → ∀ x, xorDerivs as f x = 0

instance IsXorLinear.decidable (f : BitVec k → BitVec m) : Decidable (IsXorLinear f) := by
  unfold IsXorLinear
  infer_instance

instance IsXorAffine.decidable (f : BitVec k → BitVec m) : Decidable (IsXorAffine f) := by
  unfold IsXorAffine
  infer_instance

/-! ### Characterizations -/

theorem isXorAffine_iff_xorDefect_eq_zero (f : BitVec k → BitVec m) :
    IsXorAffine f ↔ ∀ a b, xorDefect f a b = 0 := by
  simp [IsXorAffine, xorDefect, BitVec.xor_assoc, BitVec.xor_eq_zero_iff]

/-- An XOR-linear function maps zero to zero. -/
theorem IsXorLinear.map_zero {f : BitVec k → BitVec m} (hf : IsXorLinear f) : f 0 = 0 := by
  simpa using hf 0 0

theorem IsXorLinear.isXorAffine {f : BitVec k → BitVec m} (hf : IsXorLinear f) :
    IsXorAffine f := by
  intro a b
  rw [hf a b, hf.map_zero]
  simp

/-- A function is XOR-affine exactly when it is XOR-linear after the removal of its constant. -/
theorem isXorAffine_iff_isXorLinear_xor_const (f : BitVec k → BitVec m) :
    IsXorAffine f ↔ IsXorLinear (fun x => f x ^^^ f 0) := by
  have cancel (a b c : BitVec m) : a ^^^ c ^^^ (b ^^^ c) = a ^^^ b := by
    rw [show a ^^^ c ^^^ (b ^^^ c) = a ^^^ b ^^^ (c ^^^ c) by ac_rfl]
    simp
  constructor
  · intro h a b
    simp [h a b, cancel, BitVec.xor_assoc]
  · intro h a b
    apply (BitVec.xor_left_inj (f 0)).mp
    have he := h a b
    simp only [cancel] at he
    rw [he]
    simp [BitVec.xor_assoc]

/-- A function is XOR-linear exactly when it is XOR-affine and maps zero to zero. -/
theorem isXorLinear_iff_isXorAffine_and_map_zero (f : BitVec k → BitVec m) :
    IsXorLinear f ↔ IsXorAffine f ∧ f 0 = 0 := by
  refine ⟨fun h => ⟨h.isXorAffine, h.map_zero⟩, ?_⟩
  rintro ⟨h, h₀⟩ a b
  rw [h a b, h₀]
  simp

/-- A function is XOR-affine exactly when all its second derivatives are zero. -/
theorem isXorAffine_iff_second_deriv_eq_zero (f : BitVec k → BitVec m) :
    IsXorAffine f ↔ ∀ a b x, xorDeriv a (xorDeriv b f) x = 0 := by
  constructor
  · intro h a b x
    have const (y : BitVec k) : xorDeriv b f y = f b ^^^ f 0 := by
      rw [xorDeriv, h y b, BitVec.xor_comm _ (f y)]
      simp [← BitVec.xor_assoc]
    change xorDeriv b f (x ^^^ a) ^^^ xorDeriv b f x = 0
    simp [const]
  · intro h
    apply (isXorAffine_iff_xorDefect_eq_zero f).mpr
    intro a b
    simpa [xorDefect, xorDeriv, BitVec.xor_assoc] using h a b 0

/-- XOR-affine means algebraic degree at most one. -/
theorem isXorAffine_iff_hasXorDegreeLE_one (f : BitVec k → BitVec m) :
    IsXorAffine f ↔ HasXorDegreeLE 1 f := by
  rw [isXorAffine_iff_second_deriv_eq_zero]
  constructor
  · intro h as ha
    match as with
    | [a, b] => exact h a b
    | [] | [_] | _ :: _ :: _ :: _ => simp at ha
  · exact fun h a b => h [a, b] rfl

/-- Degree at most zero means that the function is constant. -/
theorem hasXorDegreeLE_zero_iff (f : BitVec k → BitVec m) :
    HasXorDegreeLE 0 f ↔ ∀ x, f x = f 0 := by
  constructor
  · intro h x
    simpa [xorDerivs, xorDeriv, BitVec.xor_eq_zero_iff] using h [x] rfl 0
  · intro h as ha x
    match as with
    | [a] => simp [xorDerivs, xorDeriv, h (x ^^^ a), h x]
    | [] | _ :: _ :: _ => simp at ha

theorem HasXorDegreeLE.mono {d e : ℕ} {f : BitVec k → BitVec m} (hf : HasXorDegreeLE d f)
    (hde : d ≤ e) : HasXorDegreeLE e f := by
  induction hde with
  | refl => exact hf
  | step _ ih =>
    intro as ha x
    cases as with
    | nil => simp at ha
    | cons a as =>
      have h := ih as (Nat.succ.inj ha)
      change xorDerivs as f (x ^^^ a) ^^^ xorDerivs as f x = 0
      simp [h]

/-- A derivative decreases the degree bound by one. -/
theorem HasXorDegreeLE.xorDeriv {d : ℕ} {f : BitVec k → BitVec m} (hf : HasXorDegreeLE (d + 1) f)
    (a : BitVec k) : HasXorDegreeLE d (xorDeriv a f) := by
  intro as ha x
  simpa [xorDerivs] using hf (as ++ [a]) (by simp [ha]) x

/-- A nonzero iterated derivative has at least twice as many periods at each step. -/
private theorem xorDerivs_periods (f : BitVec k → BitVec m) (as : List (BitVec k))
    (hne : ∃ x, xorDerivs as f x ≠ 0) :
    ∃ s : Finset (BitVec k), s.card = 2 ^ as.length ∧
      ∀ b ∈ s, ∀ x, xorDerivs as f (x ^^^ b) = xorDerivs as f x := by
  induction as with
  | nil => exact ⟨{0}, by simp, by simp⟩
  | cons a as ih =>
    let g := xorDerivs as f
    obtain ⟨x, hx⟩ := hne
    change g (x ^^^ a) ^^^ g x ≠ 0 at hx
    have hne : ∃ y, g y ≠ 0 := by
      by_contra! hz
      exact hx (by simp [hz])
    obtain ⟨s, hs, hp⟩ := ih hne
    change ∀ b ∈ s, ∀ y, g (y ^^^ b) = g y at hp
    have hd : Disjoint s (s.image (a ^^^ ·)) := by
      refine Finset.disjoint_left.mpr ?_
      intro b hb hb'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb'
      apply hx
      rw [← hp _ hb x, ← BitVec.xor_assoc x a c, hp c hc]
      simp
    refine ⟨s ∪ s.image (a ^^^ ·), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (by
        exact fun _ _ h => (BitVec.xor_right_inj a).mp h), hs,
        List.length_cons, pow_succ, Nat.mul_two]
    · intro b hb y
      change xorDeriv a g (y ^^^ b) = xorDeriv a g y
      have period (c) (hc : c ∈ s) (z) : xorDeriv a g (z ^^^ c) = xorDeriv a g z := by
        unfold xorDeriv
        rw [show z ^^^ c ^^^ a = z ^^^ a ^^^ c by ac_rfl, hp c hc, hp c hc]
      rcases Finset.mem_union.mp hb with hb | hb
      · exact period b hb y
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
        rw [← BitVec.xor_assoc, period c hc]
        simp [xorDeriv, BitVec.xor_assoc]
        exact BitVec.xor_comm _ _

/-- Each function on `k` bits has algebraic degree at most `k`. -/
theorem hasXorDegreeLE_width (f : BitVec k → BitVec m) : HasXorDegreeLE k f := by
  intro as ha x
  by_contra hx
  obtain ⟨s, hs, _⟩ := xorDerivs_periods f as ⟨x, hx⟩
  have h := s.card_le_univ
  rw [hs, ha, Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin] at h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)).not_ge h

/-! ### Algebra of the defect and of the derivative -/

theorem xorDefect_xor (f g : BitVec k → BitVec m) (a b : BitVec k) :
    xorDefect (fun x => f x ^^^ g x) a b = xorDefect f a b ^^^ xorDefect g a b := by
  simp only [xorDefect]
  ac_rfl

theorem xorDeriv_xor (a : BitVec k) (f g : BitVec k → BitVec m) (x : BitVec k) :
    xorDeriv a (fun y => f y ^^^ g y) x = xorDeriv a f x ^^^ xorDeriv a g x := by
  simp only [xorDeriv]
  ac_rfl

/-- Derivatives in two directions commute. -/
theorem xorDeriv_comm (a b : BitVec k) (f : BitVec k → BitVec m) :
    xorDeriv a (xorDeriv b f) = xorDeriv b (xorDeriv a f) := by
  funext x
  unfold xorDeriv
  rw [show x ^^^ a ^^^ b = x ^^^ b ^^^ a by ac_rfl]
  ac_rfl

/-- The derivative in the same direction two times is zero. -/
theorem xorDeriv_self (a : BitVec k) (f : BitVec k → BitVec m) (x : BitVec k) :
    xorDeriv a (xorDeriv a f) x = 0 := by
  simp only [xorDeriv, BitVec.xor_assoc x, BitVec.xor_self, BitVec.xor_zero]
  rw [BitVec.xor_comm (f x)]
  simp

/-! ### Closure properties -/

theorem isXorAffine_const (c : BitVec m) : IsXorAffine (fun _ : BitVec k => c) := by
  intro a b
  simp

theorem isXorLinear_id : IsXorLinear (fun x : BitVec k => x) := by
  exact fun _ _ => rfl

theorem isXorAffine_xor_const (c : BitVec k) : IsXorAffine (fun x : BitVec k => x ^^^ c) := by
  rw [isXorAffine_iff_isXorLinear_xor_const]
  simpa [BitVec.xor_assoc] using (isXorLinear_id (k := k))

theorem isXorAffine_not : IsXorAffine (fun x : BitVec k => ~~~x) := by
  simpa using isXorAffine_xor_const (BitVec.allOnes k)

theorem IsXorLinear.xor {f g : BitVec k → BitVec m} (hf : IsXorLinear f) (hg : IsXorLinear g) :
    IsXorLinear (fun x => f x ^^^ g x) := by
  intro a b
  simp only [hf a b, hg a b]
  ac_rfl

theorem IsXorAffine.xor {f g : BitVec k → BitVec m} (hf : IsXorAffine f) (hg : IsXorAffine g) :
    IsXorAffine (fun x => f x ^^^ g x) := by
  intro a b
  simp only [hf a b, hg a b]
  ac_rfl

theorem IsXorLinear.comp {f : BitVec m → BitVec n} {g : BitVec k → BitVec m}
    (hf : IsXorLinear f) (hg : IsXorLinear g) : IsXorLinear (f ∘ g) := by
  intro a b
  simp only [Function.comp_apply, hg a b, hf (g a) (g b)]

theorem IsXorAffine.comp {f : BitVec m → BitVec n} {g : BitVec k → BitVec m}
    (hf : IsXorAffine f) (hg : IsXorAffine g) : IsXorAffine (f ∘ g) := by
  intro a b
  simp only [Function.comp_apply, hg a b, hf (g a ^^^ g b) (g 0), hf (g a) (g b)]
  rw [BitVec.xor_assoc _ (f 0), BitVec.xor_comm (f 0)]
  simp [BitVec.xor_assoc]

/-- AND with a constant is XOR-linear. -/
theorem isXorLinear_and_const (c : BitVec k) : IsXorLinear (fun x : BitVec k => x &&& c) := by
  intro a b
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases c[i] <;> simp

/-- A left shift is XOR-linear. -/
theorem isXorLinear_shiftLeft (s : ℕ) : IsXorLinear (fun x : BitVec k => x <<< s) := by
  exact fun x y => BitVec.shiftLeft_xor_distrib x y s

/-- A logical right shift is XOR-linear. -/
theorem isXorLinear_ushiftRight (s : ℕ) : IsXorLinear (fun x : BitVec k => x >>> s) := by
  exact fun x y => BitVec.ushiftRight_xor_distrib x y s

/-- A change of the width (truncation or zero extension) is XOR-linear. -/
theorem isXorLinear_setWidth : IsXorLinear (fun x : BitVec k => x.setWidth m) := by
  exact fun _ _ => BitVec.setWidth_xor

/-- A function is XOR-affine exactly when each output bit is XOR-affine. -/
theorem isXorAffine_iff_bits (f : BitVec k → BitVec m) :
    IsXorAffine f ↔
      ∀ i, i < m → ∀ a b, (f (a ^^^ b)).getLsbD i =
        ((f a).getLsbD i ^^ (f b).getLsbD i ^^ (f 0).getLsbD i) := by
  constructor
  · intro h i _ a b
    simp only [h a b, BitVec.getLsbD_xor]
  · intro h a b
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [h i hi a b, BitVec.getLsbD_xor]

/-! ### Addition is not XOR-affine -/

/-- For a width of one or two bits, the addition of a constant is XOR-affine. -/
theorem isXorAffine_add_const_of_le_two (hk : k ≤ 2) (c : BitVec k) :
    IsXorAffine (fun x : BitVec k => x + c) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> revert c <;> decide

/-- For a width of three or more bits, the increment is not XOR-affine. -/
theorem not_isXorAffine_add_one (hk : 3 ≤ k) : ¬ IsXorAffine (fun x : BitVec k => x + 1) := by
  intro h
  have h' := congrArg (BitVec.setWidth 3) (h (BitVec.ofNat k 1) (BitVec.ofNat k 2))
  simp [BitVec.setWidth_add _ _ hk, BitVec.setWidth_ofNat_of_le hk] at h'

end Masking
