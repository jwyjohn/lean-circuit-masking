/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum

/-!
# XOR-affine functions on bit vectors

A function `f : BitVec k → BitVec m` is XOR-affine when it is an affine map over `GF(2)`.
Goubin's conversion from Boolean masking to arithmetic masking uses a function of this type.

This file gives elementary definitions that use only `^^^` (XOR).
The definitions are decidable for a fixed width.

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
  sorry

/-- An XOR-linear function maps zero to zero. -/
theorem IsXorLinear.map_zero {f : BitVec k → BitVec m} (hf : IsXorLinear f) : f 0 = 0 := by
  sorry

theorem IsXorLinear.isXorAffine {f : BitVec k → BitVec m} (hf : IsXorLinear f) :
    IsXorAffine f := by
  sorry

/-- A function is XOR-affine exactly when it is XOR-linear after the removal of its constant. -/
theorem isXorAffine_iff_isXorLinear_xor_const (f : BitVec k → BitVec m) :
    IsXorAffine f ↔ IsXorLinear (fun x => f x ^^^ f 0) := by
  sorry

/-- A function is XOR-linear exactly when it is XOR-affine and maps zero to zero. -/
theorem isXorLinear_iff_isXorAffine_and_map_zero (f : BitVec k → BitVec m) :
    IsXorLinear f ↔ IsXorAffine f ∧ f 0 = 0 := by
  sorry

/-- A function is XOR-affine exactly when all its second derivatives are zero. -/
theorem isXorAffine_iff_second_deriv_eq_zero (f : BitVec k → BitVec m) :
    IsXorAffine f ↔ ∀ a b x, xorDeriv a (xorDeriv b f) x = 0 := by
  sorry

/-- XOR-affine means algebraic degree at most one. -/
theorem isXorAffine_iff_hasXorDegreeLE_one (f : BitVec k → BitVec m) :
    IsXorAffine f ↔ HasXorDegreeLE 1 f := by
  sorry

/-- Degree at most zero means that the function is constant. -/
theorem hasXorDegreeLE_zero_iff (f : BitVec k → BitVec m) :
    HasXorDegreeLE 0 f ↔ ∀ x, f x = f 0 := by
  sorry

theorem HasXorDegreeLE.mono {d e : ℕ} {f : BitVec k → BitVec m} (hf : HasXorDegreeLE d f)
    (hde : d ≤ e) : HasXorDegreeLE e f := by
  sorry

/-- A derivative decreases the degree bound by one. -/
theorem HasXorDegreeLE.xorDeriv {d : ℕ} {f : BitVec k → BitVec m} (hf : HasXorDegreeLE (d + 1) f)
    (a : BitVec k) : HasXorDegreeLE d (xorDeriv a f) := by
  sorry

/-- Each function on `k` bits has algebraic degree at most `k`. -/
theorem hasXorDegreeLE_width (f : BitVec k → BitVec m) : HasXorDegreeLE k f := by
  sorry

/-! ### Algebra of the defect and of the derivative -/

theorem xorDefect_xor (f g : BitVec k → BitVec m) (a b : BitVec k) :
    xorDefect (fun x => f x ^^^ g x) a b = xorDefect f a b ^^^ xorDefect g a b := by
  sorry

theorem xorDeriv_xor (a : BitVec k) (f g : BitVec k → BitVec m) (x : BitVec k) :
    xorDeriv a (fun y => f y ^^^ g y) x = xorDeriv a f x ^^^ xorDeriv a g x := by
  sorry

/-- Derivatives in two directions commute. -/
theorem xorDeriv_comm (a b : BitVec k) (f : BitVec k → BitVec m) :
    xorDeriv a (xorDeriv b f) = xorDeriv b (xorDeriv a f) := by
  sorry

/-- The derivative in the same direction two times is zero. -/
theorem xorDeriv_self (a : BitVec k) (f : BitVec k → BitVec m) (x : BitVec k) :
    xorDeriv a (xorDeriv a f) x = 0 := by
  sorry

/-! ### Closure properties -/

theorem isXorAffine_const (c : BitVec m) : IsXorAffine (fun _ : BitVec k => c) := by
  sorry

theorem isXorLinear_id : IsXorLinear (fun x : BitVec k => x) := by
  sorry

theorem isXorAffine_xor_const (c : BitVec k) : IsXorAffine (fun x : BitVec k => x ^^^ c) := by
  sorry

theorem isXorAffine_not : IsXorAffine (fun x : BitVec k => ~~~x) := by
  sorry

theorem IsXorLinear.xor {f g : BitVec k → BitVec m} (hf : IsXorLinear f) (hg : IsXorLinear g) :
    IsXorLinear (fun x => f x ^^^ g x) := by
  sorry

theorem IsXorAffine.xor {f g : BitVec k → BitVec m} (hf : IsXorAffine f) (hg : IsXorAffine g) :
    IsXorAffine (fun x => f x ^^^ g x) := by
  sorry

theorem IsXorLinear.comp {f : BitVec m → BitVec n} {g : BitVec k → BitVec m}
    (hf : IsXorLinear f) (hg : IsXorLinear g) : IsXorLinear (f ∘ g) := by
  sorry

theorem IsXorAffine.comp {f : BitVec m → BitVec n} {g : BitVec k → BitVec m}
    (hf : IsXorAffine f) (hg : IsXorAffine g) : IsXorAffine (f ∘ g) := by
  sorry

/-- AND with a constant is XOR-linear. -/
theorem isXorLinear_and_const (c : BitVec k) : IsXorLinear (fun x : BitVec k => x &&& c) := by
  sorry

/-- A left shift is XOR-linear. -/
theorem isXorLinear_shiftLeft (s : ℕ) : IsXorLinear (fun x : BitVec k => x <<< s) := by
  sorry

/-- A logical right shift is XOR-linear. -/
theorem isXorLinear_ushiftRight (s : ℕ) : IsXorLinear (fun x : BitVec k => x >>> s) := by
  sorry

/-- A change of the width (truncation or zero extension) is XOR-linear. -/
theorem isXorLinear_setWidth : IsXorLinear (fun x : BitVec k => x.setWidth m) := by
  sorry

/-- A function is XOR-affine exactly when each output bit is XOR-affine. -/
theorem isXorAffine_iff_bits (f : BitVec k → BitVec m) :
    IsXorAffine f ↔
      ∀ i, i < m → ∀ a b, (f (a ^^^ b)).getLsbD i =
        ((f a).getLsbD i ^^ (f b).getLsbD i ^^ (f 0).getLsbD i) := by
  sorry

/-! ### Addition is not XOR-affine -/

/-- For a width of one or two bits, the addition of a constant is XOR-affine. -/
theorem isXorAffine_add_const_of_le_two (hk : k ≤ 2) (c : BitVec k) :
    IsXorAffine (fun x : BitVec k => x + c) := by
  sorry

/-- For a width of three or more bits, the increment is not XOR-affine. -/
theorem not_isXorAffine_add_one (hk : 3 ≤ k) : ¬ IsXorAffine (fun x : BitVec k => x + 1) := by
  sorry

end Masking
