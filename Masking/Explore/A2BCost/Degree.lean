/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Induction
public import Masking.Foundations.XorAffine
import Mathlib.Tactic.FinCases

/-!
# The algebraic degree of word circuits without arithmetic gates

The algebraic degree over `GF(2)` (`Masking.HasXorDegreeLE`) gives a lower bound for circuits
that have no arithmetic gate. The gates `const`, `not`, `shl`, `shr`, and `xor` do not increase
the degree. The gates `and` and `or` at most add the degrees of their arguments. Thus a circuit
with `c` gates `and` or `or` computes functions of degree at most `2 ^ c`.

The sum `A + r` has the degree `k` (`Masking.not_hasXorDegreeLE_addSplit`). Thus a correct A2B
circuit without the gates `neg`, `add`, and `sub` has at least `log₂ k` gates `and` or `or`
(`Masking.le_two_pow_andOrCount`). The proof uses correctness only.

The same fact shows the limit of this method: the function `y ↦ (y &&& 1) + (y >>> 1)` has one
`add` gate after two XOR-linear gates, and its degree is already `k`. Thus the degree does not
bound the number of word gates of a circuit that has arithmetic gates.

## Main statements

* `Masking.hasXorDegreeLE_succ_iff`: degree `d + 1` means that each derivative has degree `d`.
* `Masking.hasXorDegreeLE_and`: the product rule for the degree of a bitwise AND.
* `Masking.not_hasXorDegreeLE_addSplit`: the degree of `y ↦ (y &&& 1) + (y >>> 1)` is `k`.
* `Masking.le_two_pow_andOrCount`: `k ≤ 2 ^ (number of gates and or or)` for a correct A2B
  without arithmetic gates.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k m m' : ℕ}

/-! ### Rules for the degree -/

/-- The iterated derivative along `a :: as` is the derivative along `a` of the iterated
derivative along `as`. -/
theorem xorDerivs_cons (a : BitVec k) (as : List (BitVec k)) (f : BitVec k → BitVec m) :
    xorDerivs (a :: as) f = xorDeriv a (xorDerivs as f) := rfl

/-- The iterated derivative along `as ++ [a]` is the iterated derivative along `as` of the
derivative along `a`. -/
theorem xorDerivs_append_singleton (as : List (BitVec k)) (a : BitVec k)
    (f : BitVec k → BitVec m) : xorDerivs (as ++ [a]) f = xorDerivs as (xorDeriv a f) := by
  simp [xorDerivs, List.foldr_append]

/-- Degree at most `d + 1` means that each derivative has degree at most `d`. -/
theorem hasXorDegreeLE_succ_iff (d : ℕ) (f : BitVec k → BitVec m) :
    HasXorDegreeLE (d + 1) f ↔ ∀ a, HasXorDegreeLE d (xorDeriv a f) := by
  constructor
  · exact fun h a => h.xorDeriv a
  · intro h as ha x
    have hne : as ≠ [] := by
      rintro rfl
      simp at ha
    rw [← List.dropLast_append_getLast hne, xorDerivs_append_singleton]
    exact h _ _ (by simp [List.length_dropLast, ha]) x

/-- The iterated derivative is XOR-linear in the function. -/
theorem xorDerivs_xor (as : List (BitVec k)) (f g : BitVec k → BitVec m) (x : BitVec k) :
    xorDerivs as (fun y => f y ^^^ g y) x = xorDerivs as f x ^^^ xorDerivs as g x := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [xorDerivs_cons, xorDeriv, ih]
    ac_rfl

/-- The XOR of two functions of degree at most `d` has degree at most `d`. -/
theorem HasXorDegreeLE.xor {d : ℕ} {f g : BitVec k → BitVec m} (hf : HasXorDegreeLE d f)
    (hg : HasXorDegreeLE d g) : HasXorDegreeLE d (fun y => f y ^^^ g y) := by
  intro as ha x
  rw [xorDerivs_xor, hf as ha, hg as ha, BitVec.xor_self]
  rfl

/-- The iterated derivative commutes with an XOR-linear map after the function. -/
theorem xorDerivs_comp_linear {L : BitVec m → BitVec m'} (hL : IsXorLinear L)
    (as : List (BitVec k)) (f : BitVec k → BitVec m) (x : BitVec k) :
    xorDerivs as (fun y => L (f y)) x = L (xorDerivs as f x) := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [xorDerivs_cons, xorDeriv, ih]
    exact (hL _ _).symm

/-- An XOR-linear map after a function does not increase the degree. -/
theorem HasXorDegreeLE.comp_linear {d : ℕ} {L : BitVec m → BitVec m'} (hL : IsXorLinear L)
    {f : BitVec k → BitVec m} (hf : HasXorDegreeLE d f) :
    HasXorDegreeLE d (fun y => L (f y)) := by
  intro as ha x
  rw [xorDerivs_comp_linear hL, hf as ha x, hL.map_zero]

/-- A constant function has each degree. -/
theorem hasXorDegreeLE_const (d : ℕ) (c : BitVec m) :
    HasXorDegreeLE d (fun _ : BitVec k => c) :=
  HasXorDegreeLE.mono ((hasXorDegreeLE_zero_iff _).mpr fun _ => rfl) (Nat.zero_le d)

/-- The iterated derivative of a translated function is the translated iterated derivative. -/
theorem xorDerivs_translate (as : List (BitVec k)) (f : BitVec k → BitVec m) (a x : BitVec k) :
    xorDerivs as (fun y => f (y ^^^ a)) x = xorDerivs as f (x ^^^ a) := by
  induction as generalizing x with
  | nil => rfl
  | cons b as ih =>
    simp only [xorDerivs_cons, xorDeriv, ih]
    rw [show x ^^^ b ^^^ a = x ^^^ a ^^^ b by ac_rfl]

/-- A translation of the argument does not change the degree. -/
theorem HasXorDegreeLE.translate {d : ℕ} {f : BitVec k → BitVec m} (hf : HasXorDegreeLE d f)
    (a : BitVec k) : HasXorDegreeLE d (fun y => f (y ^^^ a)) := by
  intro as ha x
  rw [xorDerivs_translate]
  exact hf as ha _

/-- The product rule for the derivative of a bitwise AND. -/
theorem xorDeriv_and (a : BitVec k) (f g : BitVec k → BitVec m) (x : BitVec k) :
    xorDeriv a (fun y => f y &&& g y) x =
      (xorDeriv a f x &&& g (x ^^^ a)) ^^^ (f x &&& xorDeriv a g x) := by
  simp only [xorDeriv]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases (f (x ^^^ a))[i] <;> cases (f x)[i] <;> cases (g (x ^^^ a))[i] <;> cases (g x)[i] <;> rfl

/-- The degree of a bitwise AND is at most the sum of the degrees. -/
theorem hasXorDegreeLE_and (n : ℕ) :
    ∀ {d₁ d₂ : ℕ} {f g : BitVec k → BitVec m}, d₁ + d₂ = n → HasXorDegreeLE d₁ f →
      HasXorDegreeLE d₂ g → HasXorDegreeLE n (fun y => f y &&& g y) := by
  induction n with
  | zero =>
    intro d₁ d₂ f g hn hf hg
    have h₁ : d₁ = 0 := by omega
    have h₂ : d₂ = 0 := by omega
    subst h₁ h₂
    rw [hasXorDegreeLE_zero_iff] at hf hg ⊢
    intro x
    rw [hf x, hg x]
  | succ n ih =>
    intro d₁ d₂ f g hn hf hg
    rw [hasXorDegreeLE_succ_iff]
    intro a
    have he : xorDeriv a (fun y => f y &&& g y) =
        fun x => (xorDeriv a f x &&& g (x ^^^ a)) ^^^ (f x &&& xorDeriv a g x) :=
      funext (xorDeriv_and a f g)
    rw [he]
    apply HasXorDegreeLE.xor
    · cases d₁ with
      | zero =>
        have h0 (x : BitVec k) : xorDeriv a f x = 0 := by
          rw [hasXorDegreeLE_zero_iff] at hf
          simp [xorDeriv, hf (x ^^^ a), hf x]
        have e : (fun y => xorDeriv a f y &&& g (y ^^^ a)) = fun _ => 0 := by
          funext y
          rw [h0]
          ext i hi
          simp
        rw [e]
        exact hasXorDegreeLE_const n 0
      | succ d₁ =>
        exact ih (d₁ := d₁) (d₂ := d₂) (by omega) (hf.xorDeriv a) (hg.translate a)
    · cases d₂ with
      | zero =>
        have h0 (x : BitVec k) : xorDeriv a g x = 0 := by
          rw [hasXorDegreeLE_zero_iff] at hg
          simp [xorDeriv, hg (x ^^^ a), hg x]
        have e : (fun y => f y &&& xorDeriv a g y) = fun _ => 0 := by
          funext y
          rw [h0]
          ext i hi
          simp
        rw [e]
        exact hasXorDegreeLE_const n 0
      | succ d₂ =>
        exact ih (d₁ := d₁) (d₂ := d₂) (by omega) hf (hg.xorDeriv a)

/-- The degree of a bitwise OR is at most the sum of the degrees. -/
theorem hasXorDegreeLE_or {d₁ d₂ : ℕ} {f g : BitVec k → BitVec m} (hf : HasXorDegreeLE d₁ f)
    (hg : HasXorDegreeLE d₂ g) : HasXorDegreeLE (d₁ + d₂) (fun y => f y ||| g y) := by
  have he : (fun y => f y ||| g y) = fun y => f y ^^^ g y ^^^ (f y &&& g y) := by
    funext y
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_and]
    cases (f y)[i] <;> cases (g y)[i] <;> rfl
  rw [he]
  exact ((hf.mono (Nat.le_add_right _ _)).xor (hg.mono (Nat.le_add_left _ _))).xor
    (hasXorDegreeLE_and _ rfl hf hg)

/-! ### The degree of the sum -/

/-- The value `1` if the bits `j, …, k - 1` of `y` are all one; otherwise `0`. -/
def allOnesFrom (k j : ℕ) (y : BitVec k) : BitVec k :=
  if ∀ i < k, j ≤ i → y.getLsbD i = true then 1 else 0

private theorem one_toNat (hk : 1 ≤ k) : (1 : BitVec k).toNat = 1 := by
  simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (show k ≠ 0 by omega))]

private theorem one_ne_zero_of_pos (hk : 1 ≤ k) : (1 : BitVec k) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [one_toNat hk] at this
  exact absurd this (by simp)

private theorem xorDeriv_allOnesFrom {j : ℕ} (hj : j < k) :
    xorDeriv (BitVec.twoPow k j) (allOnesFrom k j) = allOnesFrom k (j + 1) := by
  funext y
  have hbit (i : ℕ) : (y ^^^ BitVec.twoPow k j).getLsbD i =
      (y.getLsbD i ^^ (decide (j < k) && decide (j = i))) := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
  have hsplit (z : BitVec k) : (∀ i < k, j ≤ i → z.getLsbD i = true) ↔
      z.getLsbD j = true ∧ ∀ i < k, j + 1 ≤ i → z.getLsbD i = true := by
    constructor
    · intro h
      exact ⟨h j hj le_rfl, fun i hi hji => h i hi (by omega)⟩
    · rintro ⟨h₁, h₂⟩ i hi hji
      rcases Nat.eq_or_lt_of_le hji with rfl | hlt
      · exact h₁
      · exact h₂ i hi hlt
  have hhigh : (∀ i < k, j + 1 ≤ i → (y ^^^ BitVec.twoPow k j).getLsbD i = true) ↔
      ∀ i < k, j + 1 ≤ i → y.getLsbD i = true := by
    constructor
    · intro h i hi hji
      have := h i hi hji
      rwa [hbit, show decide (j = i) = false by simp; omega, Bool.and_false,
        Bool.xor_false] at this
    · intro h i hi hji
      rw [hbit, show decide (j = i) = false by simp; omega, Bool.and_false, Bool.xor_false]
      exact h i hi hji
  have hlow : (y ^^^ BitVec.twoPow k j).getLsbD j = !y.getLsbD j := by
    rw [hbit]
    simp [hj]
  simp only [xorDeriv, allOnesFrom]
  simp only [hsplit, hhigh, hlow]
  cases y.getLsbD j <;> simp

/-- The function `allOnesFrom k j` has the degree `k - j`. -/
private theorem not_hasXorDegreeLE_allOnesFrom (d : ℕ) :
    ∀ j, j + d + 1 = k → ¬ HasXorDegreeLE d (allOnesFrom k j) := by
  induction d with
  | zero =>
    intro j hj h
    rw [hasXorDegreeLE_zero_iff] at h
    have h₁ := h (BitVec.allOnes k)
    have hall : allOnesFrom k j (BitVec.allOnes k) = 1 := by
      have hc : ∀ i < k, j ≤ i → (BitVec.allOnes k).getLsbD i = true := by
        intro i hi _
        simp [hi]
      simp only [allOnesFrom, eq_true hc, ↓reduceIte]
    have hzero : allOnesFrom k j 0 = 0 := by
      have hc : ¬ ∀ i < k, j ≤ i → (0 : BitVec k).getLsbD i = true := by
        intro hc
        have := hc j (by omega) le_rfl
        simp at this
      simp only [allOnesFrom, eq_false hc, ↓reduceIte]
    rw [hall, hzero] at h₁
    exact one_ne_zero_of_pos (by omega) h₁
  | succ d ih =>
    intro j hj h
    have h' := (hasXorDegreeLE_succ_iff d _).mp h (BitVec.twoPow k j)
    rw [xorDeriv_allOnesFrom (by omega)] at h'
    exact ih (j + 1) (by omega) h'

private theorem addSplit_toNat (hk : 1 ≤ k) (y : BitVec k) :
    ((y &&& (1 : BitVec k)) + (y >>> 1)).toNat = y.toNat % 2 + y.toNat / 2 := by
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight, one_toNat hk,
    Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have hy := y.isLt
  apply Nat.mod_eq_of_lt
  have : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

private theorem allOnesFrom_zero_iff (y : BitVec k) :
    (∀ i < k, 0 ≤ i → y.getLsbD i = true) ↔ y.toNat = 2 ^ k - 1 := by
  constructor
  · intro h
    have : y = BitVec.allOnes k := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [h i hi (Nat.zero_le _), hi]
    rw [this, BitVec.toNat_allOnes]
  · intro h i hi _
    have : y = BitVec.allOnes k := by
      apply BitVec.eq_of_toNat_eq
      rw [h, BitVec.toNat_allOnes]
    rw [this]
    simp [hi]

/-- The top bit of `(y &&& 1) + (y >>> 1)` is one exactly when all bits of `y` are one. -/
private theorem addSplit_top (hk : 1 ≤ k) (y : BitVec k) :
    ((y &&& (1 : BitVec k)) + (y >>> 1)) >>> (k - 1) = allOnesFrom k 0 y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, addSplit_toNat hk, Nat.shiftRight_eq_div_pow]
  have hy := y.isLt
  have hK : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  unfold allOnesFrom
  by_cases hC : ∀ i < k, 0 ≤ i → y.getLsbD i = true
  · simp only [eq_true hC, ↓reduceIte]
    rw [one_toNat hk]
    have h := (allOnesFrom_zero_iff y).mp hC
    have : y.toNat % 2 + y.toNat / 2 = 2 ^ (k - 1) := by omega
    rw [this, Nat.div_self hpos]
  · simp only [eq_false hC, ↓reduceIte]
    have h : y.toNat ≠ 2 ^ k - 1 := fun h => hC ((allOnesFrom_zero_iff y).mpr h)
    show _ = 0
    apply Nat.div_eq_of_lt
    omega

/-- **The degree of the sum is `k`.** The function `y ↦ (y &&& 1) + (y >>> 1)` is the sum of
the two shares `A = y &&& 1` and `r = y >>> 1`. It has one addition after two XOR-linear gates.
Its algebraic degree over `GF(2)` is `k`: it is not at most `k - 1`. -/
theorem not_hasXorDegreeLE_addSplit (hk : 1 ≤ k) :
    ¬ HasXorDegreeLE (k - 1) (fun y : BitVec k => (y &&& (1 : BitVec k)) + (y >>> 1)) := by
  intro h
  have h' := h.comp_linear (isXorLinear_ushiftRight (k - 1))
  simp only [addSplit_top hk] at h'
  exact not_hasXorDegreeLE_allOnesFrom (k - 1) 0 (by omega) h'

/-! ### Circuits without arithmetic gates -/

/-- The word operations that are not arithmetic: all operations except `neg`, `add`, and
`sub`. -/
def WordOp.IsBitwise {k : ℕ} : WordOp k → Bool
  | .neg | .add | .sub => false
  | .const _ | .not | .shl _ | .shr _ | .xor | .and | .or => true

/-- The operations `and` and `or`. -/
def WordOp.IsAndOr {k : ℕ} : WordOp k → Bool
  | .and | .or => true
  | .const _ | .not | .neg | .shl _ | .shr _ | .xor | .add | .sub => false

/-- In a program without arithmetic gates, the degree of each wire is at most `2 ^ c`, where
`c` is the number of gates `and` and `or`. The inputs of the program are XOR-affine functions
`z y` of one word `y`. -/
theorem trace_hasXorDegreeLE {n g : ℕ} (p : Program (wordSignature k) n g)
    (hp : countOps p (fun op => !op.IsBitwise) = 0) (z : BitVec k → Fin n → BitVec k)
    (hz : ∀ i, IsXorAffine (fun y => z y i)) (w : Wire n g) :
    HasXorDegreeLE (2 ^ countOps p (fun op => op.IsAndOr))
      (fun y => p.trace (wordInterp k) (z y) w) := by
  rw [← weightedSize_indicator]
  refine trace_induction (wordInterp k) (fun op => op.IsBitwise)
    (fun op => if op.IsAndOr then 1 else 0)
    (fun c F => HasXorDegreeLE (2 ^ c) (fun y => F (z y))) ?_ ?_ ?_ p hp w
  · intro c c' F hc hF
    exact hF.mono (Nat.pow_le_pow_right (by decide) hc)
  · intro i
    exact (isXorAffine_iff_hasXorDegreeLE_one _).mp (hz i)
  · intro op hop args c hargs
    cases op with
    | const v => exact hasXorDegreeLE_const _ v
    | not =>
      have h := (hargs 0).xor (hasXorDegreeLE_const (2 ^ c) (BitVec.allOnes k))
      simp only [BitVec.xor_allOnes] at h
      exact h
    | shl s => exact (hargs 0).comp_linear (isXorLinear_shiftLeft s)
    | shr s => exact (hargs 0).comp_linear (isXorLinear_ushiftRight s)
    | xor => exact (hargs 0).xor (hargs 1)
    | and =>
      change HasXorDegreeLE (2 ^ (c + 1)) _
      exact hasXorDegreeLE_and _ (by rw [pow_succ, Nat.mul_two]) (hargs 0) (hargs 1)
    | or =>
      change HasXorDegreeLE (2 ^ (c + 1)) _
      rw [pow_succ, Nat.mul_two]
      exact hasXorDegreeLE_or (hargs 0) (hargs 1)
    | neg | add | sub => simp [WordOp.IsBitwise] at hop

/-- **A correct A2B without arithmetic gates has at least `log₂ k` gates `and` or `or`.**
More precisely: if no gate is `neg`, `add`, or `sub`, then `k ≤ 2 ^ c`, where `c` is the
number of gates `and` and `or`. The proof uses correctness only. The bound has the order of
the Kogge-Stone construction (`O(log k)` gates). -/
theorem le_two_pow_andOrCount (c : A2BCircuit k)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s))
    (hb : c.countOps (fun op => !op.IsBitwise) = 0) :
    k ≤ 2 ^ c.countOps (fun op => op.IsAndOr) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · calc k = 0 := hk
      _ ≤ _ := Nat.zero_le _
  by_contra hlt
  have hlt : 2 ^ c.countOps (fun op => op.IsAndOr) ≤ k - 1 := by omega
  let xy (y : BitVec k) : Fin 1 → Fin 2 → BitVec k := fun _ => ![y &&& (1 : BitVec k), y >>> 1]
  let ρ : Fin c.randCount → BitVec k := fun _ => 0
  let z (y : BitVec k) := c.inputVec (xy y) ρ
  have hz (i : Fin c.inputCount) : IsXorAffine (fun y => z y i) := by
    simp only [z, MaskedCircuit.inputVec]
    cases c.src i with
    | inl p =>
      obtain ⟨i₀, j⟩ := p
      fin_cases j
      · exact (isXorLinear_and_const 1).isXorAffine
      · exact (isXorLinear_ushiftRight 1).isXorAffine
    | inr q => exact isXorAffine_const 0
  have hw := trace_hasXorDegreeLE c.program hb z hz
  have hout (j : Fin 2) : HasXorDegreeLE (2 ^ c.countOps (fun op => op.IsAndOr))
      (fun y => (c.toGadget (wordInterp k)).wire (c.out 0 j) (xy y) ρ) := by
    simp only [MaskedCircuit.toGadget_wire]
    cases c.out 0 j with
    | none => exact hasXorDegreeLE_const _ _
    | some w => exact hw w
  have hsum := (hout 0).xor (hout 1)
  simp only [A2BCircuit.out_xor_out hc] at hsum
  exact not_hasXorDegreeLE_addSplit hk (hsum.mono hlt)

end Masking
