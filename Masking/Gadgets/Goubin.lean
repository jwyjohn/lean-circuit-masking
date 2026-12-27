/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Foundations.Borrow
public import Masking.Complexity.Measures
public import Masking.Security.Relations

/-!
# Goubin's first-order conversions

Goubin (CHES 2001) gave the first secure conversions between Boolean masking and arithmetic
masking with two shares.

## Boolean to arithmetic

The secret is `x = x' ⊕ r`. The result is `A` with `x = A + r`, thus `A = (x' ⊕ r) - r`.
The function `Φ x' r = (x' ⊕ r) - r` is XOR-affine in `r` (`Masking.goubinPhi_isXorAffine`).
Thus `Φ x' r = Φ x' γ ⊕ Φ x' (γ ⊕ r) ⊕ x'` for each `γ`. With a random `γ`, no intermediate
value depends on the secret. The cost is 7 gates for each word size.

## Arithmetic to Boolean

The secret is `x = A + r`. The result is `x'` with `x = x' ⊕ r`.
The algorithm computes the carries of the addition. The cost is `5 * k + 5` gates.

## Main definitions

* `Masking.goubinPhi`: the function `Φ`. Coron names it `Ψ`.
* `Masking.goubinB2A k`: the circuit of the Boolean to arithmetic conversion.
* `Masking.goubinA2B k`: the circuit of the arithmetic to Boolean conversion.
* `Masking.goubinSNI k`: the strongly non-interfering variant of Coron (CHES 2017).

## References

* L. Goubin, *A Sound Method for Switching between Boolean and Arithmetic Masking*, CHES 2001.
* J.-S. Coron, *High-Order Conversion From Boolean to Arithmetic Masking*, CHES 2017.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k : ℕ}

/-! ### The function `Φ` -/

/-- Goubin's function `Φ x r = (x ⊕ r) - r`. -/
def goubinPhi (x r : BitVec k) : BitVec k := (x ^^^ r) - r

theorem goubinPhi_add (x r : BitVec k) : goubinPhi x r + r = x ^^^ r := by
  sorry

@[simp]
theorem goubinPhi_zero_right (x : BitVec k) : goubinPhi x 0 = x := by
  sorry

@[simp]
theorem goubinPhi_zero_left (r : BitVec k) : goubinPhi 0 r = 0 := by
  sorry

/-- Bit `i` of `Φ x r`: the bit `x_i` and the borrow. -/
theorem getLsbD_goubinPhi (x r : BitVec k) (i : ℕ) (hi : i < k) :
    (goubinPhi x r).getLsbD i = (x.getLsbD i ^^ borrow (x ^^^ r) r i) := by
  sorry

/-- Goubin's theorem: for each `x`, the function `r ↦ (x ⊕ r) - r` is XOR-affine.
The statement holds for each word size. -/
theorem goubinPhi_isXorAffine (x : BitVec k) : IsXorAffine (goubinPhi x) := by
  sorry

/-- The identity that the conversion algorithms use. -/
theorem goubinPhi_xor (x r s : BitVec k) :
    goubinPhi x (r ^^^ s) = x ^^^ goubinPhi x r ^^^ goubinPhi x s := by
  sorry

/-- The identity for a XOR of the elements of a list.
The term `x` occurs when the length of the list is even. -/
theorem goubinPhi_foldr_xor (x : BitVec k) (rs : List (BitVec k)) :
    goubinPhi x (rs.foldr (· ^^^ ·) 0) =
      (rs.map (goubinPhi x)).foldr (· ^^^ ·) (if rs.length % 2 = 0 then x else 0) := by
  sorry

/-- The variant with an addition is XOR-affine also. -/
theorem isXorAffine_xor_add (x : BitVec k) : IsXorAffine (fun r : BitVec k => (x ^^^ r) + r) := by
  sorry

/-- For a width of three or more bits, `Φ` is not XOR-affine in its first argument. -/
theorem not_isXorAffine_goubinPhi_left (hk : 3 ≤ k) :
    ¬ ∀ r : BitVec k, IsXorAffine (fun x => goubinPhi x r) := by
  sorry

/-! ### Boolean to arithmetic -/

/-- The result of Goubin's Boolean to arithmetic conversion as a function. -/
def goubinB2AFn (x' r γ : BitVec k) : BitVec k :=
  goubinPhi x' (γ ^^^ r) ^^^ (goubinPhi x' γ ^^^ x')

/-- The result does not depend on the random value `γ`. -/
theorem goubinB2AFn_eq (x' r γ : BitVec k) : goubinB2AFn x' r γ = (x' ^^^ r) - r := by
  sorry

/-- The program of Goubin's Boolean to arithmetic conversion.
The inputs are the Boolean shares `x'` and `r`. The outputs are the arithmetic shares `A`
and `r`. -/
def goubinB2ABody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let x' := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let t ← Word.xor x' γ
  let t ← Word.sub t γ
  let t ← Word.xor t x'
  let g ← Word.xor γ r
  let a ← Word.xor x' g
  let a ← Word.sub a g
  let a ← Word.xor a t
  pure [[a, r]]

/-- The circuit of Goubin's Boolean to arithmetic conversion. -/
def goubinB2A (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (goubinB2ABody k)

theorem goubinB2A_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (goubinB2ABody k) = true := by
  sorry

/-- The cost is 7 gates for each word size. -/
theorem goubinB2A_size (k : ℕ) : (goubinB2A k).size = 7 := by
  sorry

/-- The circuit has two gates that are not affine over `GF(2)`: the two subtractions. -/
theorem goubinB2A_xorNonlinearCount (k : ℕ) : (goubinB2A k).xorNonlinearCount = 2 := by
  sorry

/-- The value of the first output share. -/
theorem goubinB2A_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinB2A k).toGadget (wordInterp k)).output x γ 0 =
      ![(x 0 0 ^^^ x 0 1) - x 0 1, x 0 1] := by
  sorry

/-- Correctness: the conversion keeps the secret. -/
theorem goubinB2A_implements (k : ℕ) :
    Implements ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  sorry

/-- Goubin's conversion is first-order probing secure for each word size. -/
theorem goubinB2A_isProbingSecure (k : ℕ) :
    IsProbingSecure ((goubinB2A k).toGadget (wordInterp k)) (xorEncoding 2 k) 1 := by
  sorry

/-- Goubin's conversion is not non-interfering: the output share `A` uses the two input
shares. This is the reason for the variant `goubinSNI`. -/
theorem goubinB2A_not_isNI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsNI ((goubinB2A k).toGadget (wordInterp k)) 1 := by
  sorry

/-! ### Arithmetic to Boolean -/

/-- The carry recursion of Goubin: `u 0 = 0` and
`u (i + 1) = 2 * ((u i ∧ (A ⊕ r)) ⊕ (A ∧ r))`. -/
def goubinU (A r : BitVec k) : ℕ → BitVec k
  | 0 => 0
  | i + 1 => ((goubinU A r i &&& (A ^^^ r)) ^^^ (A &&& r)) <<< 1

/-- After `k - 1` steps, the carry recursion gives the carries of the addition. -/
theorem add_eq_xor_goubinU (A r : BitVec k) (m : ℕ) (hm : k ≤ m + 1) :
    A + r = A ^^^ r ^^^ goubinU A r m := by
  sorry

/-- The loop of Goubin's arithmetic to Boolean conversion as a function. -/
def goubinA2BLoop (A r Ω : BitVec k) : ℕ → BitVec k → BitVec k
  | 0, T => T
  | i + 1, T => goubinA2BLoop A r Ω i ((((T &&& r) ^^^ Ω) ^^^ (T &&& A)) <<< 1)

/-- The result of Goubin's arithmetic to Boolean conversion as a function. -/
def goubinA2BFn (A r γ : BitVec k) : BitVec k :=
  let T := γ <<< 1
  let Ω := (γ &&& (γ ^^^ r)) ^^^ ((γ ^^^ (T ^^^ A)) &&& r) ^^^ (T &&& A)
  (T ^^^ A) ^^^ goubinA2BLoop A r Ω (k - 1) T

/-- The loop keeps the invariant `T = u ⊕ 2γ`. -/
theorem goubinA2BLoop_eq (A r γ : BitVec k) (i m : ℕ) :
    goubinA2BLoop A r (γ ^^^ ((γ <<< 1) &&& (A ^^^ r)) ^^^ (A &&& r)) i
        (goubinU A r m ^^^ (γ <<< 1)) =
      goubinU A r (m + i) ^^^ (γ <<< 1) := by
  sorry

/-- The result does not depend on the random value `γ`. -/
theorem goubinA2BFn_eq (A r γ : BitVec k) : goubinA2BFn A r γ = (A + r) ^^^ r := by
  sorry

/-- The loop of the arithmetic to Boolean conversion as a program. -/
def goubinA2BLoopM (a r ω : WireId) :
    ℕ → WireId → BuildM (wordSignature k) (1 * 2 + 1) WireId
  | 0, t => pure t
  | i + 1, t => do
      let g ← Word.and t r
      let g ← Word.xor g ω
      let t ← Word.and t a
      let g ← Word.xor g t
      let t ← Word.shl g 1
      goubinA2BLoopM a r ω i t

/-- The program of Goubin's arithmetic to Boolean conversion.
The inputs are the arithmetic shares `A` and `r`. The outputs are the Boolean shares `x'`
and `r`. -/
def goubinA2BBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let t ← Word.shl γ 1
  let x ← Word.xor γ r
  let ω ← Word.and γ x
  let x ← Word.xor t a
  let g ← Word.xor γ x
  let g ← Word.and g r
  let ω ← Word.xor ω g
  let g ← Word.and t a
  let ω ← Word.xor ω g
  let t ← goubinA2BLoopM a r ω (k - 1) t
  let x ← Word.xor x t
  pure [[x, r]]

/-- The circuit of Goubin's arithmetic to Boolean conversion. -/
def goubinA2B (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (goubinA2BBody k)

theorem goubinA2B_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (goubinA2BBody k) = true := by
  sorry

/-- The cost is `5 * k + 5` gates: it is linear in the word size. -/
theorem goubinA2B_size (k : ℕ) (hk : 1 ≤ k) : (goubinA2B k).size = 5 * k + 5 := by
  sorry

/-- The value of the output shares. -/
theorem goubinA2B_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((goubinA2B k).toGadget (wordInterp k)).output x γ 0 =
      ![(x 0 0 + x 0 1) ^^^ x 0 1, x 0 1] := by
  sorry

/-- Correctness: the conversion keeps the secret. -/
theorem goubinA2B_implements (k : ℕ) :
    Implements ((goubinA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s) := by
  sorry

/-- Goubin's arithmetic to Boolean conversion is first-order probing secure for each word
size. -/
theorem goubinA2B_isProbingSecure (k : ℕ) :
    IsProbingSecure ((goubinA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 := by
  sorry

/-! ### The strongly non-interfering variant -/

/-- The program of Coron's variant (CHES 2017, Algorithm 1).
A refresh of the two input shares comes first. -/
def goubinSNIBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 2) (List (List WireId)) := do
  let x₁ := shareId 2 0 0
  let x₂ := shareId 2 0 1
  let s ← freshRand (randId 1 2 0)
  let a₁ ← Word.xor x₁ s
  let a₂ ← Word.xor x₂ s
  let r ← freshRand (randId 1 2 0)
  let w ← Word.xor r a₂
  let p ← Word.psi a₁ w
  let u ← Word.xor a₁ p
  let q ← Word.psi a₁ r
  let A₁ ← Word.xor u q
  pure [[A₁, a₂]]

/-- The circuit of Coron's variant. -/
def goubinSNI (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 2 (goubinSNIBody k)

theorem goubinSNI_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 2 (goubinSNIBody k) = true := by
  sorry

theorem goubinSNI_size (k : ℕ) : (goubinSNI k).size = 9 := by
  sorry

/-- Correctness: the conversion keeps the secret. -/
theorem goubinSNI_implements (k : ℕ) :
    Implements ((goubinSNI k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  sorry

/-- Coron's variant is strongly non-interfering for the order one (CHES 2017, Lemma 1). -/
theorem goubinSNI_isSNI (k : ℕ) : IsSNI ((goubinSNI k).toGadget (wordInterp k)) 1 := by
  sorry

end Masking
