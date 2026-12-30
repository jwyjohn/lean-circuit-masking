/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.StageComposition
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.BitVec

/-!
# A point function with one layer of registered messages

Work over a commutative ring represented by one word. Split each
equality indicator into n independent masks and a residual. Distribute
the product over these sums. Each term has a public factor in the
residuals and a private coefficient reading at most one mask per input.
Split each coefficient with independent pads for the output rows.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.OneLayer

variable {n k : ℕ} {R : Type} [CommRing R]

/-- One choice of a residual or mask for each input. -/
def terms (n : ℕ) := (n+1)^n

/-- One mask matrix and one pad per term and output. -/
def words (n : ℕ) := n*n + terms n*n

/-- The two families of independent coins for one point. -/
abbrev Coins (n : ℕ) (R : Type) :=
  (Fin n → Fin n → R) × (Fin (terms n) → Fin n → R)

/-- Use a row-major block of tape words as a matrix of ring elements. -/
def matrix (e : R ≃ BitVec k) (m n : ℕ) : Tape k (m*n) ≃ (Fin m → Fin n → R) :=
  (Equiv.arrowCongr finProdFinEquiv.symm e.symm).trans (Equiv.curry _ _ _)

/-- The tape and the two matrices are in bijection. -/
def unpack (e : R ≃ BitVec k) (n : ℕ) : Tape k (words n) ≃ Coins n R :=
  (splitTape (n*n) (terms n*n)).trans (Equiv.prodCongr (matrix e n n) (matrix e (terms n) n))

/-- Flat tape position of an input mask. -/
def maskPort (i j : Fin n) : Fin (words n) :=
  Fin.castAdd (terms n*n) (finProdFinEquiv (i,j))

/-- Flat tape position of an output pad. -/
def padPort (s : Fin (terms n)) (j : Fin n) : Fin (words n) :=
  Fin.natAdd (n*n) (finProdFinEquiv (s,j))

/-- Each term chooses one factor per input, with zero for the residual. -/
def digit (s : Fin (terms n)) : Fin n → Fin (n+1) := finFunctionFinEquiv.symm s

/-- Mask index for a digit. The zero digit contributes the constant one. -/
def col (o : Fin n) (j : Fin (n+1)) : Fin n := Fin.cases o id j

/-- Public factor at one position. -/
def publicFactor (b : R) (j : Fin (n+1)) := if j = 0 then b else 1

/-- Private factor at one position. -/
def privateFactor (r : R) (j : Fin (n+1)) := if j = 0 then 1 else r

/-- The tuple of masked equality indicators. -/
def address (v x : Fin n → BitVec k) (a : Coins n R) (i : Fin n) : R :=
  (if x i = v i then 1 else 0) - ∑ j, a.1 i j

/-- Private factor of a whole term with the desired point value. -/
def coeff (o : Fin n) (z : R) (r : Fin n → Fin n → R) (s : Fin (terms n)) :=
  z * ∏ i, privateFactor (r i (col o (digit s i))) (digit s i)

/-- Register this masked coefficient for use by the distinguished output. -/
def message (o : Fin n) (z : R) (a : Coins n R) (s : Fin (terms n)) :=
  coeff o z a.1 s - ∑ j, a.2 s j

/-- Contribution of a single term to one output. -/
def part (o : Fin n) (z : R) (v x : Fin n → BitVec k) (a : Coins n R)
    (s : Fin (terms n)) (j : Fin n) :=
  (a.2 s j + if j = o then message o z a s else 0) *
    ∏ i, publicFactor (address v x a i) (digit s i)

/-- Each row sums the terms with its own pads. -/
def output (o : Fin n) (z : R) (v x : Fin n → BitVec k) (a : Coins n R) (j : Fin n) :=
  ∑ s, part o z v x a s j

private theorem factors (o : Fin n) (b : R) (r : Fin n → R) :
    (∑ j : Fin (n+1), privateFactor (r (col o j)) j * publicFactor b j) = b + ∑ j, r j := by
  rw [Fin.sum_univ_succ]
  simp [privateFactor,publicFactor,col]

private theorem term_sum (o : Fin n) (z : R) (v x : Fin n → BitVec k) (a : Coins n R)
    (s : Fin (terms n)) :
    ∑ j, part o z v x a s j =
      z * ∏ i, (privateFactor (a.1 i (col o (digit s i))) (digit s i) *
        publicFactor (address v x a i) (digit s i)) := by
  unfold part
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.prod_mul_distrib,← mul_assoc]
  simp [message,coeff]

/-- On every tape the output sums to z at the target tuple and zero elsewhere. -/
theorem correct (o : Fin n) (z : R) (v x : Fin n → BitVec k) (a : Coins n R) :
    ∑ j, output o z v x a j = if x = v then z else 0 := by
  let f := fun i j => privateFactor (a.1 i (col o j)) j * publicFactor (address v x a i) j
  unfold output
  rw [Finset.sum_comm]
  simp_rw [term_sum]
  rw [← Finset.mul_sum]
  have e : ∑ s : Fin (terms n), ∏ i, f i (digit s i) = ∏ i, ∑ j, f i j := by
    rw [Fintype.prod_sum]
    exact (finFunctionFinEquiv (n := n) (m := n+1)).symm.sum_comp (fun g => ∏ i, f i (g i))
  rw [e]
  have h (i : Fin n) : ∑ j, f i j = if x i = v i then 1 else 0 := by
    unfold f
    rw [factors,address,sub_add_cancel]
  simp_rw [h]
  by_cases hx : x = v
  · simp [hx]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),mul_zero,ite_eq_right hx]

end Masking.PINIMixed.Pipeline.OneLayer
