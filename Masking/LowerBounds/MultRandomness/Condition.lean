/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Masked
public import Masking.Security.Relations
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

/-!
# The condition on the output shares of a multiplication gadget

This file gives the definitions for the lower bound of Belaïd et al. (CRYPTO 2017, Section 5.5)
on the randomness of a non-interfering multiplication gadget.
It also proves Lemma 5.5 of the paper.

## Main definitions

* `Masking.MultRandomness.IsBiaffine f`: `f a b` is an affine function of the products
  `a i * b j`, of the shares `a i`, and of the shares `b j`.
* `Masking.MultRandomness.HasBiaffineOutputs G`: Condition 5.2 of the paper. Each output share is
  such a function. The coefficients are arbitrary functions of the randomness.
* `Masking.MultRandomness.IsLooseNI G t`: Definition 2.7 of the paper. The simulator gets at most
  `t` shares of each input. The notion `Masking.IsNI` gives the simulator at most `|P|` shares.
  The paper has the name "tight non-interference" for `Masking.IsNI`.
* `Masking.MultRandomness.RandomOnWires G`: each random value is on a wire. Thus the adversary can
  probe it. The circuits of the paper have this property.

## Main statements

* `Masking.MultRandomness.lemma_5_5`: Lemma 5.5 of the paper.
* `Masking.MultRandomness.hasBiaffineOutputs_iff`: Condition 5.2 is a condition for each fixed
  value of the randomness.
* `Masking.MultRandomness.randomOnWires_toGadget`: the gadget of a circuit that has all its random
  values as circuit inputs has the property `RandomOnWires`.

## References

* S. Belaïd, F. Benhamouda, A. Passelègue, E. Prouff, A. Thillard, D. Vergnaud,
  *Private Multiplication over Finite Fields*, CRYPTO 2017.
-/

@[expose] public section

namespace Masking

namespace MultRandomness

open Matrix

/-! ### Lemma 5.5 -/

section Lemma55

variable {m n F : Type*} [AddMonoidWithOne F] [NeZero (1 : F)]

/-- If the sum of two matrices is the all-ones matrix, then each row of the first matrix is
nonzero, or each column of the second matrix is nonzero.
This form gives more information than Lemma 5.5 of the paper. -/
theorem rows_ne_zero_or_cols_ne_zero {M M' : Matrix m n F}
    (h : M + M' = Matrix.of fun _ _ => 1) :
    (∀ i, M i ≠ 0) ∨ (∀ j, M'ᵀ j ≠ 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
  have h1 : M i j + M' i j = 1 := congrFun (congrFun h i) j
  have h2 : M i j = 0 := congrFun hi j
  have h3 : M' i j = 0 := congrFun hj i
  rw [h2, h3, add_zero] at h1
  exact zero_ne_one h1

/-- Lemma 5.5 of Belaïd et al. (CRYPTO 2017).
If `M + M'` is the all-ones matrix, then all the columns of `M`, or all the rows of `M`, or all
the columns of `M'`, or all the rows of `M'` are nonzero. -/
theorem lemma_5_5 {M M' : Matrix m n F} (h : M + M' = Matrix.of fun _ _ => 1) :
    ((∀ j, Mᵀ j ≠ 0) ∨ (∀ i, M i ≠ 0)) ∨ ((∀ j, M'ᵀ j ≠ 0) ∨ (∀ i, M' i ≠ 0)) := by
  rcases rows_ne_zero_or_cols_ne_zero h with h | h
  · exact .inl (.inr h)
  · exact .inr (.inl h)

end Lemma55

/-! ### Biaffine functions -/

section Biaffine

variable {n : ℕ} {F : Type*} [CommRing F]

/-- The value `aᵀ M b + aᵀ μ + νᵀ b + τ`. -/
def biaffine (M : Matrix (Fin n) (Fin n) F) (μ ν : Fin n → F) (τ : F) (a b : Fin n → F) : F :=
  a ⬝ᵥ (M *ᵥ b) + a ⬝ᵥ μ + ν ⬝ᵥ b + τ

/-- The function `f` is an affine function of the products `a i * b j`, of the shares `a i`, and of
the shares `b j`. -/
def IsBiaffine (f : (Fin n → F) → (Fin n → F) → F) : Prop :=
  ∃ (M : Matrix (Fin n) (Fin n) F) (μ ν : Fin n → F) (τ : F), ∀ a b, f a b = biaffine M μ ν τ a b

/-- The mixed differences of the function `f` at zero. The entry `(i, j)` compares the values of `f`
at the two unit vectors `i` and `j`, at each of the two unit vectors alone, and at the origin.

If `f` is biaffine, then the entry `(i, j)` is the coefficient of the product `a i * b j`
(`mixedCoeff_eq`). For an arbitrary function the entry is not a coefficient of a product.
For example, the function `a² b` modulo 3 has no term `a b`, and its mixed difference is 1. -/
def mixedCoeff (f : (Fin n → F) → (Fin n → F) → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    f (Pi.single i 1) (Pi.single j 1) - f (Pi.single i 1) 0 - f 0 (Pi.single j 1) + f 0 0

variable (M : Matrix (Fin n) (Fin n) F) (μ ν : Fin n → F) (τ : F)

theorem biaffine_zero_zero : biaffine M μ ν τ 0 0 = τ := by
  simp [biaffine]

theorem biaffine_single_zero (i : Fin n) : biaffine M μ ν τ (Pi.single i 1) 0 = μ i + τ := by
  simp [biaffine]

theorem biaffine_zero_single (j : Fin n) : biaffine M μ ν τ 0 (Pi.single j 1) = ν j + τ := by
  simp [biaffine]

theorem biaffine_single_single (i j : Fin n) :
    biaffine M μ ν τ (Pi.single i 1) (Pi.single j 1) = M i j + μ i + ν j + τ := by
  simp [biaffine]

/-- For a biaffine function, the mixed differences at zero are the coefficients of the products.
Thus the matrix of a biaffine function is unique. -/
theorem mixedCoeff_eq {f : (Fin n → F) → (Fin n → F) → F}
    (h : ∀ a b, f a b = biaffine M μ ν τ a b) : mixedCoeff f = M := by
  ext i j
  simp only [mixedCoeff, Matrix.of_apply, h, biaffine_zero_zero, biaffine_single_zero,
    biaffine_zero_single, biaffine_single_single]
  ring

/-- A function is biaffine if and only if it is equal to the biaffine function that its values at the
unit vectors and at the origin give. -/
theorem isBiaffine_iff (f : (Fin n → F) → (Fin n → F) → F) :
    IsBiaffine f ↔ ∀ a b, f a b = biaffine (mixedCoeff f) (fun i => f (Pi.single i 1) 0 - f 0 0)
      (fun j => f 0 (Pi.single j 1) - f 0 0) (f 0 0) a b := by
  constructor
  · rintro ⟨M, μ, ν, τ, h⟩ a b
    rw [mixedCoeff_eq M μ ν τ h]
    simp only [h, biaffine_zero_zero, biaffine_single_zero, biaffine_zero_single, add_sub_cancel_right]
  · exact fun h => ⟨_, _, _, _, h⟩

instance IsBiaffine.decidable [Fintype F] [DecidableEq F] (f : (Fin n → F) → (Fin n → F) → F) :
    Decidable (IsBiaffine f) :=
  decidable_of_iff _ (isBiaffine_iff f).symm

theorem isBiaffine_zero : IsBiaffine (fun _ _ : Fin n → F => 0) :=
  ⟨0, 0, 0, 0, fun a b => by simp [biaffine]⟩

theorem IsBiaffine.add {f g : (Fin n → F) → (Fin n → F) → F} (hf : IsBiaffine f)
    (hg : IsBiaffine g) : IsBiaffine (fun a b => f a b + g a b) := by
  obtain ⟨M, μ, ν, τ, hf⟩ := hf
  obtain ⟨M', μ', ν', τ', hg⟩ := hg
  refine ⟨M + M', μ + μ', ν + ν', τ + τ', fun a b => ?_⟩
  simp only [hf, hg, biaffine, Matrix.add_mulVec, dotProduct_add, add_dotProduct]
  ring

/-- A sum of biaffine functions is biaffine. -/
theorem isBiaffine_sum {α : Type*} (H : Finset α) {f : α → (Fin n → F) → (Fin n → F) → F}
    (h : ∀ j ∈ H, IsBiaffine (f j)) : IsBiaffine (fun a b => ∑ j ∈ H, f j a b) := by
  classical
  induction H using Finset.induction_on with
  | empty => simpa using isBiaffine_zero
  | insert j H hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun l hl => h l (by simp [hl]))

end Biaffine

/-! ### Condition 5.2 -/

section Condition

variable {n nO : ℕ} {F R W : Type*} [CommRing F]

/-- Condition 5.2 of Belaïd et al. (CRYPTO 2017).
Each output share `c` has the form `c = aᵀ M(r) b + aᵀ μ(r) + ν(r)ᵀ b + τ(r)`.
The coefficients are arbitrary functions of the randomness `r`.
The condition does not restrict the internal wires. -/
def HasBiaffineOutputs (G : Gadget (Fin 2) (Fin 1) n nO F R W) : Prop :=
  ∀ j, ∃ (M : R → Matrix (Fin n) (Fin n) F) (μ ν : R → Fin n → F) (τ : R → F),
    ∀ x r, G.wire (G.out 0 j) x r = biaffine (M r) (μ r) (ν r) (τ r) (x 0) (x 1)

/-- Condition 5.2 is a condition for each fixed value of the randomness. -/
theorem hasBiaffineOutputs_iff (G : Gadget (Fin 2) (Fin 1) n nO F R W) :
    HasBiaffineOutputs G ↔ ∀ j r, IsBiaffine (fun a b => G.wire (G.out 0 j) ![a, b] r) := by
  constructor
  · intro h j r
    obtain ⟨M, μ, ν, τ, h⟩ := h j
    exact ⟨M r, μ r, ν r, τ r, fun a b => h ![a, b] r⟩
  · intro h j
    choose M μ ν τ h using h j
    refine ⟨M, μ, ν, τ, fun x r => ?_⟩
    rw [← h r (x 0) (x 1)]
    congr 1
    funext i
    fin_cases i <;> rfl

instance HasBiaffineOutputs.decidable [Fintype F] [DecidableEq F] [Fintype R]
    (G : Gadget (Fin 2) (Fin 1) n nO F R W) : Decidable (HasBiaffineOutputs G) :=
  decidable_of_iff _ (hasBiaffineOutputs_iff G).symm

end Condition

/-! ### Non-interference with the bound of the paper -/

/-- A set of less than `n` share indices does not contain some share index. -/
theorem exists_notMem_of_card_lt {n : ℕ} {S : Finset (Fin n)} (h : S.card < n) : ∃ i, i ∉ S := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin n)).card by simpa using h)
  exact ⟨i, hi⟩

section LooseNI

variable {ι κ : Type*} {nI nO : ℕ} {V R W : Type*} [Fintype R] [DecidableEq V]

/-- Definition 2.7 of Belaïd et al. (CRYPTO 2017): each set `P` of at most `t` probes is simulatable
from at most `t` shares of each input. `Masking.IsNI` has the tight bound `|P|`.

`Masking.IsNI` gives this notion (`isLooseNI_of_isNI`). The converse is false for an arbitrary
`Gadget`: a gadget with three input shares and with one wire, which carries the sum of two shares,
has this notion for `t = 2`, and it does not have `Masking.IsNI`. The two notions are equivalent if
each input share is on a wire and `t` is smaller than the number of the input shares. The research
note `docs/research/03-security-notions-and-composition.md`, Section 1.3, gives the source and these
conditions. This file does not prove the equivalence. -/
def IsLooseNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ t) ∧ Simulatable (G.obs P) S

/-- The notion of the library gives the notion of the paper. -/
theorem isLooseNI_of_isNI {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsNI G t) :
    IsLooseNI G t := by
  intro P hP
  obtain ⟨S, hS, hs⟩ := h P hP
  exact ⟨S, fun i => (hS i).trans hP, hs⟩

instance IsLooseNI.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W] [DecidableEq W]
    (G : Gadget ι κ nI nO V R W) (t : ℕ) : Decidable (IsLooseNI G t) := by
  unfold IsLooseNI
  infer_instance

end LooseNI

/-! ### Probes on the random values -/

section RandomOnWires

variable {ι κ : Type*} {nI nO m : ℕ} {V W : Type*}

/-- Each random value is on a wire. Thus the adversary can probe it. -/
def RandomOnWires (G : Gadget ι κ nI nO V (Fin m → V) W) : Prop :=
  ∀ q, ∃ w, ∀ x r, G.wire w x r = r q

/-- The gadget of a complete circuit has each random value on a wire. The circuits that
`Masking.MaskedCircuit.build` gives are complete (`Masking.MaskedCircuit.complete_build`). -/
theorem randomOnWires_toGadget {σ : Cslib.Circuits.Signature.{0}} [Inhabited V]
    (c : MaskedCircuit σ ι κ nI nO) (I : Cslib.Circuits.Interpretation σ V) (hc : c.Complete) :
    RandomOnWires (c.toGadget I) := by
  intro q
  obtain ⟨a, ha⟩ := hc (.inr q)
  exact ⟨some (.input a), fun x r => c.toGadget_wire_input_rand I x r a q ha⟩

variable [Fintype V] [DecidableEq V]

/-- If the adversary probes all the random values, then a simulation is a functional dependence:
for each value of the randomness, the probed values depend only on the shares in `S`.

The simulation gives a permutation of the randomness that keeps the probed values. The probes
include each random value. Thus this permutation is the identity. -/
theorem wire_eq_of_simulatable {G : Gadget ι κ nI nO V (Fin m → V) W} {P : Finset W}
    (hP : ∀ q, ∃ w ∈ P, ∀ x r, G.wire w x r = r q) {S : ι → Finset (Fin nI)}
    (hs : Simulatable (G.obs P) S) {x x' : ι → Fin nI → V} (hx : AgreeOn S x x')
    (r : Fin m → V) {w : W} (hw : w ∈ P) : G.wire w x r = G.wire w x' r := by
  obtain ⟨e, he⟩ := (hs x x' hx).exists_equiv
  have hr : e r = r := by
    funext q
    obtain ⟨v, hv, hq⟩ := hP q
    have h : G.wire v x' (e r) = G.wire v x r := congrFun (he r) ⟨v, hv⟩
    rwa [hq, hq] at h
  have h : G.wire w x' (e r) = G.wire w x r := congrFun (he r) ⟨w, hw⟩
  rw [← h, hr]

end RandomOnWires

end MultRandomness

end Masking
