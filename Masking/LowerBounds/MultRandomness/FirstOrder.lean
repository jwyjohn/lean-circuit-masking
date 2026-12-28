/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.MultRandomness.Proposition
public import Masking.LowerBounds.MultRandomness.Linear
public import Masking.Complexity.LowerBound
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A first-order multiplication gadget modulo `q` with one random element

The gadget `Masking.MultRandomness.domMul q` is the first-order multiplication gadget with
domain-oriented masking on `ZMod q`. The gadget `Masking.domAnd` is the same gadget on bits.
The output shares are `a₀ b₀ + (a₀ b₁ + z)` and `a₁ b₁ + (a₁ b₀ - z)`.

The gadget has two functions in this library:

* It satisfies each hypothesis of Proposition 5.6 of Belaïd et al. (CRYPTO 2017), also
  Condition 5.2. Thus the hypotheses are not contradictory
  (`Masking.MultRandomness.proposition_5_6_domMul`).
* It uses one random element. Thus the lower bound is tight for `d = 1` and for each modulus `q > 1`
  (`Masking.MultRandomness.niComplexity_mod_one`).

The type `ZMod q` is finite for `q ≠ 0` only. Thus the security statements have the hypothesis
`NeZero q`. For `q = 1` the type has one element, and the lower bound is not true: no random element
is necessary. The library gives the instance of a field for `ZMod p` with a prime `p` only. Thus
Proposition 5.6, which is for fields, applies to prime moduli here.

The gadget with domain-oriented masking is from H. Groß, S. Mangard, T. Korak,
*Domain-Oriented Masking*, TIS 2016. See `Masking.domAnd`.
-/

@[expose] public section

namespace Masking

namespace MultRandomness

open Cslib.Circuits

/-- The program of the first-order multiplication gadget with domain-oriented masking modulo `q`. -/
def domMulBody (q : ℕ) : BuildM (modSignature q) (2 * 2 + 1) (List (List WireId)) := do
  let a₀ := shareId 2 0 0
  let a₁ := shareId 2 0 1
  let b₀ := shareId 2 1 0
  let b₁ := shareId 2 1 1
  let z ← freshRand (randId 2 2 0)
  let p₀₀ ← emitL .mul [a₀, b₀]
  let p₀₁ ← emitL .mul [a₀, b₁]
  let p₁₀ ← emitL .mul [a₁, b₀]
  let p₁₁ ← emitL .mul [a₁, b₁]
  let q₀₁ ← emitL .add [p₀₁, z]
  let q₁₀ ← emitL .sub [p₁₀, z]
  let c₀ ← emitL .add [p₀₀, q₀₁]
  let c₁ ← emitL .add [p₁₁, q₁₀]
  pure [[c₀, c₁]]

/-- The first-order multiplication gadget with domain-oriented masking modulo `q`. -/
def domMul (q : ℕ) : MaskedCircuit (modSignature q) (Fin 2) (Fin 1) 2 2 :=
  MaskedCircuit.build 2 2 2 1 1 (domMulBody q)

theorem domMul_buildOk (q : ℕ) : MaskedCircuit.buildOk 2 2 2 1 1 (domMulBody q) = true := by
  rfl

theorem domMul_randCount (q : ℕ) : (domMul q).randCount = 1 := by
  rfl

/-! ### The values of the wires

The kernel computes the values for abstract operations on an abstract type. This is fast. The same
computation with the operations of `ZMod q` unfolds these operations and is slow. -/

/-- An interpretation of the arithmetic basis with arbitrary operations. -/
def absInterp {q : ℕ} {V : Type*} (cst : ZMod q → V) (neg : V → V) (add sub mul : V → V → V) :
    Interpretation (modSignature q) V
  | .const c, _ => cst c
  | .neg, x => neg (x 0)
  | .add, x => add (x 0) (x 1)
  | .sub, x => sub (x 0) (x 1)
  | .mul, x => mul (x 0) (x 1)

theorem modInterp_eq (q : ℕ) :
    modInterp q = absInterp id (fun a => -a) (· + ·) (· - ·) (· * ·) := by
  funext op x
  cases op <;> rfl

/-- The values of the eight gates of `domMul`. -/
def domMulGates {V : Type*} (add sub mul : V → V → V) (x : Fin 2 → Fin 2 → V) (z : V) :
    Fin 8 → V :=
  ![mul (x 0 0) (x 1 0), mul (x 0 0) (x 1 1), mul (x 0 1) (x 1 0), mul (x 0 1) (x 1 1),
    add (mul (x 0 0) (x 1 1)) z, sub (mul (x 0 1) (x 1 0)) z,
    add (mul (x 0 0) (x 1 0)) (add (mul (x 0 0) (x 1 1)) z),
    add (mul (x 0 1) (x 1 1)) (sub (mul (x 0 1) (x 1 0)) z)]

theorem domMul_absGate {q : ℕ} {V : Type*} [Inhabited V] (cst : ZMod q → V) (neg : V → V)
    (add sub mul : V → V → V) (x : Fin 2 → Fin 2 → V) (r : Fin 1 → V) (j : Fin 8) :
    (domMul q).wireValue (absInterp cst neg add sub mul) x r (some (.gate j)) =
      domMulGates add sub mul x (r 0) j := by
  fin_cases j <;> with_unfolding_all rfl

/-- The value of gate `j` of the gadget. -/
theorem domMul_gate (q : ℕ) (x : Fin 2 → Fin 2 → ZMod q) (r : Fin 1 → ZMod q) (j : Fin 8) :
    (domMul q).wireValue (modInterp q) x r (some (.gate j)) =
      domMulGates (· + ·) (· - ·) (· * ·) x (r 0) j := by
  rw [modInterp_eq]
  exact domMul_absGate _ _ _ _ _ x r j

theorem domMul_out (q : ℕ) (j : Fin 2) :
    (domMul q).out 0 j = some (.gate (![(6 : Fin 8), (7 : Fin 8)] j)) := by
  fin_cases j <;> rfl

theorem domMul_output_zero (q : ℕ) (x : Fin 2 → Fin 2 → ZMod q) (r : Fin 1 → ZMod q) :
    ((domMul q).toGadget (modInterp q)).output x r 0 0 =
      x 0 0 * x 1 0 + (x 0 0 * x 1 1 + r 0) :=
  (congrArg ((domMul q).wireValue (modInterp q) x r) (domMul_out q 0)).trans (domMul_gate q x r 6)

theorem domMul_output_one (q : ℕ) (x : Fin 2 → Fin 2 → ZMod q) (r : Fin 1 → ZMod q) :
    ((domMul q).toGadget (modInterp q)).output x r 0 1 =
      x 0 1 * x 1 1 + (x 0 1 * x 1 0 - r 0) :=
  (congrArg ((domMul q).wireValue (modInterp q) x r) (domMul_out q 1)).trans (domMul_gate q x r 7)

/-! ### The hypotheses of Proposition 5.6 -/

/-- Correctness: the gadget computes the product of the secrets. -/
theorem domMul_implements (q : ℕ) :
    Implements ((domMul q).toGadget (modInterp q)) (addEncoding 2 (ZMod q))
      (addEncoding 2 (ZMod q)) (fun s _ => s 0 * s 1) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  simp only [addEncoding, Fin.sum_univ_two]
  refine (congrArg₂ (· + ·) (domMul_output_zero q x r) (domMul_output_one q x r)).trans ?_
  ring

/-- The gadget has each random value on a wire. -/
theorem domMul_randomOnWires (q : ℕ) : RandomOnWires ((domMul q).toGadget (modInterp q)) :=
  randomOnWires_toGadget _ _ (MaskedCircuit.complete_build _ _ _ _ _ _)

/-- The gadget satisfies Condition 5.2 of Belaïd et al. (CRYPTO 2017). -/
theorem domMul_hasBiaffineOutputs (q : ℕ) :
    HasBiaffineOutputs ((domMul q).toGadget (modInterp q)) := by
  intro j
  fin_cases j
  · refine ⟨fun _ => Matrix.of ![![1, 1], ![0, 0]], fun _ => 0, fun _ => 0,
      fun r => r (0 : Fin 1), fun x r => (domMul_output_zero q x r).trans ?_⟩
    simp [biaffine, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  · refine ⟨fun _ => Matrix.of ![![0, 0], ![1, 1]], fun _ => 0, fun _ => 0,
      fun r => -r (0 : Fin 1), fun x r => (domMul_output_one q x r).trans ?_⟩
    simp [biaffine, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring

section Security

variable {q : ℕ} [NeZero q]

private theorem local_sim (i j : Fin 2) (f : ZMod q → ZMod q → ZMod q) :
    ∃ S : Fin 2 → Finset (Fin 2), (∀ l, (S l).card ≤ 1) ∧
      Simulatable (fun x (_ : Fin 1 → ZMod q) => f (x 0 i) (x 1 j)) S := by
  refine ⟨fun l => {if l = 0 then i else j}, by simp, simulatable_of_pointwise ?_⟩
  intro x x' hx r
  rw [hx 0 i (by simp), hx 1 j (by simp)]

private theorem add_sim (f : (Fin 2 → Fin 2 → ZMod q) → ZMod q) :
    Simulatable (fun x (r : Fin 1 → ZMod q) => f x + r 0) (fun _ => ∅) := by
  apply simulatable_empty_of_isUniform
  refine fun x => isUniform_of_bijective ⟨fun r r' h => ?_, fun y => ⟨fun _ => y - f x, by simp⟩⟩
  funext i
  rw [Subsingleton.elim i 0]
  exact add_left_cancel h

private theorem sub_sim (f : (Fin 2 → Fin 2 → ZMod q) → ZMod q) :
    Simulatable (fun x (r : Fin 1 → ZMod q) => f x - r 0) (fun _ => ∅) := by
  apply simulatable_empty_of_isUniform
  refine fun x => isUniform_of_bijective ⟨fun r r' h => ?_, fun y => ⟨fun _ => f x - y, by simp⟩⟩
  funext i
  rw [Subsingleton.elim i 0]
  exact sub_right_injective h

/-- The simulation of a wire follows from the simulation of a function with the same values. -/
private theorem sim_congr {o o' : (Fin 2 → Fin 2 → ZMod q) → (Fin 1 → ZMod q) → ZMod q}
    {S : Fin 2 → Finset (Fin 2)} (h : ∀ x r, o x r = o' x r) (h' : Simulatable o' S) :
    Simulatable o S := by
  rwa [show o = o' from funext fun x => funext fun r => h x r]

private theorem gate_sim (j : Fin 8) :
    ∃ S : Fin 2 → Finset (Fin 2), (∀ l, (S l).card ≤ 1) ∧
      Simulatable (fun x (r : Fin 1 → ZMod q) =>
        domMulGates (· + ·) (· - ·) (· * ·) x (r 0) j) S := by
  fin_cases j
  · exact local_sim 0 0 (· * ·)
  · exact local_sim 0 1 (· * ·)
  · exact local_sim 1 0 (· * ·)
  · exact local_sim 1 1 (· * ·)
  · exact ⟨fun _ => ∅, by simp, add_sim (fun x => x 0 0 * x 1 1)⟩
  · exact ⟨fun _ => ∅, by simp, sub_sim (fun x => x 0 1 * x 1 0)⟩
  · exact ⟨fun _ => ∅, by simp, sim_congr (fun x r => (add_assoc _ _ _).symm)
      (add_sim (fun x => x 0 0 * x 1 0 + x 0 0 * x 1 1))⟩
  · exact ⟨fun _ => ∅, by simp, sim_congr (fun x r => (add_sub_assoc _ _ _).symm)
      (sub_sim (fun x => x 0 1 * x 1 1 + x 0 1 * x 1 0))⟩

private theorem input_sim (a : Fin 5) :
    ∃ S : Fin 2 → Finset (Fin 2), (∀ l, (S l).card ≤ 1) ∧
      Simulatable (fun x (r : Fin 1 → ZMod q) => (domMul q).inputVec x r a) S := by
  fin_cases a
  · exact local_sim 0 0 (fun a _ => a)
  · exact local_sim 1 0 (fun a _ => a)
  · exact local_sim 0 0 (fun _ b => b)
  · exact local_sim 0 1 (fun _ b => b)
  · exact ⟨fun _ => ∅, by simp, simulatable_of_pointwise fun _ _ _ _ => rfl⟩

/-- The gadget is SNI for the order one, for `q ≠ 0`. -/
theorem domMul_isSNI (q : ℕ) [NeZero q] : IsSNI ((domMul q).toGadget (modInterp q)) 1 := by
  apply isSNI_one_of_wire
  · rintro (_ | (a | j))
    · exact local_sim 0 0 (fun _ _ => default)
    · exact input_sim a
    · obtain ⟨S, hS, hs⟩ := gate_sim (q := q) j
      exact ⟨S, hS, sim_congr (fun x r => domMul_gate q x r j) hs⟩
  · intro i j
    rw [Subsingleton.elim i 0]
    fin_cases j
    · exact sim_congr (fun x r => (domMul_output_zero q x r).trans (add_assoc _ _ _).symm)
        (add_sim (fun x => x 0 0 * x 1 0 + x 0 0 * x 1 1))
    · exact sim_congr (fun x r => (domMul_output_one q x r).trans (add_sub_assoc _ _ _).symm)
        (sub_sim (fun x => x 0 1 * x 1 1 + x 0 1 * x 1 0))

end Security

/-! ### The comparison with the lower bound -/

/-- For a prime `p`, Proposition 5.6 applied to `domMul p` gives `1 ≤ 1`.

The statement of this theorem is trivial. The proof is the information: it applies
`proposition_5_6` to the hypotheses `domMul_randomOnWires`, `domMul_hasBiaffineOutputs`,
`domMul_implements`, and `domMul_isSNI`. Thus the hypotheses of the proposition hold for a concrete
gadget. -/
theorem proposition_5_6_domMul (p : ℕ) [Fact p.Prime] : (1 + 1) / 2 ≤ (domMul p).randCount :=
  proposition_5_6 (d := 1) (F := ZMod p) (G := (domMul p).toGadget (modInterp p))
    (domMul_randomOnWires p) (domMul_hasBiaffineOutputs p) (domMul_implements p)
    (isLooseNI_of_isNI (domMul_isSNI p).isNI)

/-- Let `q > 1`. A first-order non-interfering multiplication circuit modulo `q` with two shares
needs one random element, and one random element is sufficient (`Masking.MultRandomness.domMul`). -/
theorem niComplexity_mod_one (q : ℕ) [NeZero q] [Fact (1 < q)] :
    niComplexity (ι := Fin 2) (κ := Fin 1) (modInterp q) (addEncoding 2 (ZMod q)) (addEncoding 2 (ZMod q))
      (fun s _ => s 0 * s 1) 1 MaskedCircuit.randCount = 1 := by
  apply le_antisymm
  · have h : IsNIImpl (modInterp q) (addEncoding 2 (ZMod q)) (addEncoding 2 (ZMod q))
        (fun s (_ : Fin 1) => s 0 * s 1) 1 (domMul q) :=
      ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (domMul_buildOk q), domMul_implements q,
        (domMul_isSNI q).isNI⟩
    have h' := minCost_le (cost := MaskedCircuit.randCount) h
    rwa [domMul_randCount, Nat.cast_one] at h'
  · exact le_minCost_iff.mpr fun c h => Nat.cast_le.mpr
      (le_randomness_of_isNI (d := 1) (G := c.toGadget (modInterp q)) h.2.1 h.2.2)

end MultRandomness

end Masking
