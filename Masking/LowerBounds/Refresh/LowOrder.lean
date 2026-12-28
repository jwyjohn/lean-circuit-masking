/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.Refresh.Randomness
import Masking.LowerBounds.Refresh.FixedProgram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The lower bound needs the order `n - 1`

`Masking.oneRandRefresh k` is a refresh with three shares. Its output shares are
`0`, `r`, `((x₀ ⊕ r) ⊕ x₁) ⊕ x₂`.
It is correct and 1-SNI for each word size (`Masking.oneRandRefresh_isSNI`). It uses one random word
only. Its first output share is constant.

For words with `k ≥ 1` bits:

* the first output share is not uniform, for each input (`Masking.oneRandRefresh_not_isUniform`);
* the refresh is not 2-SNI (`Masking.oneRandRefresh_not_isSNI`);
* one random word is also necessary for the order 1. Thus the smallest number of random words of a
  1-SNI refresh with three shares is 1 (`Masking.sniComplexity_xorRefresh_three_one`).

Thus, for `n = 3` shares and `k ≥ 1`, the uniformity statement and the lower bound `n - 1` are false
for the order `n - 2`. This file has no such example for a larger number of shares.

For `k = 0` a word has one value only. Then each random variable on words is uniform, and the
refresh is SNI for each order.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits FixedProgram

/-- The program of the refresh with three shares and one random word. The first output share is
the constant 0. The circuit adds the random word to the first share before it adds the other
shares. -/
def oneRandRefreshBody (k : ℕ) : BuildM (wordSignature k) (1 * 3 + 1) (List (List WireId)) := do
  let r ← freshRand (randId 1 3 0)
  let z ← Word.const 0
  let a ← Word.xor (shareId 3 0 0) r
  let a ← Word.xor a (shareId 3 0 1)
  let a ← Word.xor a (shareId 3 0 2)
  pure [[z, r, a]]

/-- The refresh with three shares and one random word. It is 1-SNI for each word size. It is not
2-SNI for words with `k ≥ 1` bits. -/
def oneRandRefresh (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 3 3 :=
  MaskedCircuit.build 1 3 3 1 1 (oneRandRefreshBody k)

theorem oneRandRefresh_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 3 3 1 1 (oneRandRefreshBody k) = true := rfl

/-- The cost is 4 gates: one constant gate and three XOR gates. -/
theorem oneRandRefresh_size (k : ℕ) : (oneRandRefresh k).size = 4 := rfl

/-- The refresh uses one random word. -/
theorem oneRandRefresh_randCount (k : ℕ) : (oneRandRefresh k).randCount = 1 := rfl

variable {k : ℕ}

/-- The values of all wires. The identifiers 0 to 2 are the input shares, 3 is the random word,
4 is the constant 0, and 5 to 7 are the partial sums. -/
private def oneValues (x : Fin 1 → Fin 3 → BitVec k) (ρ : Fin 1 → BitVec k) :
    List (BitVec k) :=
  [x 0 0, x 0 1, x 0 2, ρ 0, 0, x 0 0 ^^^ ρ 0, x 0 0 ^^^ ρ 0 ^^^ x 0 1,
    x 0 0 ^^^ ρ 0 ^^^ x 0 1 ^^^ x 0 2]

private theorem one_values (x : Fin 1 → Fin 3 → BitVec k) (ρ : Fin 1 → BitVec k) :
    Values (oneRandRefreshBody k).run'.2 (Word.inputs x ρ) (oneValues x ρ) := by
  let s := (freshRand (σ := wordSignature k) 3 (BuildState.empty _ 4)).2
  have h : Values s (Word.inputs x ρ) [x 0 0, x 0 1, x 0 2, ρ 0] := by
    refine ⟨rfl, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact Word.valAt_share s x ρ 0 0
    · exact Word.valAt_share s x ρ 0 1
    · exact Word.valAt_share s x ρ 0 2
    · exact Word.valAt_rand s x ρ 0
  have h := h.gate (.const 0) [] rfl (by simp)
  have h := h.gate .xor [0, 3] rfl (by simp)
  have h := h.gate .xor [5, 1] rfl (by simp)
  exact h.gate .xor [6, 2] rfl (by simp)

/-- The output shares of `oneRandRefresh`. -/
theorem oneRandRefresh_output (x : Fin 1 → Fin 3 → BitVec k) (ρ : Fin 1 → BitVec k) :
    ((oneRandRefresh k).toGadget (wordInterp k)).output x ρ 0 =
      ![0, ρ 0, x 0 0 ^^^ ρ 0 ^^^ x 0 1 ^^^ x 0 2] := by
  apply List.ofFn_injective
  exact output_eq (o := 3) (one_values x ρ) (ys := [4, 3, 7]) rfl rfl (by simp [oneValues])

/-- Correctness: the refresh keeps the secret. -/
theorem oneRandRefresh_implements (k : ℕ) :
    Implements ((oneRandRefresh k).toGadget (wordInterp k)) (xorEncoding 3 k) (xorEncoding 3 k)
      (fun s => s) := by
  intro x ρ l
  change Fin 1 → BitVec k at ρ
  obtain rfl : l = 0 := Subsingleton.elim _ _
  refine (congrArg xorSum (oneRandRefresh_output x ρ)).trans ?_
  change _ = xorSum (x 0)
  rw [xorSum_three, xorSum_three]
  change 0 ^^^ (ρ 0 ^^^ (x 0 0 ^^^ ρ 0 ^^^ x 0 1 ^^^ x 0 2)) = _
  have h : 0 ^^^ (ρ 0 ^^^ (x 0 0 ^^^ ρ 0 ^^^ x 0 1 ^^^ x 0 2)) =
      0 ^^^ (x 0 0 ^^^ (x 0 1 ^^^ x 0 2) ^^^ (ρ 0 ^^^ ρ 0)) := by ac_rfl
  rw [h]
  simp

/-! ### The refresh is 1-SNI -/

private theorem simulatable_share (j : Fin 3) :
    Simulatable (fun (x : Fin 1 → Fin 3 → BitVec k) (_ : Fin 1 → BitVec k) => x 0 j)
      (fun _ => {j}) :=
  simulatable_of_pointwise fun _ _ hx _ => hx 0 j (Finset.mem_singleton_self j)

/-- The random word hides a value that does not depend on it. -/
private theorem simulatable_masked
    {obs : (Fin 1 → Fin 3 → BitVec k) → (Fin 1 → BitVec k) → BitVec k}
    (g : (Fin 1 → Fin 3 → BitVec k) → BitVec k) (h : ∀ x ρ, obs x ρ = g x ^^^ ρ 0) :
    Simulatable obs (fun _ => ∅) := by
  apply simulatable_empty_of_isUniform
  intro x
  rw [show obs x = (fun r => g x ^^^ r) ∘ Equiv.funUnique (Fin 1) (BitVec k) from funext (h x)]
  exact (sameDist_comp_equiv _ _).isUniform (isUniform_xor_left (g x))

/-- One wire is simulatable from at most one share. -/
private theorem one_wire (a : WireId) (ha : a < 8) :
    ∃ S : Fin 1 → Finset (Fin 3), (∀ i, (S i).card ≤ 1) ∧
      Simulatable (fun (x : Fin 1 → Fin 3 → BitVec k) ρ => (oneValues x ρ).getD a 0) S := by
  interval_cases a
  · exact ⟨_, fun _ => (Finset.card_singleton _).le, simulatable_share 0⟩
  · exact ⟨_, fun _ => (Finset.card_singleton _).le, simulatable_share 1⟩
  · exact ⟨_, fun _ => (Finset.card_singleton _).le, simulatable_share 2⟩
  · exact ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_of_pointwise fun _ _ _ _ => rfl⟩
  · exact ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_of_pointwise fun _ _ _ _ => rfl⟩
  · exact ⟨_, fun _ => Nat.zero_le _, simulatable_masked (fun x => x 0 0) fun _ _ => rfl⟩
  · refine ⟨_, fun _ => Nat.zero_le _, simulatable_masked (fun x => x 0 0 ^^^ x 0 1) ?_⟩
    intro x ρ
    change x 0 0 ^^^ ρ 0 ^^^ x 0 1 = _
    ac_rfl
  · refine ⟨_, fun _ => Nat.zero_le _, simulatable_masked (fun x => x 0 0 ^^^ x 0 1 ^^^ x 0 2) ?_⟩
    intro x ρ
    change x 0 0 ^^^ ρ 0 ^^^ x 0 1 ^^^ x 0 2 = _
    ac_rfl

/-- One output share is simulatable from no input shares. -/
private theorem one_output (j : Fin 3) :
    Simulatable (fun (x : Fin 1 → Fin 3 → BitVec k) (ρ : Fin 1 → BitVec k) =>
      (![0, ρ 0, x 0 0 ^^^ ρ 0 ^^^ x 0 1 ^^^ x 0 2] : Fin 3 → BitVec k) j) (fun _ => ∅) := by
  fin_cases j
  · exact simulatable_of_pointwise fun _ _ _ _ => rfl
  · exact simulatable_of_pointwise fun _ _ _ _ => rfl
  · refine simulatable_masked (fun x => x 0 0 ^^^ x 0 1 ^^^ x 0 2) ?_
    intro x ρ
    change x 0 0 ^^^ ρ 0 ^^^ x 0 1 ^^^ x 0 2 = _
    ac_rfl

/-- **The refresh with three shares and one random word is 1-SNI** for each word size. -/
theorem oneRandRefresh_isSNI (k : ℕ) :
    IsSNI ((oneRandRefresh k).toGadget (wordInterp k)) 1 := by
  refine isSNI_one_of_wire _ ?_ ?_
  · rintro (_ | w)
    · exact ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_of_pointwise fun _ _ _ _ => rfl⟩
    · have h := fun x ρ => wire_eq (o := 3) (one_values (k := k) x ρ) w
      obtain ⟨S, hS, hs⟩ := one_wire (k := k) (Wire.toId w) (h 0 0).1
      refine ⟨S, hS, ?_⟩
      have e : ((oneRandRefresh k).toGadget (wordInterp k)).wire (some w) =
          fun x ρ => (oneValues x ρ).getD (Wire.toId w) 0 :=
        funext fun x => funext fun ρ => (h x ρ).2
      rw [e]
      exact hs
  · intro l j
    obtain rfl : l = 0 := Subsingleton.elim _ _
    have e : ((oneRandRefresh k).toGadget (wordInterp k)).wire
        (((oneRandRefresh k).toGadget (wordInterp k)).out 0 j) =
        fun x (ρ : Fin 1 → BitVec k) =>
          (![0, ρ 0, x 0 0 ^^^ ρ 0 ^^^ x 0 1 ^^^ x 0 2] : Fin 3 → BitVec k) j :=
      funext fun x => funext fun ρ => congrFun (oneRandRefresh_output x ρ) j
    rw [e]
    exact one_output j

/-! ### The refresh is not uniform -/

/-- For words with `k ≥ 1` bits and for each input, the first output share of `oneRandRefresh` is
not uniform. Thus the uniformity statement `Masking.IsSNI.isUniform_xorRefresh` is false for three
shares and the order 1. -/
theorem oneRandRefresh_not_isUniform (hk : 1 ≤ k) (x : Fin 1 → Fin 3 → BitVec k) :
    ¬ IsUniform (fun ρ => ({0} : Finset (Fin 3)).restrict
      (((oneRandRefresh k).toGadget (wordInterp k)).output x ρ 0)) := by
  intro h
  have hz : count (fun ρ => ({0} : Finset (Fin 3)).restrict
      (((oneRandRefresh k).toGadget (wordInterp k)).output x ρ 0)) (fun _ => 1) = 0 := by
    rw [count_eq_zero_iff]
    intro ρ hρ
    have h₀ := congrFun hρ ⟨0, Finset.mem_singleton_self 0⟩
    have h₁ : (0 : BitVec k) = 1 :=
      (congrFun (oneRandRefresh_output x ρ) 0).symm.trans h₀
    exact Nat.ne_of_gt hk ((BitVec.zero_eq_one_iff k).mp h₁)
  have hc := h fun _ => 1
  rw [hz, Nat.zero_mul] at hc
  exact absurd hc.symm (Fintype.card_pos (α := Fin 1 → BitVec k)).ne'

/-- For words with `k ≥ 1` bits, `oneRandRefresh` is not 2-SNI. The proof uses the lower bound: one
random word is less than two. -/
theorem oneRandRefresh_not_isSNI (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((oneRandRefresh k).toGadget (wordInterp k)) 2 := by
  intro h
  have hr := (oneRandRefresh k).le_randCount_of_xorRefresh hk h (oneRandRefresh_implements k)
  rw [oneRandRefresh_randCount] at hr
  omega

/-- For three shares and the order 1, one random word is sufficient, for each word size. -/
theorem sniComplexity_xorRefresh_three_one_le (k : ℕ) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 3 k) (xorEncoding 3 k)
        (fun s => s) 1 (fun c => c.randCount) ≤ 1 :=
  sniComplexity_le (cost := fun c => c.randCount) (c := oneRandRefresh k) _ _ _ _
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (oneRandRefresh_buildOk k),
      oneRandRefresh_implements k, oneRandRefresh_isSNI k⟩

/-- **The lower bound `n - 1` needs the order `n - 1`.** For three shares, the order 1, and words
with `k ≥ 1` bits, the smallest number of random words is exactly 1. This is less than
`n - 1 = 2`. -/
theorem sniComplexity_xorRefresh_three_one (k : ℕ) (hk : 1 ≤ k) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 3 k) (xorEncoding 3 k)
        (fun s => s) 1 (fun c => c.randCount) = 1 := by
  have : Nontrivial (BitVec k) :=
    ⟨0, 1, fun h => Nat.ne_of_gt hk ((BitVec.zero_eq_one_iff k).mp h)⟩
  refine le_antisymm (sniComplexity_xorRefresh_three_one_le k) (le_minCost_iff.mpr fun c hc => ?_)
  exact_mod_cast c.one_le_randCount_of_isSNI _ hc.2.2 hc.2.1 (xorEncoding_isSurjective 2 k) 0
    (fun v => ⟨fun _ => v, rfl⟩)

end Masking
