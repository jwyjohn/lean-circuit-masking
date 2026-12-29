/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.Combined

/-! # The frontier of all two-share alternatives for one addition -/

open Masking Masking.PINIMixed Masking.PINIConv Masking.PINIJoined

namespace MaskingTest.Review.P4c

variable {k : ℕ}

/-- Costs of the three direct circuits and all eight by six conversion pairs. -/
def Available (k : ℕ) (p : ℕ × ℕ) : Prop :=
  p ∈ directCosts 2 k ∨
  ∃ B A : ConvCircuit 2 k, (TwoB B ∨ InputChoice B) ∧ (TwoA A ∨ OutputChoice A) ∧
    let N := convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)
    p = (N.gates, N.rands)

private def reps (k : ℕ) := twoWordCost k :: twoGateCost k :: directCosts 2 k

private theorem included {p : ℕ × ℕ} (hp : p ∈ reps k) : Available k p := by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact .inr ⟨goubinB2AOneRand k, goubinA2BOneRand k, .inl (.inr (.inl rfl)), .inl (.inl rfl), rfl⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact .inr ⟨oneWordB2A k, twoGateA k, .inl (.inl rfl), .inl (twoGateA_mem k), rfl⟩
  exact .inl hp

private theorem input_bound {B : ConvCircuit 2 k} (hb : TwoB B ∨ InputChoice B) :
    7 ≤ B.size ∧ 1 ≤ B.randCount := by
  have ha : TwoA (combinedA k) ∨ OutputChoice (combinedA k) := by
    unfold combinedA
    split
    · exact .inr (.inl rfl)
    · exact .inl (.inl rfl)
  have h := (combined_minima k 0 1).2.2
  have g := (h B _ hb ha).1
  have w := (h B (goubinA2BOneRand k) hb (.inl (.inl rfl))).2
  simp only [(convSum_cost _ _ _).1, (convSum_cost _ _ _).2, oneWordB2A_size,
    goubinA2BOneRand_randCount, zero_mul, one_mul, Nat.zero_add] at g w
  omega

private theorem covered {p : ℕ × ℕ} (hp : Available k p) :
    ∃ q ∈ reps k, q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  rcases hp with h | ⟨B,A,hb,ha,rfl⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), le_rfl, le_rfl⟩
  rcases ha with h | h
  · have u := input_bound hb
    have r := two_representatives (B := oneWordB2A k) (.inl rfl) h
    simp only [convAdder_gates, convAdder_rands, oneWordB2A_size, oneWordB2A_randCount,
      Prod.ext_iff, Dominates] at r ⊢
    by_cases hg : (twoGateCost k).1 ≤ 2 * B.size + 2 + A.size ∧
        (twoGateCost k).2 ≤ 2 * B.randCount + A.randCount
    · exact ⟨_, by simp [reps], hg⟩
    exact ⟨twoWordCost k, by simp [reps], by omega⟩
  · have hd := compact_dominates_output (Conv.ofCircuit B) h
    exact ⟨directCost (compactAdd 2 k), by simp [reps, directCosts], hd.1, hd.2.1⟩

/-- The five representatives give exactly the frontier of all 51 choices at every width. -/
theorem full_frontier (k : ℕ) (p : ℕ × ℕ) :
    (Available k p ∧ ∀ q, Available k q → ¬ Dominates q p) ↔
    OnFrontier p (twoWordCost k :: twoGateCost k :: directCosts 2 k) := by
  constructor
  · rintro ⟨hp, h⟩
    obtain ⟨q,hq,a,b⟩ := covered hp
    have e := h q (included hq)
    unfold Dominates at e
    have eq : p = q := Prod.ext (by omega) (by omega)
    exact ⟨eq.symm ▸ hq, fun z hz => h z (included hz)⟩
  · rintro ⟨hp, h⟩
    refine ⟨included hp, fun q hq => ?_⟩
    obtain ⟨z,hz,a,b⟩ := covered hq
    specialize h z hz
    unfold Dominates at *
    omega

end MaskingTest.Review.P4c
