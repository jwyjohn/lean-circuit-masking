/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitLimit
public import Masking.Explore.PINIConv.SplitMinima

/-!
# A tape obstruction at a single merge

One distinct port per pair and round at the root already excludes
an additive bound. The proof allows arbitrary sharing of these ports
with the children and the other products.
-/

@[expose] public section

namespace Masking.PINIConv.RoundTape

open PINIMixed.Pipeline

/-- Slots of a single product per round, one slot per unordered pair. -/
abbrev Slots (n k : ℕ) := Fin (ksRounds k) × Fin (n*(n-1)/2)

/-- Number of words needed if these slots are distinct. -/
def need (n k : ℕ) := ksRounds k * (n*(n-1)/2)

/-- The two implementations charge three and two copies at a merge. -/
theorem charges (n k : ℕ) :
    Direct.words k n = 3*need n k ∧ Merge.words k n = 2*need n k := by
  rw [Direct.words_eq,Merge.words,Prefix.addWords,Product.pairs,need]
  constructor <;> ring

/-- The root charge alone suffices, independently of the split. -/
theorem root {g : ℕ → ℕ → ℕ} {n k w : ℕ} (h : Split.Attains g n w)
    (hg : ∀ a b, 0 < a → 0 < b → need (a+b) k ≤ g a b) :
    need n k ≤ w := by
  cases h with
  | leaf h =>
    rw [need,show n-1 = 0 by omega]
    simp
  | node ha hb _ _ => exact (hg _ _ ha hb).trans (Nat.le_add_left _ _)

/-- In the two direct trees and the interval tree the root contains the slots. -/
theorem trees (n k : ℕ) (hn : 2 ≤ n) :
    3*need n k ≤ (piniRecA2B n k).randCount ∧
    3*need n k ≤ (sparseRecA2B n k).randCount ∧
    2*need n k ≤ (pairRecA2B n k).randCount := by
  have h := Nat.mul_le_mul_left (ksRounds k) (Direct.root_le n hn)
  rw [show (sparseRecA2B n k).randCount = (piniRecA2B n k).randCount from rfl,
    piniRecA2B_randCount_eq,(pairRecA2B_cost _ _).2,need,
    Nat.mul_assoc 3,Nat.mul_assoc 2]
  exact ⟨Nat.mul_le_mul_left 3 h,Nat.mul_le_mul_left 3 h,Nat.mul_le_mul_left 2 h⟩

/-- A concrete share count and width violate any proposed additive bound. -/
theorem obstruction (c d : ℕ) :
    ∃ n k : ℕ, 2 ≤ n ∧ c*n^2 + d*n*(Nat.clog 2 k+1) < need n k := by
  let n := 2*(c+2*d+1)+1
  have hn : 2 ≤ n := by unfold n; omega
  obtain ⟨r,h⟩ := UnitDepth.rounds (show 1 ≤ n by omega)
  refine ⟨n,2^n+1,hn,?_⟩
  have p : n*(n-1)/2 = n*(c+2*d+1) := by
    rw [show n-1 = 2*(c+2*d+1) by unfold n; omega,Nat.mul_left_comm,Nat.mul_div_cancel_left _
      (by decide : 0 < 2)]
  rw [need,r,p]
  calc
    _ ≤ c*n^2 + d*n*(2*n) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = n*(n*(c+2*d)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega)) (by omega)

/-- Any port assignment within that bound has a collision, already at the root. -/
theorem collision (c d : ℕ) :
    ∃ n k : ℕ, 2 ≤ n ∧ ∀ w ≤ c*n^2 + d*n*(Nat.clog 2 k+1),
      ∀ assign : Slots n k → Fin w, ∃ i j, i ≠ j ∧ assign i = assign j := by
  obtain ⟨n,k,hn,h⟩ := obstruction c d
  refine ⟨n,k,hn,fun w hw f => ?_⟩
  by_contra! e
  have inj : Function.Injective f := fun i j h => by_contra fun ne => e i j ne h
  have card := Fintype.card_le_of_injective _ inj
  simp only [Slots,Fintype.card_prod,Fintype.card_fin] at card
  exact (not_le_of_gt h) (card.trans hw)

end Masking.PINIConv.RoundTape
