/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.GateIntervals

/-!
# Ratios of the gate interval endpoints

Use integer products to avoid rounding the ratios. Both A2B ratios
grow as n times the number of prefix rounds. For B2A the two
width-independent candidates also bound the ratio.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv PINIConv.Direct

variable {n k m : ℕ}

private theorem root (hm : 2 ≤ m) (k : ℕ) :
    ksRounds k * m^2 ≤ 4 * (ksRounds k * (m * (m-1)/2)) := by
  have h := Rec.pairs m
  have e : 2*m ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hm
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem lowerA (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ksRounds k * m^2 ≤ a2bUpper m k := by
  apply le_min
  · rw [cgvA2B_size,cgvA2BGates,secAddGates_eq _ _ hk]
    have hr : ksRounds k ≤ 3*k := by
      by_cases h : 2 ≤ k
      · have := ksRounds_le k h
        have := Nat.log_le_self 2 k
        omega
      rw [show k = 1 by omega]
      decide
    have h₁ := Nat.mul_le_mul_right (m^2) hr
    have h₂ := Nat.le_mul_of_pos_left (2*(m-1)+3*m^2*k) (show 0 < m-1 by omega)
    rw [Nat.mul_right_comm] at h₁
    omega
  · have h := root_le m hm
    have hl : leftCount m ≤ m*(m-1)/2 := by
      have e := ISW.pairs_count m
      rw [CGV.pairs_length] at e
      unfold pairCount at h
      have : 1 ≤ m*(m-1)/2 := by have := Rec.pairs m; nlinarith
      omega
    have h₁ := Nat.mul_le_mul_left (14 * ksRounds k) h
    have h₂ := (sparseRecA2B_savings m k).1
    rw [piniRecA2B_size_eq,Nat.mul_assoc 14] at h₂
    have h₃ := root hm k
    have h₄ := Nat.le_mul_of_pos_left (m*(m-1)/2) (one_le_ksRounds k)
    rw [Nat.mul_assoc,Nat.mul_assoc] at h₁
    omega

private theorem lowerB (hm : 2 ≤ m) (k : ℕ) :
    ksRounds k * m^2 ≤ (piniRecB2A m k).size := by
  rw [piniRecB2A_size_eq m k hm,Direct.gates_eq,Nat.mul_assoc 14]
  have := root hm k
  omega

/-- Both A2B endpoints lie between one and fifteen times the same quadratic cost. -/
theorem a2b_endpoints (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ksRounds k * m^2 ≤ a2bUpper m k ∧ a2bUpper m k ≤ strongA2BUpper m k ∧
      strongA2BUpper m k ≤ 15 * ksRounds k * m^2 := by
  have he := (strongSparseA2B_cost m k).1
  have h := (sparseRecA2B_savings m k).1
  have hu := Direct.gates.upper m k
  have h₁ := Nat.mul_le_mul_left m (Nat.sub_le m 1)
  rw [← pow_two] at h₁
  have h₂ := Nat.le_mul_of_pos_left (m^2) (one_le_ksRounds k)
  rw [Nat.mul_assoc] at hu
  refine ⟨lowerA hm hk,min_le_min le_rfl (by omega), (min_le_right _ _).trans ?_⟩
  rw [Nat.mul_assoc]
  omega

/-- The direct B2A tree has matching upper and lower growth before the cap. -/
theorem b2a_endpoints (hm : 2 ≤ m) (k : ℕ) :
    min (b2aCap m) (ksRounds k * m^2) ≤ b2aUpper m k ∧
      b2aUpper m k ≤ min (b2aCap m) (27 * ksRounds k * m^2) := by
  have hu := Rec.bGateBounds.upper m k
  have he := (piniRecB2A_savings m k).2.1
  exact ⟨min_le_min le_rfl (lowerB hm k),min_le_min le_rfl (by omega)⟩

/-- With either lower endpoint l, the A2B ratio has growth n times the
round count. The B2A ratio has the additional cap b2aCap (n+1) divided by l. -/
theorem gate_ratios (hn : 1 ≤ n) (hk : 1 ≤ k) (l : ℕ) (hl : n ≤ l) (hh : l ≤ 2*n) :
    let p := l * (n * ksRounds k)
    p ≤ 2 * a2bUpper (n+1) k ∧ strongA2BUpper (n+1) k ≤ 60 * p ∧
      min (b2aCap (n+1)) p ≤ 2 * b2aUpper (n+1) k ∧
      b2aUpper (n+1) k ≤ 108 * min (b2aCap (n+1)) p := by
  have hm : 2 ≤ n+1 := by omega
  obtain ⟨a,_,b⟩ := a2b_endpoints hm hk
  obtain ⟨c,d⟩ := b2a_endpoints hm k
  have x := Nat.mul_le_mul_right (ksRounds k) (show l*n ≤ 2*(n+1)^2 by nlinarith)
  have y := Nat.mul_le_mul_right (ksRounds k) (show (n+1)^2 ≤ 4*(l*n) by nlinarith)
  rw [Nat.mul_assoc l,Nat.mul_assoc 2,Nat.mul_comm ((n+1)^2)] at x
  rw [Nat.mul_comm ((n+1)^2),Nat.mul_assoc 4,Nat.mul_assoc l] at y
  rw [Nat.mul_assoc 15] at b
  rw [Nat.mul_assoc 27] at d
  dsimp only
  omega

end Masking.PINILimits
