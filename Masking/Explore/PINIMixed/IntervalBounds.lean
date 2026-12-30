/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.IntervalCosts

/-!
# Growth of the registered interval tree

The squared block lengths sum to at most twice the square of the
share count. A nontrivial tree already pays for its root product.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix PINIConv.Rec
namespace Pipeline.Interval

/-- Each internal node has at least two shares. -/
theorem moment_bounds (n : ℕ) :
    2*(n-1) ≤ lengths n ∧ 2*lengths n ≤ squares n ∧ squares n ≤ 2*n^2 := by
  have hu := treeSum_le (f := fun i => i^2) (C := 1) (by simp) n
  rw [← and_assoc]
  refine ⟨?_,by simpa [squares] using hu⟩
  clear hu
  unfold squares lengths
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have hl := ih (n/2) (by omega)
      have hr := ih (n-n/2) (by omega)
      have he : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
      rw [treeSum_split id hn,treeSum_split _ hn,id_eq]
      omega
    simp [treeSum_leaf _ (show n < 2 by omega),show n-1 = 0 by omega]

/-- The three counts share one quadratic lower bound. -/
theorem lower (n k : ℕ) (hn : 2 ≤ n) :
    let c := robustRecA2B n k
    ksRounds k * n^2 ≤ 2*c.size ∧ ksRounds k * n^2 ≤ 2*c.regCount ∧
      ksRounds k * n^2 ≤ 2*c.randCount := by
  have hs : n^2 ≤ squares n := by unfold squares; rw [treeSum_split _ hn]; omega
  have u := Nat.mul_le_mul_left (ksRounds k) hs
  have v := Nat.mul_le_mul_left (ksRounds k) (moment_bounds n).2.1
  rw [Nat.mul_left_comm] at v
  have e := totals n k
  simp only [Nat.mul_assoc] at e
  obtain ⟨g,q,w,_⟩ := robustRecA2B_cost n k
  dsimp only
  omega

/-- Upper bounds with the exact number of prefix rounds. -/
theorem upper (n k : ℕ) :
    let c := robustRecA2B n k
    c.size ≤ 38*ksRounds k*n^2 ∧ c.regCount ≤ 20*ksRounds k*n^2 ∧
    c.randCount ≤ 2*ksRounds k*n^2 := by
  by_cases hn : 2 ≤ n
  · have he : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
    have hw : waitCost n k (Nat.clog 2 n) ≤ 2*(ksRounds k*n^2) := by
      have hj := one_le_ksRounds k
      calc
        _ ≤ n * (4*ksRounds k) := Nat.mul_le_mul (min_le_left _ _) (by unfold addDepth; omega)
        _ = 2*(ksRounds k*(2*n)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
    have u := Nat.mul_le_mul_left (ksRounds k) (moment_bounds n).2.2
    have v := Nat.mul_le_mul_left (ksRounds k) (moment_bounds n).2.1
    rw [Nat.mul_left_comm] at v
    rw [Nat.mul_left_comm] at u
    have e := totals n k
    simp only [Nat.mul_assoc] at e
    obtain ⟨g,q,w,_⟩ := robustRecA2B_cost n k
    simp only [Nat.mul_assoc]
    omega
  obtain ⟨g,q,w,_⟩ := robustRecA2B_cost n k
  dsimp only
  rw [g,q,w]
  interval_cases n <;>
    simp [intervalGates,intervalRegs,intervalWords,count,waitCost,treeSum_leaf _ (by decide : 0 < 2),
      treeSum_leaf _ (by decide : 1 < 2)]

/-- Joint size and growth estimates for the three resources. -/
theorem bounds :
    Bounds (fun n k => (robustRecA2B n k).size) 38 ∧
    Bounds (fun n k => (robustRecA2B n k).regCount) 20 ∧
    Bounds (fun n k => (robustRecA2B n k).randCount) 2 :=
  ⟨⟨fun n k => (upper n k).1,fun n k hn => (lower n k hn).1⟩,
    ⟨fun n k => (upper n k).2.1,fun n k hn => (lower n k hn).2.1⟩,
    ⟨fun n k => (upper n k).2.2,fun n k hn => (lower n k hn).2.2⟩⟩

end Pipeline.Interval

/-- Quadratic bounds in shares with a logarithmic width factor. -/
theorem robustRecA2B_le (n k : ℕ) :
    let c := robustRecA2B n k
    c.size ≤ 38*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 20*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ 2*n^2*(Nat.clog 2 k+1) :=
  ⟨Interval.bounds.1.le n k,Interval.bounds.2.1.le n k,Interval.bounds.2.2.le n k⟩

/-- All three counts have quadratic growth at every fixed width. -/
theorem robustRecA2B_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (robustRecA2B n k).size) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustRecA2B n k).regCount) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustRecA2B n k).randCount) (fun n => n^2) :=
  ⟨Interval.bounds.1.quadratic k,Interval.bounds.2.1.quadratic k,Interval.bounds.2.2.quadratic k⟩

/-- Each resource grows logarithmically in width for a fixed nontrivial sharing. -/
theorem robustRecA2B_logarithmic (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (robustRecA2B n k).size) (fun k => Nat.log 2 k) ∧
    IsThetaAtTop (fun k => (robustRecA2B n k).regCount) (fun k => Nat.log 2 k) ∧
    IsThetaAtTop (fun k => (robustRecA2B n k).randCount) (fun k => Nat.log 2 k) :=
  ⟨Interval.bounds.1.logarithmic n hn,Interval.bounds.2.1.logarithmic n hn,
    Interval.bounds.2.2.logarithmic n hn⟩

end Masking.PINIMixed
