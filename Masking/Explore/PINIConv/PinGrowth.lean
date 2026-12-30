/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PinTree
public import Masking.Explore.PINIConv.FoldDepth

/-!
# Unit depth bounds for the eight trees

The pair products retain a serial XOR row in every prefix round.
Balancing the output refresh changes the last increment only.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Heights

variable {n : ℕ}

/-- One root merge already supplies this many word layers. -/
theorem floor_ge (k : ℕ) (hn : 2 ≤ n) : n*ksRounds k ≤ floor n k := by
  rw [(split k hn).1,low,Nat.mul_comm (ksRounds k),Nat.add_mul]
  omega

/-- The common upper endpoint of the four earlier A2B trees also works here. -/
theorem ceiling_le (n k : ℕ) : ceiling n k ≤ UnitDepth.high n k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [(split k hn).2,(UnitDepth.split k hn).2]
      apply Nat.add_le_add (max_le_max (ih _ (by omega)) (ih _ (by omega)))
      unfold high UnitDepth.upper
      rw [Nat.mul_comm (ksRounds k)]
      have := Nat.mul_le_mul_right (ksRounds k) (show n+4 ≤ 2*n+5 by omega)
      omega
    rw [ceiling,UnitDepth.span,dite_eq_right hn]
    exact Nat.zero_le _

end Heights

namespace UnitDepth

open Heights (floor ceiling)

variable {n : ℕ}

/-- The mask tree finishes before the output peak of the interval conversion. -/
theorem masks_ready (k : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 (n-1) < outPeak (pairRecA2B n k) := by
  have h : Nat.clog 2 (n-1) ≤ n-1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n-1)).le
  have a := (Heights.floor_ge k hn).trans (Heights.peak k (by omega : 0 < n))
  have b : n ≤ n*ksRounds k := by simpa using Nat.mul_le_mul_left n (one_le_ksRounds k)
  omega

/-- The balanced final refresh adds at most one layer to the entire circuit. -/
theorem balanced_tail (k : ℕ) (hn : 2 ≤ n) :
    let p := pairRecA2B n k
    let d := p.depth (fun _ => 1)
    let b := (balancedPairA2B n k).depth (fun _ => 1)
    b = max d (outPeak p+1) ∧ b ≤ d+1 ∧ (d < b ↔ outPeak p = d) := by
  dsimp only
  rw [balancedPairA2B_depth n k hn,max_eq_left (masks_ready k hn).le]
  have eq (d p : ℕ) (h : p ≤ d) :
      max d (p+1) ≤ d+1 ∧ (d < max d (p+1) ↔ p = d) := by omega
  exact ⟨rfl,eq _ _ (outPeak_le (pairRecA2B n k))⟩

/-- Recurrence intervals for the two choices of final refresh. -/
theorem pair_bounds (k : ℕ) (hn : 2 ≤ n) :
    let s := (strongPairA2B n k).depth (fun _ => 1)
    let b := (balancedPairA2B n k).depth (fun _ => 1)
    floor n k + (n-1) ≤ s ∧ s ≤ ceiling n k + (n-1) ∧
    floor n k + 1 ≤ b ∧ b ≤ ceiling n k + 1 := by
  dsimp only
  have h : 0 < n := by omega
  rw [(pair_comparison n k h).1,(balanced_tail k hn).1]
  have := Heights.peak k h
  have := outPeak_le (pairRecA2B n k)
  have := (Heights.interval k h).2
  omega

/-- All three interval conversions satisfy the product bound. -/
theorem pair_growth (n k : ℕ) (hn : 2 ≤ n) :
    ProductBound (pairRecA2B n k) ∧ ProductBound (strongPairA2B n k) ∧
      ProductBound (balancedPairA2B n k) := by
  have l := Heights.floor_ge k hn
  have u := (Heights.ceiling_le n k).trans (high_le n k)
  have p := Heights.interval k (show 0 < n by omega)
  have b := pair_bounds k hn
  have g : 27*(n-1)*ksRounds k + (n-1) ≤ 38*n*ksRounds k := by
    have h : n-1 ≤ (n-1)*ksRounds k := by
      simpa using Nat.mul_le_mul_left (n-1) (one_le_ksRounds k)
    exact (Nat.add_le_add_left h _).trans (by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))
  dsimp only at b
  have top := (Nat.add_le_add_right u (n-1)).trans g
  refine ⟨⟨l.trans p.1,p.2.trans ((Nat.le_add_right ..).trans top)⟩,
    ⟨l.trans ((Nat.le_add_right ..).trans b.1),b.2.1.trans top⟩,
    ⟨l.trans ((Nat.le_add_right ..).trans b.2.2.1),b.2.2.2.trans ?_⟩⟩
  exact (Nat.add_le_add_left (show 1 ≤ n-1 by omega) _).trans top

/-- One common interval for all seven requested trees and the balanced variant. -/
theorem all_growth (n k : ℕ) (hn : 2 ≤ n) :
    ∀ f ∈ [recA2B n k,xorRecA2B n k,piniRecA2B n k,sparseRecA2B n k,piniRecB2A n k,
      pairRecA2B n k,strongPairA2B n k,balancedPairA2B n k], ProductBound f := by
  obtain ⟨a,b,c,d,e⟩ := growth n k hn
  obtain ⟨r,s,t⟩ := pair_growth n k hn
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

/-- No fixed pair of coefficients works for any of the eight families. -/
theorem all_obstruction (c d : ℕ) :
    ∃ n k : ℕ, 2 ≤ n ∧
      ∀ f ∈ [recA2B n k,xorRecA2B n k,piniRecA2B n k,sparseRecA2B n k,piniRecB2A n k,
        pairRecA2B n k,strongPairA2B n k,balancedPairA2B n k],
        c*Nat.clog 2 n*(Nat.clog 2 k+1)+d*n < f.depth (fun _ => 1) := by
  obtain ⟨n,k,hn,w⟩ := witness c d
  exact ⟨n,k,hn,fun f hf => w.trans_le (all_growth n k hn f hf).1⟩

end UnitDepth
end Masking.PINIConv
