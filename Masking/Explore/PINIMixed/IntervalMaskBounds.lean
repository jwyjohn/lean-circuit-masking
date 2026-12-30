/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RobustRecB2A

/-!
# Resource bounds for the registered mask conversion

The extra input and output delays are linear in the product of the
share count and register depth. Bound the height by the share count.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix PINIConv.Rec

namespace Pipeline.Interval

private theorem delays (n k : ℕ) :
    n*treeDepth n k ≤ 4*(ksRounds k*n^2) ∧
    (n-1)*(1+maskDepth n k) ≤ 10*(ksRounds k*n^2) := by
  have hr := one_le_ksRounds k
  have hd : addDepth k ≤ 4*ksRounds k := by unfold addDepth; omega
  have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have ht : n*treeDepth n k ≤ 4*(ksRounds k*n^2) := by
    calc
      _ ≤ n*(n*(4*ksRounds k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hd)
      _ = _ := by ring
  have sn : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have hu := Nat.mul_le_mul_left n (show 1+addDepth k+1 ≤ 6*ksRounds k by omega)
  have hv := Nat.mul_le_mul_left (6*ksRounds k) sn
  rw [Nat.mul_comm n (6*ksRounds k)] at hu
  rw [Nat.mul_assoc 6 _ (n^2)] at hv
  refine ⟨ht,(Nat.mul_le_mul_right _ (Nat.sub_le n 1)).trans ?_⟩
  rw [maskDepth,show 1+(treeDepth n k + addDepth k + 1) =
      treeDepth n k + (1+addDepth k+1) by omega,Nat.mul_add]
  omega

/-- Bounds including the last addition and all delays. -/
theorem maskUpper (n k : ℕ) :
    let c := robustRecB2A n k
    c.size ≤ 78*ksRounds k*n^2 ∧ c.regCount ≤ 47*ksRounds k*n^2 ∧
    c.randCount ≤ 5*ksRounds k*n^2 := by
  obtain ⟨hg,hq,hw,_⟩ := robustRecB2A_cost n k
  obtain ⟨g,q,w,_⟩ := robustRecA2B_cost n k
  have hu := upper n k
  simp only [g,q,w,Nat.mul_assoc] at hu
  have hr := one_le_ksRounds k
  have sn : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have p := Nat.le_mul_of_pos_left (n^2) hr
  have r := Nat.mul_le_mul_left (ksRounds k) sn
  obtain ⟨x,y⟩ := Merge.savings n k
  have a := Nat.mul_le_mul_left (ksRounds k) (Nat.sub_le (18*n^2) n)
  rw [Nat.mul_left_comm (ksRounds k) 18] at a
  unfold Merge.gates at x
  rw [Merge.regs,Nat.mul_add,Nat.mul_left_comm (ksRounds k) 8,
    Nat.mul_left_comm (ksRounds k) 2] at y
  have z := words_eq k n
  unfold Merge.words at z
  obtain ⟨u,v⟩ := delays n k
  have vv := v
  rw [Nat.mul_add] at vv
  have e : 2*Product.pairs n + n = n^2 := pairs n
  simp only [hg,hq,hw,intervalMaskGates,intervalMaskRegs,intervalMaskWords,
    Nat.mul_assoc 78,Nat.mul_assoc 47,Nat.mul_assoc 5,pow_two] at *
  omega

/-- Bounds for each cost function in the common growth interface. -/
theorem maskBounds :
    Bounds (fun n k => (robustRecB2A n k).size) 78 ∧
    Bounds (fun n k => (robustRecB2A n k).regCount) 47 ∧
    Bounds (fun n k => (robustRecB2A n k).randCount) 5 := by
  refine ⟨⟨fun n k => (maskUpper n k).1,?_⟩,⟨fun n k => (maskUpper n k).2.1,?_⟩,
    ⟨fun n k => (maskUpper n k).2.2,?_⟩⟩
  all_goals
    intro n k hn
    have h := lower n k hn
    obtain ⟨a,b,c,_⟩ := robustRecA2B_cost n k
    obtain ⟨x,y,z,_⟩ := robustRecB2A_cost n k
    simp only [a,b,c] at h
    simp only [x,y,z,intervalMaskGates,intervalMaskRegs,intervalMaskWords]
    omega

end Pipeline.Interval

/-- Bounds in terms of the share count and the width alone. -/
theorem robustRecB2A_le (n k : ℕ) :
    let c := robustRecB2A n k
    c.size ≤ 78*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 47*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ 5*n^2*(Nat.clog 2 k+1) :=
  ⟨Interval.maskBounds.1.le n k,Interval.maskBounds.2.1.le n k,Interval.maskBounds.2.2.le n k⟩

/-- Each count grows quadratically with the share count at every fixed width. -/
theorem robustRecB2A_quadratic (k : ℕ) :
    IsThetaAtTop (fun n => (robustRecB2A n k).size) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustRecB2A n k).regCount) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustRecB2A n k).randCount) (fun n => n^2) :=
  ⟨Interval.maskBounds.1.quadratic k,Interval.maskBounds.2.1.quadratic k,
    Interval.maskBounds.2.2.quadratic k⟩

/-- All three counts grow logarithmically with width for at least two shares. -/
theorem robustRecB2A_logarithmic (n : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (robustRecB2A n k).size) (fun k => Nat.log 2 k) ∧
    IsThetaAtTop (fun k => (robustRecB2A n k).regCount) (fun k => Nat.log 2 k) ∧
    IsThetaAtTop (fun k => (robustRecB2A n k).randCount) (fun k => Nat.log 2 k) :=
  ⟨Interval.maskBounds.1.logarithmic n hn,Interval.maskBounds.2.1.logarithmic n hn,
    Interval.maskBounds.2.2.logarithmic n hn⟩

end Masking.PINIMixed
