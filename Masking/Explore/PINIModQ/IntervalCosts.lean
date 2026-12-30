/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RobustRecA2B

/-!
# Costs of the registered residue tree

All counts use the same two sums of internal interval lengths and
their squares. The shorter leaves have one additional delay line.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Interval PINIConv.Rec

namespace RegInterval

/-- The exact gate, register and doubled tape counts as functions of the two sums. -/
theorem totals (n k : ℕ) :
    let j := ksRounds k
    let u := wait n k (Nat.clog 2 n)
    intervalQGates n k = (36*j+9)*squares n + 11*lengths n + u ∧
    intervalQRegs n k = (16*j+4)*squares n + (6*j+5)*lengths n + u ∧
    2*intervalQWords n k + (4*j+1)*lengths n = (4*j+1)*squares n := by
  have g := polynomial (gateStep k) (36*ksRounds k+9) 0 0 1 11 (by simp [gateStep]) n
  have r := polynomial (regStep k) (16*ksRounds k+4) 0 0 1 (6*ksRounds k+5)
    (by simp [regStep]) n
  have w := polynomial (wordStep k) (4*ksRounds k+1) (4*ksRounds k+1) 0 2 0 (by
    intro i _
    rw [wordStep, RegSum.words, Product.pairs, Nat.mul_left_comm 2, ← Nat.mul_add, pairs]
    simp) n
  simpa [intervalQGates, intervalQRegs, intervalQWords, count] using And.intro g (And.intro r w)

/-- A leaf and the empty sharing have no cost. -/
theorem small (n k : ℕ) (hn : n ≤ 1) :
    intervalQGates n k = 0 ∧ intervalQRegs n k = 0 ∧ intervalQWords n k = 0 := by
  have e : wait n k (Nat.clog 2 n) = 0 := by interval_cases n <;> simp [wait]
  simp [intervalQGates, intervalQRegs, intervalQWords, count, e, treeSum_leaf _ (show n < 2 by omega)]

/-- Uniform upper estimates with the exact number of prefix rounds. -/
theorem upper (n k : ℕ) :
    intervalQGates n k ≤ 106*ksRounds k*n^2 ∧
    intervalQRegs n k ≤ 56*ksRounds k*n^2 ∧
    intervalQWords n k ≤ 5*ksRounds k*n^2 := by
  by_cases hn : n ≤ 1
  · obtain ⟨a,b,c⟩ := small n k hn
    simp [a,b,c]
  have j := one_le_ksRounds k
  have sq : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have hw : wait n k (Nat.clog 2 n) ≤ 5*(ksRounds k*n^2) := by
    calc
      _ ≤ n * (10 * ksRounds k) := Nat.mul_le_mul (min_le_left _ _)
        (by unfold RegSum.depth Prefix.addDepth; omega)
      _ = 5*(ksRounds k*(2*n)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
  obtain ⟨_,hl,hs⟩ := moment_bounds n
  have ls := Nat.mul_le_mul_left (ksRounds k) hl
  have ss := Nat.mul_le_mul_left (ksRounds k) hs
  rw [Nat.mul_left_comm] at ls ss
  have := Nat.le_mul_of_pos_left (squares n) j
  have e := totals n k
  simp only [Nat.add_mul, Nat.mul_assoc, one_mul] at e ⊢
  omega

/-- The root supplies a common lower bound for all three resources. -/
theorem lower (n k : ℕ) (hn : 2 ≤ n) :
    ksRounds k*n^2 ≤ 2*intervalQGates n k ∧
    ksRounds k*n^2 ≤ 2*intervalQRegs n k ∧
    ksRounds k*n^2 ≤ 2*intervalQWords n k := by
  have hs : n^2 ≤ squares n := by unfold squares; rw [treeSum_split _ hn]; omega
  have h := Nat.mul_le_mul_left (ksRounds k) hs
  have hl := (moment_bounds n).2.1
  have z := Nat.mul_le_mul_left (ksRounds k) hl
  rw [Nat.mul_left_comm] at z
  have e := totals n k
  simp only [Nat.add_mul, Nat.mul_assoc, one_mul] at e
  omega

/-- Growth certificates for gates, registers and words. -/
theorem bounds :
    Bounds intervalQGates 106 ∧ Bounds intervalQRegs 56 ∧ Bounds intervalQWords 5 :=
  ⟨⟨fun n k => (upper n k).1, fun n k h => (lower n k h).1⟩,
    ⟨fun n k => (upper n k).2.1, fun n k h => (lower n k h).2.1⟩,
    ⟨fun n k => (upper n k).2.2, fun n k h => (lower n k h).2.2⟩⟩

end RegInterval

/-- Quadratic upper bounds for all widths, share counts and moduli. -/
theorem robustRecA2BQ_le (n k q : ℕ) :
    let c := robustRecA2BQ n k q
    c.size ≤ 106*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 56*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ 5*n^2*(Nat.clog 2 k+1) := by
  obtain ⟨g,r,w,_⟩ := robustRecA2BQ_cost n k q
  dsimp only
  rw [g,r,w]
  exact ⟨RegInterval.bounds.1.le n k, RegInterval.bounds.2.1.le n k,
    RegInterval.bounds.2.2.le n k⟩

/-- All three counts grow quadratically with the number of shares at each width. -/
theorem robustRecA2BQ_quadratic (k q : ℕ) :
    IsThetaAtTop (fun n => (robustRecA2BQ n k q).size) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustRecA2BQ n k q).regCount) (fun n => n^2) ∧
    IsThetaAtTop (fun n => (robustRecA2BQ n k q).randCount) (fun n => n^2) := by
  simp only [(robustRecA2BQ_cost _ k q).1, (robustRecA2BQ_cost _ k q).2.1,
    (robustRecA2BQ_cost _ k q).2.2.1]
  exact ⟨RegInterval.bounds.1.quadratic k, RegInterval.bounds.2.1.quadratic k,
    RegInterval.bounds.2.2.quadratic k⟩

/-- At each fixed share count above one, all three counts grow logarithmically in width. -/
theorem robustRecA2BQ_logarithmic (n q : ℕ) (hn : 2 ≤ n) :
    IsThetaAtTop (fun k => (robustRecA2BQ n k q).size) (fun k => Nat.log 2 k) ∧
    IsThetaAtTop (fun k => (robustRecA2BQ n k q).regCount) (fun k => Nat.log 2 k) ∧
    IsThetaAtTop (fun k => (robustRecA2BQ n k q).randCount) (fun k => Nat.log 2 k) := by
  simp only [(robustRecA2BQ_cost n _ q).1, (robustRecA2BQ_cost n _ q).2.1,
    (robustRecA2BQ_cost n _ q).2.2.1]
  exact ⟨RegInterval.bounds.1.logarithmic n hn, RegInterval.bounds.2.1.logarithmic n hn,
    RegInterval.bounds.2.2.logarithmic n hn⟩

end Masking.PINIModQ
