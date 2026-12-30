/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RobustCsaSum

/-!
# Resource bounds for full-width carry-save rows

Adjacent lengths differ by at most two stages. Each internal node of
the reduction can therefore charge at most six single-stage row waits
to its two compressors.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix

namespace Pipeline.SumRows
open CSA

/-- One extra operand adds at most one compressor latency. -/
theorem levels_succ (p : ℕ) : levels (p+1) ≤ levels p + 2 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases h : 4 ≤ p
    · rw [levels_split (by omega : 4 ≤ p+1),levels_split h]
      have := ih (p-p/2) (by omega)
      have := levels_mono (show p+1-(p+1)/2 ≤ p-p/2+1 by omega)
      omega
    interval_cases p <;> decide

/-- The external delays charge at most three registers per share per compressor. -/
theorem delays_le (p : ℕ) : delays p ≤ 3*(p-2) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rw [delays.eq_def]
    split
    · have := levels_succ (p/2)
      have := levels_mono (show p-p/2 ≤ p/2+1 by omega)
      have := ih (p/2) (by omega)
      have := ih (p-p/2) (by omega)
      omega
    exact Nat.zero_le _

/-- The charge lies below the cost of m adders. A positive unit saving
gives a strict saving from three operands on. -/
theorem charge_bound {u v b : ℕ} (m : ℕ) (h : u+3*v ≤ b) :
    charge u v b m ≤ m*b ∧ (u+3*v < b → 2 ≤ m → charge u v b m < m*b) := by
  have h1 : count u v (m+1) ≤ (m-1)*(u+3*v) := by
    have hd := Nat.mul_le_mul_left v (delays_le (m+1))
    rw [show m+1-2 = m-1 by omega] at hd
    unfold count
    rw [show m+1-2 = m-1 by omega,Nat.mul_add,mul_left_comm (m-1) 3,
      mul_comm (m-1) v,← mul_assoc,mul_comm 3 v,mul_assoc]
    omega
  have e : m*b = (m-1)*b + min m 1*b := by
    rw [← Nat.add_mul,show m-1 + min m 1 = m by omega]
  rw [charge,e]
  refine ⟨Nat.add_le_add_right (h1.trans (Nat.mul_le_mul_left _ h)) _,fun h' hm =>
    Nat.add_lt_add_right (h1.trans_lt (Nat.mul_lt_mul_of_pos_left h' (by omega))) _⟩

/-- The per-compressor gate and register charges are strictly smaller
at positive share count. A pair exists exactly from two shares on. -/
theorem unit_lt (n k : ℕ) (hn : 0 < n) :
    gates n + 10*n + 3*n < addGates n k ∧ regs n + 4*n + 3*n < addRegs n k ∧
    Product.pairs n + 3*0 ≤ addWords n k ∧ (2 ≤ n → Product.pairs n + 3*0 < addWords n k) := by
  have j := one_le_ksRounds k
  have g : 5*n ≤ gates n := by unfold gates; rw [Nat.mul_comm]; gcongr; omega
  have r : 3*n ≤ regs n := by unfold regs; rw [Nat.mul_comm]; gcongr; omega
  have := Nat.mul_le_mul_right (gates n) (show 2 ≤ 2*ksRounds k by omega)
  have := Nat.mul_le_mul_right (regs n) (show 2 ≤ 2*ksRounds k by omega)
  have := Nat.mul_le_mul_right (Product.pairs n) (show 2 ≤ 2*ksRounds k by omega)
  have := Nat.mul_le_mul_right n (show 11 ≤ 7*ksRounds k+4 by omega)
  have := Nat.mul_le_mul_right n (show 6 ≤ 4*ksRounds k+2 by omega)
  unfold addGates addRegs addWords
  refine ⟨by omega,by omega,by omega,fun h => ?_⟩
  have e : 2*Product.pairs n + n = n^2 := PINIConv.Rec.pairs n
  have : 2*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h
  omega

/-- Joint upper bounds and strict conditions against m independent prefix adders. -/
theorem counts (n k m : ℕ) :
    sumGates n k m ≤ m*addGates n k ∧ sumRegs n k m ≤ m*addRegs n k ∧
    sumWords n k m ≤ m*addWords n k ∧
    (sumGates n k m < m*addGates n k ↔ 0 < n ∧ 2 ≤ m) ∧
    (sumRegs n k m < m*addRegs n k ↔ 0 < n ∧ 2 ≤ m) ∧
    (sumWords n k m < m*addWords n k ↔ 2 ≤ n ∧ 2 ≤ m) := by
  by_cases hn : 0 < n
  · obtain ⟨g,r,w,w'⟩ := unit_lt n k hn
    obtain ⟨hg,lg⟩ := charge_bound m g.le
    obtain ⟨hr,lr⟩ := charge_bound m r.le
    obtain ⟨hw,lw⟩ := charge_bound m w
    refine ⟨hg,hr,hw,?_,?_,?_⟩
    · by_cases hm : 2 ≤ m
      · exact iff_of_true (lg g hm) ⟨hn,hm⟩
      interval_cases m <;> simp [sumGates,charge,count,delays]
    · by_cases hm : 2 ≤ m
      · exact iff_of_true (lr r hm) ⟨hn,hm⟩
      interval_cases m <;> simp [sumRegs,charge,count,delays]
    · by_cases h : 2 ≤ n
      · by_cases hm : 2 ≤ m
        · exact iff_of_true (lw (w' h) hm) ⟨h,hm⟩
        interval_cases m <;> simp [sumWords,charge,count,delays]
      have : n = 1 := by omega
      simp [this,addWords,Product.pairs]
  simp [show n = 0 by omega,sumGates,sumRegs,sumWords,charge,count,addGates,addRegs,
    addWords,gates,regs,Product.pairs]

private theorem adder_le (n k : ℕ) :
    let z := ksRounds k*n^2
    addGates n k ≤ 21*z ∧ addRegs n k ≤ 12*z ∧ addWords n k ≤ z := by
  by_cases h : 2 ≤ n
  · have := add_bounds n k h
    dsimp only at *
    omega
  have := one_le_ksRounds k
  interval_cases n <;> norm_num [addGates,addRegs,addWords,gates,regs,Product.pairs]
  omega

/-- The chain has strictly greater depth from three operands on. -/
theorem chain_depth (k m : ℕ) :
    csaDepth (m+1) k ≤ m*addDepth k ∧ (csaDepth (m+1) k < m*addDepth k ↔ 2 ≤ m) := by
  by_cases hm : 2 ≤ m
  · have hd : 4 ≤ addDepth k := by unfold addDepth; have := one_le_ksRounds k; omega
    have h : levels (m+1) ≤ 2*(m-1) := by
      clear hm
      induction m with
      | zero => decide
      | succ m ih =>
        cases m with
        | zero => decide
        | succ m => have := levels_succ (m+1+1); omega
    have e : m*addDepth k = (m-1)*addDepth k + addDepth k := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    have := Nat.mul_le_mul_left (m-1) hd
    rw [csaDepth,ite_eq_left (by omega)]
    omega
  interval_cases m <;> simp [csaDepth,show levels 2 = 0 by decide]

end Pipeline.SumRows

/-- Linear growth in the number of additions with a quadratic share factor. -/
theorem robustCsaSum_le (n k m : ℕ) :
    let c := robustCsaSum n k m
    c.size ≤ 21*m*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 12*m*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ m*n^2*(Nat.clog 2 k+1) := by
  dsimp only
  obtain ⟨g,q,w,_⟩ := robustCsaSum_cost n k m
  rw [g,q,w]
  obtain ⟨a,b,c,_⟩ := SumRows.counts n k m
  obtain ⟨u,v,z⟩ := SumRows.adder_le n k
  have hj : ksRounds k ≤ Nat.clog 2 k + 1 := by
    unfold ksRounds
    have := Nat.clog_mono_right 2 (Nat.sub_le k 1)
    omega
  have t := Nat.mul_le_mul_right (n^2) hj
  refine ⟨a.trans ((Nat.mul_le_mul_left m (u.trans (Nat.mul_le_mul_left _ t))).trans ?_),
    b.trans ((Nat.mul_le_mul_left m (v.trans (Nat.mul_le_mul_left _ t))).trans ?_),
    c.trans ((Nat.mul_le_mul_left m (z.trans t)).trans ?_)⟩
  all_goals exact le_of_eq (by ring)

end Masking.PINIMixed
