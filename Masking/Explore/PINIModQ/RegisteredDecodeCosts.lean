/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredDecode

/-!
# Registered decoder bounds

The comparison stage uses fewer gates and registers than one registered
modular addition for positive share counts.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Prefix

/-- Even omitting the comparison after the rotation, the route through
the modular adder costs more gates, registers and stages at positive n. -/
theorem robustDecodeQ_vs_rotation (n k q : ℕ) (hn : 0 < n) :
    let a := robustRecA2BQ n k q
    let b := robustAddQ n k q
    let c := robustDecodeQ n k q
    c.size < a.size + b.size ∧ c.regCount < a.regCount + b.regCount ∧
    c.randCount + Product.pairs n = a.randCount + b.randCount ∧
    c.depth regCost < a.depth regCost + b.depth regCost := by
  obtain ⟨ga,ra,wa,da⟩ := robustRecA2BQ_cost n k q
  obtain ⟨gb,rb,wb,db⟩ := robustAddQ_cost n k q
  obtain ⟨gc,rc,wc,dc⟩ := robustDecodeQ_cost n k q
  dsimp only
  rw [gc,rc,wc,dc,ga,ra,wa,da,gb,rb,wb,db,ite_eq_right hn.ne',ite_eq_right hn.ne']
  simp only [RegSum.size,RegSum.registers,RegSum.words,RegSum.depth,addWords,Nat.add_mul]
  exact ⟨by omega,by omega,by ring,by omega⟩

private theorem overhead (n k : ℕ) :
    2*addGates n k + 8*n ≤ 50*ksRounds k*n^2 ∧
    2*addRegs n k ≤ 24*ksRounds k*n^2 ∧
    2*addWords n k ≤ 2*ksRounds k*n^2 := by
  have a : 2*addGates n k + 8*n + 2*ksRounds k*n = 36*ksRounds k*n^2 + 16*n := by
    cases n <;> simp [addGates,gates]
    ring
  have b : 2*addRegs n k = 16*ksRounds k*n^2 + (4*ksRounds k+4)*n := by
    cases n <;> simp [addRegs,regs]
    ring
  have j := one_le_ksRounds k
  have h := Nat.le_mul_of_pos_left n j
  have s := Nat.mul_le_mul_left (ksRounds k) (show n ≤ n^2 from Nat.le_self_pow (by decide) _)
  have e : 2*Product.pairs n ≤ n^2 := by
    have := Nat.mul_le_mul_left n (show n-1 ≤ n by omega)
    rw [pow_two]
    unfold Product.pairs
    omega
  have w := Nat.mul_le_mul_left (ksRounds k) e
  rw [Nat.mul_left_comm] at w
  simp only [addWords,Nat.add_mul,Nat.mul_assoc] at a b ⊢
  omega

/-- Upper bounds on all three counts for all widths, including empty sharings. -/
theorem robustDecodeQ_le (n k q : ℕ) :
    let c := robustDecodeQ n k q
    c.size ≤ 156*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 80*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ 7*n^2*(Nat.clog 2 k+1) := by
  obtain ⟨g,r,w,_⟩ := robustDecodeQ_cost n k q
  obtain ⟨ga,ra,wa⟩ := RegInterval.upper n k
  obtain ⟨gb,rb,wb⟩ := overhead n k
  dsimp only
  rw [g,r,w]
  have bound (a b : ℕ) : a*ksRounds k*n^2 + b*ksRounds k*n^2 ≤
      (a+b)*n^2*(Nat.clog 2 k+1) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (PINIJoined.ksRounds_le_clog_succ k))
    exact le_of_eq (by ring)
  exact ⟨(Nat.add_le_add ga gb).trans (bound 106 50),
    (Nat.add_le_add ra rb).trans (bound 56 24), (Nat.add_le_add wa wb).trans (bound 5 2)⟩

end Masking.PINIModQ
