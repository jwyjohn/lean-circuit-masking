/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredAdd
public import Masking.Explore.PINIModQ.Costs

/-!
# Resource differences for registered modular addition

Gate counts include registers. The ordinary addition has two constant
gates even on empty sharings. Keep these two gates explicit in the
comparison to avoid a signed subtraction.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Prefix

/-- Polynomial counts for the whole registered addition. -/
theorem RegSum.polynomial (n k : ℕ) :
    RegSum.size n k = (36*ksRounds k+9)*n^2 + 15*n ∧
    RegSum.registers n k = (16*ksRounds k+4)*n^2 + (6*ksRounds k+7)*n := by
  cases n with
  | zero => simp [RegSum.size,RegSum.registers,addGates,addRegs,gates,regs]
  | succ n =>
    simp only [RegSum.size,RegSum.registers,addGates,addRegs,gates,regs,addDepth,
      Nat.add_sub_cancel]
    constructor <;> ring

/-- Extra resources for reduction following one registered word addition. -/
theorem robustAddQ_difference (n k q : ℕ) :
    let c := robustAddQ n k q
    let a := robustKsAdd n k
    c.size = a.size + (addGates n k + gates n + (addDepth k+9)*n) ∧
    c.regCount = a.regCount + (addRegs n k + regs n + (addDepth k+2)*n) ∧
    c.randCount = a.randCount + (2*ksRounds k+1)*Product.pairs n ∧
    c.depth regCost = a.depth regCost + (if n = 0 then 0 else addDepth k+2) := by
  dsimp only
  obtain ⟨g,r,w,d⟩ := robustAddQ_cost n k q
  obtain ⟨a,b,c,e⟩ := robustKsAdd_cost n k
  rw [g,r,w,d,a,b,c,e,RegSum.size,RegSum.registers,RegSum.words,RegSum.depth,addWords]
  exact ⟨by omega,by omega,by ring,by split <;> omega⟩

private theorem pair_pos (n : ℕ) : 0 < Product.pairs n ↔ 2 ≤ n := by
  unfold Product.pairs
  constructor
  · intro h
    by_contra! bad
    rw [show n-1 = 0 by omega, Nat.mul_zero] at h
    omega
  · intro h
    have := Nat.mul_le_mul h (show 1 ≤ n-1 by omega)
    omega

/-- Exact conditions for strict increases over the registered word adder. -/
theorem robustAddQ_vs_robustKsAdd (n k q : ℕ) :
    let c := robustAddQ n k q
    let a := robustKsAdd n k
    (a.size < c.size ↔ 0 < n) ∧ (a.regCount < c.regCount ↔ 0 < n) ∧
    (a.randCount < c.randCount ↔ 2 ≤ n) ∧ (a.depth regCost < c.depth regCost ↔ 0 < n) := by
  dsimp only
  obtain ⟨g,r,w,d⟩ := robustAddQ_difference n k q
  rw [g,r,w,d]
  simp only [lt_add_iff_pos_right,mul_pos_iff_of_pos_left
    (show 0 < 2*ksRounds k+1 by omega),pair_pos]
  cases n with
  | zero => simp [addGates,gates,addRegs,regs]
  | succ n =>
    simp

/-- The exact gate difference from the ordinary modular adder, with its two
constant gates placed on the left. -/
theorem robustAddQ_gate_difference (n k q : ℕ) :
    let j := ksRounds k
    (robustAddQ n k q).size + 2 = (addQ n k q).size +
      (if k ≤ 1 ∨ n ≤ 1 then (29*j+6)*n^2 + (10+2*j)*n
       else (22*j+6)*n^2 + (9+4*j)*n) := by
  dsimp only
  rw [(robustAddQ_cost n k q).1,(RegSum.polynomial n k).1]
  have h := one_le_ksRounds k
  have le : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have e : (ksRounds k - 1)*(7*n^2 - 2*n) + 7*n^2 + 2*ksRounds k*n =
      7*ksRounds k*n^2 + 2*n := by
    have hm : 2*n ≤ 7*n^2 := by omega
    have eq := congrArg (fun x => (ksRounds k-1)*x) (Nat.sub_add_cancel hm)
    have hr := congrArg (fun x => x*(7*n^2)) (Nat.sub_add_cancel h)
    have hr' := congrArg (fun x => x*(2*n)) (Nat.sub_add_cancel h)
    simp only [Nat.mul_add,Nat.add_mul,one_mul] at eq hr hr'
    ring_nf at eq hr hr' ⊢
    omega
  split
  · rename_i small
    rw [(addQ_cost_small n k q small).1,(reduceQ_cost_eq n k q).1]
    ring_nf at e ⊢
    omega
  · rename_i regular
    rw [(addQ_cost n k q (by omega) (by omega)).1]
    ring_nf at e ⊢
    omega

/-- At small widths the registered circuit uses one extra block per round.
At ordinary sizes it saves two blocks per round. -/
theorem robustAddQ_tape_difference (n k q : ℕ) :
    let p := ksRounds k * Product.pairs n
    if k ≤ 1 ∨ n ≤ 1 then (robustAddQ n k q).randCount = (addQ n k q).randCount + p
    else (addQ n k q).randCount = (robustAddQ n k q).randCount + 2*p := by
  dsimp only
  rw [(robustAddQ_cost n k q).2.2.1, RegSum.words, Product.pairs]
  split
  · rename_i small
    rw [(addQ_cost_small n k q small).2,(reduceQ_cost_eq n k q).2]
    ring
  · rw [(addQ_cost n k q (by omega) (by omega)).2]
    ring

/-- Both strict directions against the unregistered modular addition. -/
theorem robustAddQ_vs_addQ (n k q : ℕ) :
    let c := robustAddQ n k q
    let a := addQ n k q
    (a.size < c.size ↔ 0 < n) ∧ (c.size < a.size ↔ n = 0) ∧
    (c.randCount < a.randCount ↔ 2 ≤ n ∧ 2 ≤ k) ∧
    (a.randCount < c.randCount ↔ 2 ≤ n ∧ k ≤ 1) := by
  dsimp only
  have g := robustAddQ_gate_difference n k q
  have w := robustAddQ_tape_difference n k q
  dsimp only at g w
  have pos : 0 < ksRounds k * Product.pairs n ↔ 2 ≤ n :=
    (mul_pos_iff_of_pos_left (show 0 < ksRounds k from one_le_ksRounds k)).trans (pair_pos n)
  have m := Nat.mul_le_mul_right n (show 9 ≤ 10+2*ksRounds k by omega)
  have l := Nat.mul_le_mul_right n (show 9 ≤ 9+4*ksRounds k by omega)
  by_cases h : n = 0
  · subst n
    simp at g w
    omega
  split at g <;> split at w <;> omega

end Masking.PINIModQ
