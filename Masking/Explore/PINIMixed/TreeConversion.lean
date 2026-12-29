/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.ArithmeticTree
public import Masking.Explore.PINIMixed.RegisteredCosts

/-!
# Arithmetic to Boolean conversion in logarithmic depth

The tree uses one fewer addition than leaves for a positive share count.
Each of the missing leaves of a perfect tree costs one delay line.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix

/-- A registered conversion with arbitrary share count. -/
abbrev RegisteredConversion (n k : ℕ) :=
  RegisterCircuit (regSignature (wordSignature k)) (Fin 1) (Fin 1) n n

/-- Gate count including all delay lines and all leaf XORs. -/
def treeGates (n k : ℕ) := Tree.count (n-1) (addGates n k) (n*addDepth k) n (Nat.clog 2 n)

/-- Number of registers including the delay lines. -/
def treeRegs (n k : ℕ) := Tree.count 0 (addRegs n k) (n*addDepth k) n (Nat.clog 2 n)

/-- Total number of random words for all additions. -/
def treeWords (n k : ℕ) := (n-1)*addWords n k

/-- Common depth of all output shares. -/
def treeDepth (n k : ℕ) := Nat.clog 2 n * addDepth k

/-- Convert arithmetic shares to Boolean shares by a balanced addition tree. -/
abbrev robustKsA2B (n k : ℕ) : RegisteredConversion n k :=
  (Tree.convert n k (0 : Fin 1)).stage.circuit

/-- Every declared input and every output has a wire. -/
theorem robustKsA2B_valid (n k : ℕ) :
    (robustKsA2B n k).WellFormed ∧ (robustKsA2B n k).Complete :=
  (Tree.convert n k (0 : Fin 1)).stage.valid

/-- The XOR of the outputs equals the sum of the arithmetic shares. -/
theorem robustKsA2B_implements (n k : ℕ) :
    Implements ((robustKsA2B n k).toGadget (regInterp (wordInterp k)))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  let A := Tree.convert n k (0 : Fin 1)
  exact (congrArg xorSum (A.stage.output x r 0)).trans (A.correct x r 0)

/-- Each order has robust PINI with the actual circuit cones. -/
theorem robustKsA2B_isRobustPINI (n k t : ℕ) :
    IsRobustPINI ((robustKsA2B n k).toGadget (regInterp (wordInterp k)))
      (robustKsA2B n k).glitchExt t :=
  (Tree.convert n k (0 : Fin 1)).stage.secure t

/-- The arithmetic input is private for fewer probes than shares. -/
theorem robustKsA2B_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure ((robustKsA2B (n+1) k).toGadget (regInterp (wordInterp k)))
      (robustKsA2B (n+1) k).glitchExt (addEncoding (n+1) (BitVec k)) n :=
  (robustKsA2B_isRobustPINI (n+1) k n).isRobustProbingSecure (addEncoding_isPrivate n _)

/-- Exact costs for every width and share count. -/
theorem robustKsA2B_cost (n k : ℕ) :
    (robustKsA2B n k).size = treeGates n k ∧
    (robustKsA2B n k).regCount = treeRegs n k ∧
    (robustKsA2B n k).randCount = treeWords n k ∧
    (robustKsA2B n k).depth regCost = treeDepth n k := by
  have h := (Tree.convert n k (0 : Fin 1)).cost (by decide) (by intro h; simp [h, Tree.count])
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans ?_⟩
  split
  · rename_i e
    simp [treeDepth,e]
  · rfl

/-- A logarithmic number of levels of logarithmic depth. -/
theorem robustKsA2B_depth_le (n k : ℕ) (hk : 2 ≤ k) :
    (robustKsA2B n k).depth regCost ≤ Nat.clog 2 n * (4 * Nat.clog 2 k) := by
  rw [(robustKsA2B_cost n k).2.2.2, treeDepth]
  have h := robustKsAdd_depth_le 1 k hk
  rw [(robustKsAdd_cost 1 k).2.2.2, ite_eq_right (by decide)] at h
  exact Nat.mul_le_mul_left _ h

/-- Two leaves cost one zero gate each. No delay line is needed between leaves. -/
theorem robustKsA2B_two (k : ℕ) :
    (robustKsA2B 2 k).size = 70 * ksRounds k + 10 ∧
    (robustKsA2B 2 k).regCount = 36 * ksRounds k + 4 ∧
    (robustKsA2B 2 k).randCount = 2 * ksRounds k ∧
    (robustKsA2B 2 k).depth regCost = 2 * ksRounds k + 2 := by
  obtain ⟨g,q,w,d⟩ := robustKsA2B_cost 2 k
  rw [g,q,w,d]
  norm_num [treeGates, treeRegs, treeWords, treeDepth, Tree.count, show Nat.clog 2 2 = 1 by decide,
    addGates,addRegs,addWords,addDepth,gates,regs,Product.pairs]
  constructor <;> ring

/-- Exact strict comparisons with the registered four-word carry circuit. -/
theorem robustKsA2B_vs_robustA2B (k : ℕ) :
    let c := robustKsA2B 2 k
    let a := robustA2B k
    (c.size < a.size ↔ k = 33 ∨ 39 ≤ k) ∧
    (c.regCount < a.regCount ↔ 86 ≤ k) ∧
    (c.randCount < a.randCount ↔ 2 ≤ k ∧ k ≤ 3) ∧
    (c.depth regCost < latency a ↔ 3 ≤ k) := by
  dsimp only
  obtain ⟨g,q,w,d⟩ := robustKsA2B_two k
  rw [g,q,w,d]
  by_cases h : k ≤ 1
  · obtain ⟨g',q',d',w'⟩ := robustA2B_cost_small k h
    omega
  obtain ⟨g',q',d',w'⟩ := robustA2B_cost k (by omega)
  rw [g',q',w',d']
  generalize hj : ksRounds k = j
  have hi := (prefix_interval k j).mp hj
  by_cases h8 : 8 ≤ j
  · have := width_large_rounds k j hj h8
    omega
  interval_cases j <;> norm_num at hi <;> omega

end Masking.PINIMixed
