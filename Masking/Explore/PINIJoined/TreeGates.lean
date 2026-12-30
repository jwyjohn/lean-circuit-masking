/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.TreeTapes

/-!
# Full-order gate ranges with cycle and carry-save programs
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIConv PINILimits PINIMixed

variable {n k : ℕ}

/-- The three cycle witnesses enter the gate comparison at three shares. -/
def cycleGates (n k u : ℕ) :=
  if n = 2 then
    if k = 2 then min u 22 else if k = 3 then min u 84 else if k = 4 then min u 205 else u
  else u

private theorem cycles {a b : ℕ}
    (ha : a ∈ gateCosts false n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
    (hb : b ∈ gateCosts false n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k))) :
    cycleGates n k a ∈ gateCosts false n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) ∧
    cycleGates n k b ∈ gateCosts false n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)) := by
  unfold cycleGates
  split
  next h =>
    subst n
    split
    next h =>
      subst k
      exact ⟨min_mem_cost ha ⟨_,cycleTwo_wellFormed,cycleTwo_implements_a2b,cycleTwo_isPINI,
        cycleTwo_size⟩,min_mem_cost hb ⟨_,cycleTwo_wellFormed,cycleTwo_implements_b2a,
        cycleTwo_isPINI,cycleTwo_size⟩⟩
    split
    next h =>
      subst k
      exact ⟨min_mem_cost ha ⟨_,cycleThree_wellFormed true,cycleThree_implements_a2b,
        cycleThree_isPINI _,cycleThree_size _⟩,min_mem_cost hb ⟨_,cycleThree_wellFormed false,
        cycleThree_implements_b2a,cycleThree_isPINI _,cycleThree_size _⟩⟩
    split
    next h =>
      subst k
      exact ⟨min_mem_cost ha ⟨_,cycleFour_wellFormed true,cycleFour_implements_a2b,
        cycleFour_isPINI _,cycleFour_size _⟩,min_mem_cost hb ⟨_,cycleFour_wellFormed false,
        cycleFour_implements_b2a,cycleFour_isPINI _,cycleFour_size _⟩⟩
    exact ⟨ha,hb⟩
  exact ⟨ha,hb⟩

/-- The gate endpoint of the PINI return path after erasing register gates. -/
def treeGatesA (n k : ℕ) := cycleGates n k
  (min (PINILimits.a2bUpper (n+1) k) (csaGates (n+1) k - csaRegs (n+1) k))

/-- The gate endpoint of the PINI mask path after erasing register gates. -/
def treeGatesB (n k : ℕ) := cycleGates n k
  (min (PINILimits.b2aUpper (n+1) k) (csaMaskGates (n+1) k - csaMaskRegs (n+1) k))

/-- All four gate intervals for two or more bits. The two-share
specialization with the shorter witnesses is in seed_two_share_costs. -/
theorem tree_gates (n : ℕ) (hk : 2 ≤ k) :
    CostRange (gateCosts false n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (n+(n-n/k)) (treeGatesA n k) ∧
    CostRange (gateCosts false n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (n+(n-n/k)) (treeGatesB n k) ∧
    CostRange (gateCosts true n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (2*n) (strongA2BUpper (n+1) k) ∧
    CostRange (gateCosts true n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (2*n) (PINILimits.b2aUpper (n+1) k) := by
  obtain ⟨ca,_,va,_⟩ := (Price.withPair_family (n+1) k).witnesses.1
  obtain ⟨cb,_,vb,sb⟩ := (Price.directB_family (n+1) k).witnesses.1
  obtain ⟨cs,_,vs,ss⟩ := (Price.strongWithPair_family (n+1) k).witnesses.1
  have a : (eraseRegisters (robustCsaA2B (n+1) k)).size =
      csaGates (n+1) k - csaRegs (n+1) k := by
    have := (eraseRegisters_cost _ (robustCsaA2B_marks (n+1) k)).1
    obtain ⟨g,r,_⟩ := robustCsaA2B_cost (n+1) k
    omega
  have b : (eraseRegisters (robustCsaB2A (n+1) k)).size =
      csaMaskGates (n+1) k - csaMaskRegs (n+1) k := by
    have := (eraseRegisters_cost _ (robustCsaB2A_marks (n+1) k)).1
    obtain ⟨g,r,_⟩ := robustCsaB2A_cost (n+1) k
    omega
  have h := cycles (n := n) (k := k)
    (a := min (PINILimits.a2bUpper (n+1) k) (csaGates (n+1) k - csaRegs (n+1) k))
    (b := min (PINILimits.b2aUpper (n+1) k) (csaMaskGates (n+1) k - csaMaskRegs (n+1) k))
    (min_mem_cost ⟨ca,va.wf,va.correct,va.pini n,va.gates⟩
      ⟨_,(eraseRegisters_valid _ (robustCsaA2B_valid _ _)).1,
        eraseRegisters_implements (robustCsaA2B_implements _ _),
        eraseRegisters_isPINI (robustCsaA2B_isRobustPINI _ _ n),a⟩)
    (min_mem_cost ⟨cb,vb.wf,vb.correct,vb.pini n,vb.gates⟩
      ⟨_,(eraseRegisters_valid _ (robustCsaB2A_valid _ _)).1,
        eraseRegisters_implements (robustCsaB2A_implements _ _),
        eraseRegisters_isPINI (robustCsaB2A_isRobustPINI _ _ n),b⟩)
  refine ⟨CostRange.of_mem h.1 ?_,CostRange.of_mem h.2 ?_,
    ⟨⟨cs,vs.wf,vs.correct,ss,vs.gates⟩,strong_a2b_gate_interval n (by omega)⟩,
    ⟨⟨cb,vb.wf,vb.correct,sb,vb.gates⟩,strong_b2a_gate_interval n (by omega)⟩⟩
  · rintro _ ⟨c,hw,hc,hp,rfl⟩
    exact le_size_of_isPINI_a2b c hk hw hc hp
  rintro _ ⟨c,hw,hc,hp,rfl⟩
  exact le_size_of_isPINI_b2a c hk hw hc hp

/-- Both directions have the same SNI gate problem on bits. -/
theorem bit_gate_ranges (n : ℕ) :
    CostRange (gateCosts true n 1 (addEncoding (n+1) (BitVec 1)) (xorEncoding (n+1) 1))
      (2*n) (bitPrice n).1 ∧
    CostRange (gateCosts true n 1 (xorEncoding (n+1) 1) (addEncoding (n+1) (BitVec 1)))
      (2*n) (bitPrice n).1 := by
  rw [← bit_encodings,and_self]
  obtain ⟨c,hw,hc,hs,hg,_⟩ := bit_price n
  refine CostRange.of_mem ⟨c,hw,hc,hs,hg⟩ ?_
  rintro _ ⟨d,hd,hf,ht,rfl⟩
  apply le_size_of_isSNI_a2b d le_rfl hd _ ht
  rw [← bit_encodings]
  exact hf

/-- Neither interval mask returns nor the balanced refresh improve
the gate minima of the earlier families. -/
theorem tree_gate_comparison (n k : ℕ) :
    PINILimits.b2aUpper n k ≤ (pairRecB2A n k).size ∧
    PINILimits.b2aUpper n k ≤ (strongPairB2A n k).size ∧
    strongA2BUpper n k ≤ (balancedPairA2B n k).size ∧
    PINILimits.a2bUpper n k ≤ (balancedPairA2B n k).size := by
  have a : (piniRecB2A n k).size ≤ (pairRecB2A n k).size :=
    not_lt.mp fun h => (pairRecB2A_vs_direct n k).2.1.mp h
  have b : (piniRecB2A n k).size ≤ (strongPairB2A n k).size :=
    not_lt.mp fun h => (strongPairB2A_vs_direct n k).2.1.mp h
  have s : strongA2BUpper n k ≤ (strongPairA2B n k).size :=
    (Price.strongWithPair_family n k).minima.1.2 ⟨_,.inr rfl,rfl⟩
  rw [(balancedPairA2B_cost n k).1]
  refine ⟨(min_le_right _ _).trans a,(min_le_right _ _).trans b,s,le_trans ?_ s⟩
  exact min_le_min_left _ (by rw [(strongSparseA2B_cost n k).1]; omega)

end Masking.PINIJoined
