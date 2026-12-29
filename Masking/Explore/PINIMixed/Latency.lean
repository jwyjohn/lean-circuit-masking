/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.TableDepth

/-!
# Least register depth of two-share word conversions

Register marks must agree with the operation symbols. The depth is
the maximum register count along any gate path in the program.
-/

@[expose] public section

namespace Masking.PINIMixed

open Pipeline.Table Cslib.Circuits

/-- Mask the table by XOR and decode the inputs by addition. -/
abbrev singleStageA2B (k : ℕ) : RegConversion k := (Pair.a2b.circuitDesign k).circuit

/-- Mask the table by subtraction and decode the inputs by XOR. -/
abbrev singleStageB2A (k : ℕ) : RegConversion k := (Pair.b2a.circuitDesign k).circuit

/-- The two tables use the same number of gates, registers and random words. -/
theorem singleStage_cost (k : ℕ) (c : RegConversion k)
    (hc : c = singleStageA2B k ∨ c = singleStageB2A k) :
    c.size = 23*2^k ∧ c.regCount = 1+2^k ∧ c.randCount = 2^k+1 ∧ latency c = 1 := by
  rcases hc with rfl | rfl
  · exact Pair.a2b.cost k
  · exact Pair.b2a.cost k

/-- The local pad cancels the mask of the selected sum. -/
theorem singleStageA2B_implements (k : ℕ) :
    Implements ((singleStageA2B k).toGadget (regInterp (wordInterp k)))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) := by
  intro x ρ i
  change Fin (words k) → BitVec k at ρ
  rw [Subsingleton.elim i 0,(Pair.a2b.circuitDesign k).output]
  simp [Pair.value,Pair.a2b,Bin.eval,addEncoding,xorEncoding,xorSum_two,
    Fin.sum_univ_two,BitVec.xor_assoc]

/-- Adding the local pad back recovers the XOR. -/
theorem singleStageB2A_implements (k : ℕ) :
    Implements ((singleStageB2A k).toGadget (regInterp (wordInterp k)))
      (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x ρ i
  change Fin (words k) → BitVec k at ρ
  rw [Subsingleton.elim i 0,(Pair.b2a.circuitDesign k).output]
  simp [Pair.value,Pair.b2a,Bin.eval,addEncoding,xorEncoding,xorSum_two,Fin.sum_univ_two]

/-- The address and table have a joint coupling for A2B. -/
theorem singleStageA2B_isRobustPINI (k t : ℕ) :
    IsRobustPINI ((singleStageA2B k).toGadget (regInterp (wordInterp k)))
      (singleStageA2B k).glitchExt t :=
  (Pair.a2b.circuitDesign k).secure t

/-- The address and table have a joint coupling for B2A. -/
theorem singleStageB2A_isRobustPINI (k t : ℕ) :
    IsRobustPINI ((singleStageB2A k).toGadget (regInterp (wordInterp k)))
      (singleStageB2A k).glitchExt t :=
  (Pair.b2a.circuitDesign k).secure t

/-- An explicit register contributes at least one to the maximum depth. -/
theorem one_le_latency_of_regCount {k : ℕ} (c : RegConversion k)
    (hm : c.isReg = isRegGate c.program) (h : 1 ≤ c.regCount) : 1 ≤ latency c := by
  rw [RegisterCircuit.regCount,hm] at h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp h
  have he := (Finset.mem_filter.mp hi).2
  rw [isRegGate_eq] at he
  refine le_trans ?_ (Finset.le_sup (f := gateDepths c.program regCost) (Finset.mem_univ i))
  rw [gateDepths,← Program.lines_eval]
  have hc : regCost (c.program.lines i).op = 1 := ite_eq_left he
  exact hc.ge.trans (Nat.le_add_left _ _)

/-- Circuit requirements shared by both minima. -/
def registeredCosts (k t : ℕ) (a b : Encoding 2 (BitVec k)) (cost : RegConversion k → ℕ) :
    Set ℕ := {w | ∃ c : RegConversion k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
      Implements (c.toGadget (regInterp (wordInterp k))) a b (fun s => s) ∧
      IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t ∧ cost c = w}

/-- Direct wires witness all zero register costs in widths zero and one. -/
theorem direct_costs {k : ℕ} (t : ℕ) (hk : k ≤ 1) (cost : RegConversion k → ℕ)
    (h : cost (Registered.A2B.direct k).circuit = 0) :
    IsLeast (registeredCosts k t (addEncoding 2 (BitVec k)) (xorEncoding 2 k) cost) 0 ∧
    IsLeast (registeredCosts k t (xorEncoding 2 k) (addEncoding 2 (BitVec k)) cost) 0 := by
  let w := Registered.A2B.direct k
  constructor <;>
    refine ⟨⟨w.circuit,w.wellFormed,rfl,?_,w.secure t,h⟩,fun _ _ => Nat.zero_le _⟩ <;>
    intro x ρ i <;>
    change Fin 0 → BitVec k at ρ <;>
    rw [Subsingleton.elim i 0,w.output] <;>
    simp [addEncoding,xorEncoding,xorSum_two,Fin.sum_univ_two,
      add_eq_xor_goubinU (x 0 0) (x 0 1) 0 (by omega),goubinU]

/-- Exact minimum latency of a two-share robust A2B at every positive order. -/
theorem isLeast_latency_isRobustPINI_a2b (k t : ℕ) (ht : 1 ≤ t) :
    IsLeast (registeredCosts k t (addEncoding 2 (BitVec k)) (xorEncoding 2 k) latency)
      (if k ≤ 1 then 0 else 1) := by
  split
  · exact (direct_costs t (by assumption) latency (Registered.A2B.direct k).latency_eq).1
  · let w := Pair.a2b.circuitDesign k
    refine ⟨⟨singleStageA2B k,w.wellFormed,rfl,singleStageA2B_implements k,
      w.secure t,w.latency_eq⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact one_le_latency_of_regCount c hm
      (one_le_regCount_of_isRobustPINI_a2b c _ le_rfl (by omega) hi (hp.mono ht))

/-- Exact minimum latency of a two-share robust B2A at every positive order. -/
theorem isLeast_latency_isRobustPINI_b2a (k t : ℕ) (ht : 1 ≤ t) :
    IsLeast (registeredCosts k t (xorEncoding 2 k) (addEncoding 2 (BitVec k)) latency)
      (if k ≤ 1 then 0 else 1) := by
  split
  · exact (direct_costs t (by assumption) latency (Registered.A2B.direct k).latency_eq).2
  · let w := Pair.b2a.circuitDesign k
    refine ⟨⟨singleStageB2A k,w.wellFormed,rfl,singleStageB2A_implements k,
      w.secure t,w.latency_eq⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact one_le_latency_of_regCount c hm
      (one_le_regCount_of_isRobustPINI_b2a c _ le_rfl (by omega) hi (hp.mono ht))

end Masking.PINIMixed
