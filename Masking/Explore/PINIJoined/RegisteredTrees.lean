/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.ManyPaths
public import Masking.Explore.PINIJoined.TreeWidths

/-!
# Nine compiled conversion paths

The input and return choices are independent. The cost functions here
use only the parameters of the trees.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed PINIConv Pipeline

/-- Registered conversion families with a common share interface. -/
inductive RegTree where
  /-- Full-width nodes. -/
  | full
  /-- Nodes on adjacent share intervals. -/
  | interval
  /-- Carry-save layers and one prefix addition. -/
  | carry

namespace RegTree

/-- Registered B2A stage. -/
def mask (i : RegTree) (n k : ℕ) : Stage n k (Fin 1) (Fin 1) :=
  match i with
  | full => MaskedSum.conversion n k
  | interval => MaskedSum.intervalConversion n k
  | carry => CSA.reverse n k

/-- Registered A2B stage. -/
def back (i : RegTree) (n k : ℕ) : Stage n k (Fin 1) (Fin 1) :=
  match i with
  | full => (Tree.convert n k (0 : Fin 1)).stage
  | interval => (Interval.convert n k (0 : Fin 1)).box.stage
  | carry => (CSA.convert n k (0 : Fin 1)).stage

/-- Input conversion counts. -/
def before (i : RegTree) (n k : ℕ) : Budget :=
  match i with
  | full => ⟨maskGates n k,maskRegs n k,maskWords n k,if n = 0 then 0 else maskDepth n k⟩
  | interval => ⟨intervalMaskGates n k,intervalMaskRegs n k,intervalMaskWords n k,
      if n = 0 then 0 else maskDepth n k⟩
  | carry => ⟨csaMaskGates n k,csaMaskRegs n k,csaMaskWords n k,csaMaskDepth n k⟩

/-- Return conversion counts. -/
def after (i : RegTree) (n k : ℕ) : Budget :=
  match i with
  | full => ⟨treeGates n k,treeRegs n k,treeWords n k,treeDepth n k⟩
  | interval => ⟨intervalGates n k,intervalRegs n k,intervalWords n k,treeDepth n k⟩
  | carry => ⟨csaGates n k,csaRegs n k,csaWords n k,csaDepth n k⟩

/-- Four exact counts of one conversion. -/
def Counts {n k : ℕ} (c : RegisteredConversion n k) (p : Budget) : Prop :=
  c.size = p.gates ∧ c.regCount = p.regs ∧ c.randCount = p.words ∧ c.depth regCost = p.stages

/-- The three mask choices have the specified semantics and costs. -/
theorem mask_spec (i : RegTree) (n k : ℕ) :
    Many.MaskSpec (i.mask n k) ∧ Counts (i.mask n k).circuit (i.before n k) := by
  unfold Many.MaskSpec
  cases i <;> simp only [mask]
  · exact ⟨robustKsB2A_implements n k,robustKsB2A_cost n k⟩
  · rw [← Stage.indexedCircuit_eq]
    exact ⟨robustRecB2A_implements n k,robustRecB2A_cost n k⟩
  rw [← Stage.indexedCircuit_eq]
  exact ⟨robustCsaB2A_implements n k,robustCsaB2A_cost n k⟩

/-- The three returns have the specified semantics and costs. -/
theorem back_spec (i : RegTree) (n k : ℕ) :
    Many.ReturnSpec (i.back n k) ∧ Counts (i.back n k).circuit (i.after n k) := by
  unfold Many.ReturnSpec
  cases i <;> simp only [back]
  · exact ⟨robustKsA2B_implements n k,robustKsA2B_cost n k⟩
  · rw [← Stage.indexedCircuit_eq]
    exact ⟨robustRecA2B_implements n k,robustRecA2B_cost n k⟩
  rw [← Stage.indexedCircuit_eq]
  exact ⟨robustCsaA2B_implements n k,robustCsaA2B_cost n k⟩

/-- A single program with independent conversion tapes. -/
def path (i j : RegTree) (n k m : ℕ) : ManyCircuit n k (m+1) :=
  (Many.sumStage (i.mask n k) (j.back n k) (i.mask_spec n k).1 m).circuit

/-- Exact resource totals for m additions. -/
def total (i j : RegTree) (n k m : ℕ) : Budget :=
  let b := i.before n k
  let a := j.after n k
  ⟨(m+1)*b.gates+m*n+a.gates,(m+1)*b.regs+a.regs,
    (m+1)*b.words+a.words,b.stages+a.stages⟩

end RegTree

/-- All nine choices realize the specified sum before and after erasure. -/
theorem compiled_sums (i j : RegTree) (n k m : ℕ) :
    let c := i.path j n k m
    CompiledMany c (i.total j n k m) ∧
    Implements (c.toGadget (regInterp (wordInterp k))) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => ∑ u, s u) ∧
    Implements ((eraseRegisters c).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => ∑ u, s u) := by
  obtain ⟨hi,g,q,r,d⟩ := i.mask_spec n k
  obtain ⟨hj,a,b,c,e⟩ := j.back_spec n k
  have h := Many.sum_correct _ _ hi hj m
  refine ⟨?_,h,eraseRegisters_implements h⟩
  have u := Many.sum_cost _ (j.back n k) hi m
  unfold Many.budget at u
  rw [g,q,r,d,a,b,c,e] at u
  exact u

/-- The nine binary specializations have the original compiled certificate. -/
theorem compiled_pairs (i j : RegTree) (n k : ℕ) :
    Compiled (i.path j n k 1) (i.total j n k 1) ∧
    Implements ((i.path j n k 1).toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0 + s 1) := by
  have h := compiled_sums i j n k 1
  refine ⟨h.1,?_⟩
  convert h.2.1 using 1
  funext s _
  exact (Fin.sum_univ_two s).symm

end Masking.PINIJoined
