/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.IntervalComparison
public import Masking.Explore.PINIMixed.BooleanTree

/-!
# Boolean to arithmetic conversion with the interval tree

Convert the arithmetic masks on their own intervals. Delay the Boolean
input to the same depth. The last addition, registered refresh and
recombination use the common masked sum construction.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix
open Product (pairs)

namespace Pipeline.MaskedSum

/-- The masked sum with a balanced conversion of the second argument. -/
@[irreducible] def intervalCore (n k : ℕ) :
    Box n k 2 1 (fun x _ => xorSum (x 0) + ∑ j, x 1 j)
      (n*treeDepth n k + intervalGates n k + addGates n k)
      (n*treeDepth n k + intervalRegs n k + addRegs n k)
      (0 + intervalWords n k + addWords n k) (treeDepth n k + addDepth k) :=
  ((Box.delay n k (0 : Fin 2) (treeDepth n k)).pair
    (Interval.convert n k (1 : Fin 2)).box).seq (adder n k)

/-- Compile the sum and recombination, with no gates at zero shares. -/
def intervalConversion (n k : ℕ) : Stage n k (Fin 1) (Fin 1) :=
  match n with
  | 0 => (Box.delay 0 k (0 : Fin 1) 0).stage
  | m+1 => stage (intervalCore (m+1) k).stage (fun x a => (intervalCore (m+1) k).correct x a 0)

end Pipeline.MaskedSum
open MaskedSum

/-- One explicit register circuit for every share count and width. -/
abbrev robustRecB2A (n k : ℕ) : RegisteredConversion n k :=
  (intervalConversion n k).indexedCircuit

/-- The register marks match the explicit operations at all gates. -/
theorem robustRecB2A_marks (n k : ℕ) :
    (robustRecB2A n k).isReg = isRegGate (robustRecB2A n k).program :=
  Stage.indexMarks_eq _

/-- Every declared source occurs and each output wire exists. -/
theorem robustRecB2A_valid (n k : ℕ) :
    (robustRecB2A n k).WellFormed ∧ (robustRecB2A n k).Complete :=
  (intervalConversion n k).valid

/-- The sum of all arithmetic outputs equals the XOR of the inputs on every tape. -/
theorem robustRecB2A_implements (n k : ℕ) :
    Implements ((robustRecB2A n k).toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s) := by
  intro x a i
  rw [Subsingleton.elim i 0]
  refine (congrArg (fun v => ∑ j, v j) ((intervalConversion n k).output x a 0)).trans ?_
  cases n with
  | zero => exact Finset.sum_empty
  | succ m =>
    let F := intervalCore (m+1) k
    exact correct F.stage (fun x a => F.correct x a 0) x (unpack F.stage a)

/-- Each order uses the actual glitch cones of the combined circuit. -/
theorem robustRecB2A_isRobustPINI (n k t : ℕ) :
    IsRobustPINI ((robustRecB2A n k).toGadget (regInterp (wordInterp k)))
      (robustRecB2A n k).glitchExt t := by
  rw [robustRecB2A,Stage.indexedCircuit_eq]
  exact (intervalConversion n k).secure t

/-- Privacy for Boolean inputs against fewer extended probes than shares. -/
theorem robustRecB2A_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure ((robustRecB2A (n+1) k).toGadget (regInterp (wordInterp k)))
      (robustRecB2A (n+1) k).glitchExt (xorEncoding (n+1) k) n :=
  (robustRecB2A_isRobustPINI (n+1) k n).isRobustProbingSecure (xorEncoding_isPrivate n k)

/-- Gate count including the delay lines, refresh and recombination. -/
def intervalMaskGates (n k : ℕ) := n + (n-1) +
  (n*treeDepth n k + intervalGates n k + addGates n k) +
  (n*n+(n-1)) + (n-1)*(1+maskDepth n k)

/-- Register count including the delayed Boolean shares and mask outputs. -/
def intervalMaskRegs (n k : ℕ) := n*treeDepth n k + intervalRegs n k + addRegs n k +
  n + (n-1)*maskDepth n k

/-- Fresh masks, interval conversion, final addition and pairwise refresh. -/
def intervalMaskWords (n k : ℕ) := (n-1) + (intervalWords n k + addWords n k + pairs n)

/-- Exact program counts and register depth at every share count. -/
theorem robustRecB2A_cost (n k : ℕ) :
    (robustRecB2A n k).size = intervalMaskGates n k ∧
    (robustRecB2A n k).regCount = intervalMaskRegs n k ∧
    (robustRecB2A n k).randCount = intervalMaskWords n k ∧
    (robustRecB2A n k).depth regCost = if n = 0 then 0 else maskDepth n k := by
  rw [robustRecB2A,Stage.indexedCircuit_eq]
  obtain ⟨hg,hq,hw,hd⟩ := (intervalConversion n k).cost (by rintro rfl; rfl)
  rw [hg,hq,hw,hd]
  cases n with
  | zero =>
    simp [intervalConversion,Box.delay,localStage,localModel,intervalMaskGates,intervalMaskRegs,
      intervalMaskWords,intervalGates,intervalRegs,intervalWords,Interval.count,Interval.waitCost,
      PINIConv.Rec.treeSum_leaf _ (show 0 < 2 by decide),addGates,addRegs,addWords,pairs,gates,regs]
  | succ m =>
    let F := intervalCore (m+1) k
    change (model F.stage).g = _ ∧ (model F.stage).q = _ ∧ (model F.stage).r = _ ∧
      (model F.stage).d = maskDepth (m+1) k
    simp only [model,F.gates,F.regs,F.words,F.depth,intervalMaskGates,intervalMaskRegs,
      intervalMaskWords,maskDepth,Nat.zero_add,Nat.add_sub_cancel_right,and_self]

/-- For a positive share count the final addition and refresh add one
prefix latency and one register stage. The empty circuit has depth zero. -/
theorem robustRecB2A_depth_le (n k : ℕ) (hk : 2 ≤ k) :
    (robustRecB2A n k).depth regCost ≤ (Nat.clog 2 n+1)*(4*Nat.clog 2 k)+1 := by
  rw [(robustRecB2A_cost n k).2.2.2,← (robustKsB2A_cost n k).2.2.2]
  exact robustKsB2A_depth_le n k hk

/-- The two conversions save exactly the same number of each resource. -/
theorem robustRecB2A_difference (n k : ℕ) :
    let a := robustRecA2B n k
    let b := robustRecB2A n k
    let x := robustKsA2B n k
    let y := robustKsB2A n k
    b.size + x.size = y.size + a.size ∧ b.regCount + x.regCount = y.regCount + a.regCount ∧
    b.randCount + x.randCount = y.randCount + a.randCount ∧ b.depth regCost = y.depth regCost := by
  dsimp only
  obtain ⟨a,b,c,_⟩ := robustRecA2B_cost n k
  obtain ⟨d,e,f,g⟩ := robustRecB2A_cost n k
  obtain ⟨h,i,j,_⟩ := robustKsA2B_cost n k
  obtain ⟨p,q,r,s⟩ := robustKsB2A_cost n k
  rw [a,b,c,d,e,f,g,h,i,j,p,q,r,s]
  unfold intervalMaskGates intervalMaskRegs intervalMaskWords maskGates maskRegs maskWords
  omega

/-- The exact crossovers coincide with the A2B crossovers. -/
theorem robustRecB2A_vs_robustKsB2A (n k : ℕ) :
    let c := robustRecB2A n k
    let b := robustKsB2A n k
    (c.size < b.size ↔ 2 ≤ n) ∧ (c.regCount < b.regCount ↔ 2 ≤ n) ∧
    (c.randCount < b.randCount ↔ 3 ≤ n) ∧ c.depth regCost = b.depth regCost ∧
    (c.depth regCost < b.depth regCost ↔ False) := by
  obtain ⟨g,q,w,_,_⟩ := robustRecA2B_vs_robustKsA2B n k
  obtain ⟨a,b,c,d⟩ := robustRecB2A_difference n k
  exact ⟨by omega,by omega,by omega,d,iff_false_intro (by rw [d]; exact lt_irrefl _)⟩

end Masking.PINIMixed
