/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.IntervalTree
public import Masking.Explore.PINIMixed.IndexedMarks

/-!
# Arithmetic to Boolean conversion on adjacent share intervals

One registered circuit performs all subtree computations. The four
resource counts include every stage from the raw inputs to the outputs.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline PINIConv.Rec

/-- Gate count of the interval tree, including the short leaf delays. -/
def intervalGates (n k : ℕ) := Interval.count (Merge.gates k) n k (Nat.clog 2 n)

/-- Register count of the interval tree. -/
def intervalRegs (n k : ℕ) := Interval.count (Merge.regs k) n k (Nat.clog 2 n)

/-- Declared random words of the interval tree. -/
def intervalWords (n k : ℕ) := treeSum (Merge.words k) n

/-- Convert each half on its own share indices and merge on their union. -/
abbrev robustRecA2B (n k : ℕ) : RegisteredConversion n k :=
  (Interval.convert n k (0 : Fin 1)).box.stage.indexedCircuit

/-- The lookup table records precisely the explicit register operations. -/
theorem robustRecA2B_marks (n k : ℕ) :
    (robustRecA2B n k).isReg = isRegGate (robustRecA2B n k).program :=
  Stage.indexMarks_eq _

/-- Each declared input occurs and every output wire exists. -/
theorem robustRecA2B_valid (n k : ℕ) :
    (robustRecA2B n k).WellFormed ∧ (robustRecA2B n k).Complete :=
  (Interval.convert n k (0 : Fin 1)).box.stage.valid

/-- On each tape the output XOR equals the arithmetic input sum. -/
theorem robustRecA2B_implements (n k : ℕ) :
    Implements ((robustRecA2B n k).toGadget (regInterp (wordInterp k)))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  let A := (Interval.convert n k (0 : Fin 1)).box
  exact (congrArg xorSum (A.stage.output x r 0)).trans (A.correct x r 0)

/-- Glitch-robust PINI holds for the actual program at every order. -/
theorem robustRecA2B_isRobustPINI (n k t : ℕ) :
    IsRobustPINI ((robustRecA2B n k).toGadget (regInterp (wordInterp k)))
      (robustRecA2B n k).glitchExt t := by
  rw [robustRecA2B,Stage.indexedCircuit_eq]
  exact (Interval.convert n k (0 : Fin 1)).box.stage.secure t

/-- The arithmetic input is private against fewer probes than shares. -/
theorem robustRecA2B_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure ((robustRecA2B (n+1) k).toGadget (regInterp (wordInterp k)))
      (robustRecA2B (n+1) k).glitchExt (addEncoding (n+1) (BitVec k)) n :=
  (robustRecA2B_isRobustPINI (n+1) k n).isRobustProbingSecure (addEncoding_isPrivate n _)

/-- Exact costs, with zero depth for the empty tree. -/
theorem robustRecA2B_cost (n k : ℕ) :
    (robustRecA2B n k).size = intervalGates n k ∧
    (robustRecA2B n k).regCount = intervalRegs n k ∧
    (robustRecA2B n k).randCount = intervalWords n k ∧
    (robustRecA2B n k).depth regCost = treeDepth n k := by
  rw [robustRecA2B,Stage.indexedCircuit_eq]
  have h := (Interval.convert n k (0 : Fin 1)).box.cost (by decide) (by
    rintro rfl
    simp [Interval.count,Interval.waitCost,treeSum_leaf _ (show 0 < 2 by decide)])
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans ?_⟩
  split
  · rename_i e
    simp [treeDepth,e]
  · rfl

/-- The register depth has a logarithmic factor for each parameter. -/
theorem robustRecA2B_depth_le (n k : ℕ) (hk : 2 ≤ k) :
    (robustRecA2B n k).depth regCost ≤ Nat.clog 2 n * (4 * Nat.clog 2 k) := by
  rw [(robustRecA2B_cost n k).2.2.2,← (robustKsA2B_cost n k).2.2.2]
  exact robustKsA2B_depth_le n k hk

end Masking.PINIMixed
