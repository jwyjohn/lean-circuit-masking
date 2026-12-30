/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CarryTree
public import Masking.Explore.PINIMixed.IntervalBounds

/-!
# Registered A2B with one prefix addition

At two or more shares the final adder takes the two rows from the
carry-save tree. The register depths of the tree and the adder add.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix
open PINIConv.Rec (treeSum)

/-- Gates of the carry-save conversion, including all delays. -/
def csaGates (n k : ℕ) := if 2 ≤ n then treeSum CSA.gateStep n + addGates n k else 0

/-- Registers of the carry-save conversion. -/
def csaRegs (n k : ℕ) := if 2 ≤ n then treeSum CSA.regStep n + addRegs n k else 0

/-- Independent random words of the carry-save conversion. -/
def csaWords (n k : ℕ) := if 2 ≤ n then treeSum CSA.wordStep n + addWords n k else 0

/-- Path depth with weight one on register operations and zero elsewhere. -/
def csaDepth (n k : ℕ) := if 2 ≤ n then CSA.levels n + addDepth k else 0

/-- Convert one selected input of a larger registered program. -/
@[irreducible] def Pipeline.CSA.convert {m : ℕ} (n k : ℕ) (i : Fin m) :
    Box n k m 1 (fun x _ => ∑ j, x i j)
      (csaGates n k) (csaRegs n k) (csaWords n k) (csaDepth n k) := by
  unfold csaGates csaRegs csaWords csaDepth
  split
  · rename_i hn
    let A := CSA.build k i n hn
    let B := adder n k
    refine ⟨A.stage.seq B.stage,?_,congrArg₂ (· + ·) A.size B.gates,
      congrArg₂ (· + ·) A.count B.regs,congrArg₂ (· + ·) A.words B.words,
      congrArg₂ (· + ·) A.depth B.depth⟩
    intro x u j
    let z := splitTape A.stage.r B.stage.r u
    exact (B.correct (A.stage.run x z.1) z.2 j).trans (A.correct x z.1)
  · refine (Box.delay n k i 0).change ?_ (Nat.mul_zero _) (Nat.mul_zero _) rfl rfl
    intro x j
    interval_cases n <;> simp [dec,xorSum_succ]

/-- One A2B register program with an interval reduction and one final adder. -/
abbrev robustCsaA2B (n k : ℕ) : RegisteredConversion n k :=
  (CSA.convert n k (0 : Fin 1)).stage.indexedCircuit

/-- The register marks agree with every explicit register gate. -/
theorem robustCsaA2B_marks (n k : ℕ) :
    (robustCsaA2B n k).isReg = isRegGate (robustCsaA2B n k).program :=
  Stage.indexMarks_eq _

/-- All outputs select wires and all declared sources occur. -/
theorem robustCsaA2B_valid (n k : ℕ) :
    (robustCsaA2B n k).WellFormed ∧ (robustCsaA2B n k).Complete :=
  (CSA.convert n k (0 : Fin 1)).stage.valid

/-- For every tape the output XOR is the sum of the arithmetic inputs. -/
theorem robustCsaA2B_implements (n k : ℕ) :
    Implements ((robustCsaA2B n k).toGadget (regInterp (wordInterp k)))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  let A := CSA.convert n k (0 : Fin 1)
  exact (congrArg xorSum (A.stage.output x r 0)).trans (A.correct x r 0)

/-- All orders use the actual glitch extension of this program. -/
theorem robustCsaA2B_isRobustPINI (n k t : ℕ) :
    IsRobustPINI ((robustCsaA2B n k).toGadget (regInterp (wordInterp k)))
      (robustCsaA2B n k).glitchExt t := by
  rw [robustCsaA2B,Stage.indexedCircuit_eq]
  exact (CSA.convert n k (0 : Fin 1)).stage.secure t

/-- Privacy of an arithmetic input against fewer extended probes than shares. -/
theorem robustCsaA2B_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure ((robustCsaA2B (n+1) k).toGadget (regInterp (wordInterp k)))
      (robustCsaA2B (n+1) k).glitchExt (addEncoding (n+1) (BitVec k)) n :=
  (robustCsaA2B_isRobustPINI (n+1) k n).isRobustProbingSecure (addEncoding_isPrivate n _)

/-- Exact counts and depth of the emitted circuit, including the empty case. -/
theorem robustCsaA2B_cost (n k : ℕ) :
    (robustCsaA2B n k).size = csaGates n k ∧
    (robustCsaA2B n k).regCount = csaRegs n k ∧
    (robustCsaA2B n k).randCount = csaWords n k ∧
    (robustCsaA2B n k).depth regCost = csaDepth n k := by
  rw [robustCsaA2B,Stage.indexedCircuit_eq]
  have h := (CSA.convert n k (0 : Fin 1)).cost (by decide) (by rintro rfl; rfl)
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans ?_⟩
  split
  · subst n; rfl
  · rfl

end Masking.PINIMixed
