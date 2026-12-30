/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.SumRows

/-!
# Registered addition of a nonempty family of Boolean sharings

One operand passes through unchanged. For two or more operands one
prefix adder follows the carry-save reduction. The depth is additive
in the logarithms of the operand count and the word width.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix

/-- A registered program on m+1 operands and one output sharing. -/
abbrev RegisteredTotal (n k m : ℕ) :=
  RegisterCircuit (regSignature (wordSignature k)) (Fin (m+1)) (Fin 1) n n

namespace Pipeline.SumRows

/-- Compressor, delay and final adder cost for one resource. -/
def charge (u v b m : ℕ) := count u v (m+1) + min m 1 * b

/-- All gates, including register operations. -/
def sumGates (n k m : ℕ) := charge (gates n + 10*n) n (addGates n k) m

/-- Registers on the full-width rows and in the final adder. -/
def sumRegs (n k m : ℕ) := charge (regs n + 4*n) n (addRegs n k) m

/-- Independent random words in all products. -/
def sumWords (n k m : ℕ) := charge (Product.pairs n) 0 (addWords n k) m

/-- Depth of a real program, including the empty share family. -/
def sumDepth (n k m : ℕ) := if n = 0 then 0 else csaDepth (m+1) k

/-- The last adder receives two full sharings at a common depth. -/
@[irreducible] def total (n k m : ℕ) :
    Op n k (m+1) 1 (fun x _ => ∑ i, x i)
      (sumGates n k m) (sumRegs n k m) (sumWords n k m) (csaDepth (m+1) k) := by
  cases m with
  | zero =>
    refine (Box.delay n k (0 : Fin 1) 0).change (by intro x i; simp [dec]) ?_ ?_ ?_ rfl
    all_goals simp [sumGates,sumRegs,sumWords,charge,count,delays]
  | succ m =>
    let R := build n k (m+2) id (by omega)
    refine (R.box.seq (adder n k)).change (fun x _ => R.total (dec x)) ?_ ?_ ?_ ?_
    all_goals simp [sumGates,sumRegs,sumWords,charge,csaDepth]

end Pipeline.SumRows
open SumRows

/-- A carry-save sum of m+1 Boolean sharings with one Boolean output. -/
abbrev robustCsaSum (n k m : ℕ) : RegisteredTotal n k m :=
  (total n k m).stage.indexedCircuit

/-- Every input is present and every output is a program wire. -/
theorem robustCsaSum_valid (n k m : ℕ) :
    (robustCsaSum n k m).WellFormed ∧ (robustCsaSum n k m).Complete :=
  (total n k m).stage.valid

/-- The extension map stops at the explicit register gates. -/
theorem robustCsaSum_marks (n k m : ℕ) :
    (robustCsaSum n k m).isReg = isRegGate (robustCsaSum n k m).program :=
  Stage.indexMarks_eq _

/-- The decoded output is the sum modulo the word modulus on every tape. -/
theorem robustCsaSum_implements (n k m : ℕ) :
    Implements ((robustCsaSum n k m).toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (xorEncoding n k) (fun s _ => ∑ i, s i) := by
  intro x r i
  let A := total n k m
  exact (congrArg xorSum (A.stage.output x r i)).trans (A.correct x r i)

/-- Robust PINI holds for the actual cones at every order. -/
theorem robustCsaSum_isRobustPINI (n k m t : ℕ) :
    IsRobustPINI ((robustCsaSum n k m).toGadget (regInterp (wordInterp k)))
      (robustCsaSum n k m).glitchExt t := by
  rw [robustCsaSum,Stage.indexedCircuit_eq]
  exact (total n k m).stage.secure t

/-- All Boolean operands are private under fewer probes than shares. -/
theorem robustCsaSum_isRobustProbingSecure (n k m : ℕ) :
    IsRobustProbingSecure ((robustCsaSum (n+1) k m).toGadget (regInterp (wordInterp k)))
      (robustCsaSum (n+1) k m).glitchExt (xorEncoding (n+1) k) n :=
  (robustCsaSum_isRobustPINI (n+1) k m n).isRobustProbingSecure (xorEncoding_isPrivate n k)

/-- The costs include both the alignment delays and the fourth row at each merge. -/
theorem robustCsaSum_cost (n k m : ℕ) :
    let c := robustCsaSum n k m
    c.size = sumGates n k m ∧ c.regCount = sumRegs n k m ∧
    c.randCount = sumWords n k m ∧ c.depth regCost = sumDepth n k m := by
  dsimp only [robustCsaSum]
  rw [Stage.indexedCircuit_eq]
  exact (total n k m).cost (by decide)
    (by rintro rfl; simp [sumGates,charge,SumRows.count,gates,addGates])

/-- The register depth adds a logarithm of the length to a logarithm of the width. -/
theorem robustCsaSum_depth_le (n k m : ℕ) :
    (robustCsaSum n k m).depth regCost ≤
      4*(Nat.clog 2 (m+1)-1) + 2*Nat.clog 2 k + 4 := by
  rw [(robustCsaSum_cost n k m).2.2.2,sumDepth]
  split
  · exact Nat.zero_le _
  rw [← (robustCsaA2B_cost (m+1) k).2.2.2]
  exact robustCsaA2B_depth_le _ _

end Masking.PINIMixed
