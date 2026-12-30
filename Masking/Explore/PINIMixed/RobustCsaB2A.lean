/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CarryComparison
public import Masking.Explore.PINIMixed.RobustRecB2A

/-!
# Boolean to arithmetic conversion with one prefix addition

Reduce the arithmetic masks to two rows and compress both rows with
the Boolean input. One prefix addition gives the masked sum. The final
registers, refresh and recombination use the masked sum construction.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix
open Product (pairs)
open PINIConv.Rec (treeSum)

namespace Pipeline.CSA

/-- The last three operands require one compressor and one prefix addition. -/
def finish (n k : ℕ) :
    Op n k 3 1 (fun x _ => x 0 + x 1 + x 2)
      (gates n + 10*n + addGates n k) (regs n + 4*n + addRegs n k)
      (pairs n + addWords n k) (2 + addDepth k) :=
  ((compress n k).seq (adder n k)).change (fun x _ => reduce_sum (dec x)) rfl rfl rfl rfl

/-- Gates for one more compressor and delay of the Boolean input. -/
def extraG (n : ℕ) := n*levels n + (gates n + 10*n)

/-- Registers for the extra compressor and the input delay. -/
def extraR (n : ℕ) := n*levels n + (regs n + 4*n)

/-- The mask sum and the input reach one common addition. -/
@[irreducible] def masked (n k : ℕ) (hn : 2 ≤ n) :
    Box n k 2 1 (fun x _ => xorSum (x 0) + ∑ j, x 1 j)
      (csaGates n k + extraG n) (csaRegs n k + extraR n)
      (csaWords n k + pairs n) (csaDepth n k + 2) := by
  let A := build k (1 : Fin 2) n hn
  let D := Box.delay n k (0 : Fin 2) (levels n)
  let sel : Fin 3 → Fin 2 ⊕ Fin 1 := ![.inl 0,.inl 1,.inr 0]
  let P := A.stage.fork D.stage sel (A.depth.trans D.depth.symm)
  let B := finish n k
  refine ⟨P.seq B.stage,?_,?_,?_,?_,?_⟩
  · intro x t j
    let z := splitTape P.r B.stage.r t
    let v := splitTape A.stage.r D.stage.r z.1
    refine (B.correct (P.run x z.1) z.2 j).trans ?_
    change dec (A.stage.run x v.1) 0 + dec (A.stage.run x v.1) 1 +
      xorSum (D.stage.run x v.2 0) = _
    rw [A.correct,D.correct,add_comm]
    rfl
  · change A.stage.g + D.stage.g + B.stage.g = _
    rw [A.size,D.gates,B.gates,csaGates,ite_eq_left hn,extraG]
    omega
  · change A.stage.q + D.stage.q + B.stage.q = _
    rw [A.count,D.regs,B.regs,csaRegs,ite_eq_left hn,extraR]
    omega
  · change A.stage.r + D.stage.r + B.stage.r = _
    rw [A.words,D.words,B.words,csaWords,ite_eq_left hn]
    omega
  · change A.stage.d + B.stage.d = _
    rw [A.depth,B.depth,csaDepth,ite_eq_left hn]
    omega

/-- Direct wiring for zero or one share and a masked sum otherwise. -/
def reverse (n k : ℕ) : Stage n k (Fin 1) (Fin 1) :=
  match n with
  | 0 => (Box.delay 0 k (0 : Fin 1) 0).stage
  | 1 => (Box.delay 1 k (0 : Fin 1) 0).stage
  | m+2 =>
    let F := masked (m+2) k (by omega)
    MaskedSum.stage F.stage (fun x a => F.correct x a 0)

end Pipeline.CSA

/-- A registered B2A that adds the Boolean input to the two mask rows. -/
abbrev robustCsaB2A (n k : ℕ) : RegisteredConversion n k :=
  (CSA.reverse n k).indexedCircuit

/-- All marks agree with the register operations in the program. -/
theorem robustCsaB2A_marks (n k : ℕ) :
    (robustCsaB2A n k).isReg = isRegGate (robustCsaB2A n k).program :=
  Stage.indexMarks_eq _

/-- Every output selects a wire and every input source occurs. -/
theorem robustCsaB2A_valid (n k : ℕ) :
    (robustCsaB2A n k).WellFormed ∧ (robustCsaB2A n k).Complete :=
  (CSA.reverse n k).valid

/-- Each tape gives output shares adding to the Boolean input. -/
theorem robustCsaB2A_implements (n k : ℕ) :
    Implements ((robustCsaB2A n k).toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s) := by
  intro x a i
  rw [Subsingleton.elim i 0]
  refine (congrArg (fun v => ∑ j, v j) ((CSA.reverse n k).output x a 0)).trans ?_
  match n with
  | 0 => exact Finset.sum_empty
  | 1 =>
    change ∑ j : Fin 1, x 0 j = xorSum (x 0)
    simp [xorSum_succ]
  | m+2 =>
    let F := CSA.masked (m+2) k (by omega)
    exact MaskedSum.correct F.stage (fun x r => F.correct x r 0) x (MaskedSum.unpack F.stage a)

/-- Robust PINI holds at every order for the emitted program. -/
theorem robustCsaB2A_isRobustPINI (n k t : ℕ) :
    IsRobustPINI ((robustCsaB2A n k).toGadget (regInterp (wordInterp k)))
      (robustCsaB2A n k).glitchExt t := by
  rw [robustCsaB2A,Stage.indexedCircuit_eq]
  exact (CSA.reverse n k).secure t

/-- The Boolean input is private against fewer extended probes than shares. -/
theorem robustCsaB2A_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure ((robustCsaB2A (n+1) k).toGadget (regInterp (wordInterp k)))
      (robustCsaB2A (n+1) k).glitchExt (xorEncoding (n+1) k) n :=
  (robustCsaB2A_isRobustPINI (n+1) k n).isRobustProbingSecure (xorEncoding_isPrivate n k)

/-- With at least two shares the compressor and refresh add three stages. -/
def csaMaskDepth (n k : ℕ) := if 2 ≤ n then csaDepth n k + 3 else 0

/-- Total gates including the negative mask outputs and the final XOR. -/
def csaMaskGates (n k : ℕ) := if 2 ≤ n then
  n + (n-1) + (csaGates n k + CSA.extraG n) + (n*n+(n-1)) + (n-1)*(1+csaMaskDepth n k)
  else 0

/-- Registers including delayed inputs and masks. -/
def csaMaskRegs (n k : ℕ) := if 2 ≤ n then
  csaRegs n k + CSA.extraR n + n + (n-1)*csaMaskDepth n k else 0

/-- Words for masks, reduction, addition and refresh. -/
def csaMaskWords (n k : ℕ) := if 2 ≤ n then
  (n-1) + (csaWords n k + pairs n + pairs n) else 0

/-- Exact program costs on all share counts. -/
theorem robustCsaB2A_cost (n k : ℕ) :
    (robustCsaB2A n k).size = csaMaskGates n k ∧
    (robustCsaB2A n k).regCount = csaMaskRegs n k ∧
    (robustCsaB2A n k).randCount = csaMaskWords n k ∧
    (robustCsaB2A n k).depth regCost = csaMaskDepth n k := by
  rw [robustCsaB2A,Stage.indexedCircuit_eq]
  obtain ⟨g,q,w,d⟩ := (CSA.reverse n k).cost (by rintro rfl; rfl)
  rw [g,q,w,d]
  clear g q w d
  rcases n with _ | _ | m
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · let F := CSA.masked (m+2) k (by omega)
    rw [ite_eq_right (by omega : m+1+1 ≠ 0)]
    change (MaskedSum.model F.stage).g = _ ∧ (MaskedSum.model F.stage).q = _ ∧
      (MaskedSum.model F.stage).r = _ ∧ (MaskedSum.model F.stage).d = _
    simp only [MaskedSum.model,F.gates,F.regs,F.words,F.depth,csaMaskGates,csaMaskRegs,
      csaMaskWords,csaMaskDepth,ite_eq_left (show 2 ≤ m+1+1 by omega),Nat.zero_add,
      Nat.add_sub_cancel_right,and_self]

/-- The sum of two logarithmic terms bounds the depth from above. -/
theorem robustCsaB2A_depth_le (n k : ℕ) :
    (robustCsaB2A n k).depth regCost ≤ 4*(Nat.clog 2 n-1) + 2*Nat.clog 2 k + 7 := by
  have h := robustCsaA2B_depth_le n k
  rw [(robustCsaA2B_cost n k).2.2.2] at h
  rw [(robustCsaB2A_cost n k).2.2.2,csaMaskDepth]
  split <;> omega

end Masking.PINIMixed
