/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.SumPaths

/-!
# A Boolean sum from arithmetic operands

Add shares at each index before the carry-save conversion. This costs
one local word addition per index per extra operand. The register depth
and the random word count are independent of the number of operands.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline

/-- Select the arithmetic operand by wiring. -/
def Pipeline.TotalPath.wire (n k : ℕ) := (Box.delay n k (0 : Fin 1) 0).stage

/-- The wire stage preserves each arithmetic operand. -/
theorem Pipeline.TotalPath.wire_correct (n k : ℕ) :
    Implements ((wire n k).circuit.toGadget (regInterp (wordInterp k)))
      (addEncoding n (BitVec k)) (addEncoding n (BitVec k)) (fun s => s) := by
  intro x a i
  rw [Subsingleton.elim i 0]
  exact congrArg (addEncoding n (BitVec k)).decode ((wire n k).output x a 0)

/-- Share-wise preaddition followed by one carry-save A2B. -/
abbrev robustArithmeticSum (n k m : ℕ) : RegisteredTotal n k m :=
  TotalPath.compile (TotalPath.wire n k) (addEncoding n (BitVec k))
    (CSA.convert n k (0 : Fin 1)).stage (TotalPath.wire_correct n k) m

/-- Complete layout, explicit marks, sum on every tape, robust PINI at
every order and all four exact costs of the arithmetic-input sum. -/
theorem robustArithmeticSum_spec (n k m : ℕ) :
    TotalSpec (robustArithmeticSum n k m) (addEncoding n (BitVec k))
      ⟨m*n+csaGates n k,csaRegs n k,csaWords n k,csaDepth n k⟩ := by
  let F := TotalPath.wire n k
  let A := (CSA.convert n k (0 : Fin 1)).stage
  have h := robustCsaA2B_implements n k
  have a := robustCsaA2B_cost n k
  rw [robustCsaA2B,Stage.indexedCircuit_eq] at h a
  have e := TotalPath.spec F _ (TotalPath.wire_correct n k) A h m
  have z : F.circuit.size = 0 ∧ F.circuit.regCount = 0 ∧ F.circuit.randCount = 0 ∧
      F.circuit.depth regCost = 0 := by
    obtain ⟨g,q,w,d⟩ := F.cost_exact
    rw [g,q,w,d]
    change n*0 = 0 ∧ n*0 = 0 ∧ 0 = 0 ∧ (if n = 0 then 0 else 0) = 0
    simp
  have eq : totalBudget F.circuit A.circuit m =
      ⟨m*n+csaGates n k,csaRegs n k,csaWords n k,csaDepth n k⟩ := by
    simp only [totalBudget,z.1,z.2.1,z.2.2.1,z.2.2.2,Nat.mul_zero,Nat.zero_add,A,
      a.1,a.2.1,a.2.2.1,a.2.2.2]
  rw [eq] at e
  exact e

/-- The arithmetic operands remain private for every order below the share count. -/
theorem robustArithmeticSum_isRobustProbingSecure (n k m : ℕ) :
    IsRobustProbingSecure ((robustArithmeticSum (n+1) k m).toGadget (regInterp (wordInterp k)))
      (robustArithmeticSum (n+1) k m).glitchExt (addEncoding (n+1) (BitVec k)) n :=
  ((robustArithmeticSum_spec (n+1) k m).2.2.2.2.1 n).isRobustProbingSecure
    (addEncoding_isPrivate n _)

/-- Only the gate bound has a term that depends on m. -/
theorem robustArithmeticSum_le (n k m : ℕ) :
    let c := robustArithmeticSum n k m
    c.size ≤ m*n+66*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 32*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ 3*n^2*(Nat.clog 2 k+1) ∧
    c.depth regCost ≤ 4*(Nat.clog 2 n-1)+2*Nat.clog 2 k+4 := by
  obtain ⟨g,r,w,d⟩ := (robustArithmeticSum_spec n k m).2.2.2.2.2
  obtain ⟨a,b,c,e⟩ := robustCsaA2B_cost n k
  obtain ⟨u,v,h⟩ := robustCsaA2B_le n k
  dsimp only at *
  rw [g,r,w,d,← a,← b,← c,← e]
  exact ⟨Nat.add_le_add_left u _,v,h,robustCsaA2B_depth_le n k⟩

end Masking.PINIMixed
