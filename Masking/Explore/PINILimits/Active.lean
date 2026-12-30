/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.OneCount

/-!
# Necessary operations at five and six gates

With five gates, every gate must be active. In particular a five-gate
candidate has no constant gate. At least one of its operations must
also lie outside the basis that admits a direct three-bit projection.
-/

@[expose] public section

namespace Masking.PINILimits

open Cslib.Circuits PINIConv PINIJoined

variable {k : ℕ} {c : A2BCircuit k}

/-- Operations left by the five-gate and projection bounds together. -/
def residualOp : WordOp k → Bool
  | .and | .or | .neg | .not => true
  | .shl j => decide (j = 2)
  | .shr j => decide (0 < j ∧ j < k)
  | _ => false

private theorem cover {n g : ℕ} (p : Program (wordSignature k) n g) :
    countOps p outsideLow ≤ countOps p residualOp + countOps p (fun o => !activeOp o) := by
  induction p with
  | empty => exact le_rfl
  | gate p l ih =>
    have h : outsideLow l.op = true → residualOp l.op = true ∨ activeOp l.op = false := by
      generalize l.op = o
      cases o <;> simp [outsideLow,outsideBinary,activeOp,residualOp] <;> omega
    rw [countOps_gate,countOps_gate,countOps_gate,Nat.add_add_add_comm]
    apply Nat.add_le_add ih
    cases a : activeOp l.op <;> cases r : residualOp l.op <;>
      cases t : outsideLow l.op <;> simp [a,r,t] at h ⊢

/-- At size five, both conversions use only active operations and
at least one residual operation. At any size at most size minus five
gates can be constants, copies by shifts or shifts that clear the word. -/
theorem active_constraints (hk : 3 ≤ k) (h : IsPINIB2A c ∨ IsPINIA2B c) :
    5 + c.countOps (fun o => !activeOp o) ≤ c.size ∧
    (c.size ≤ 5 → c.countOps (fun o => !activeOp o) = 0 ∧ 0 < c.countOps residualOp) := by
  have le := h.elim (five_le_active_b2a hk) (five_le_active_a2b hk)
  have e : c.countOps activeOp + c.countOps (fun o => !activeOp o) = c.size :=
    countOps_add_countOps_not _ _
  refine ⟨by omega,fun hg => ⟨by omega,?_⟩⟩
  have t : c.countOps outsideLow ≤ c.countOps residualOp +
      c.countOps (fun o => !activeOp o) := cover c.program
  by_contra! hn
  have z : c.countOps outsideLow = 0 := by omega
  have := h.elim (six_le_size_of_basis_b2a hk z) (six_le_size_of_basis_a2b hk z)
  omega

/-- At width at least three any two-share PINI conversion in the basis
without residual operations needs six gates. Constants are arbitrary. -/
theorem six_le_size_of_no_residual (hk : 3 ≤ k) (hz : c.countOps residualOp = 0)
    (h : IsPINIB2A c ∨ IsPINIA2B c) : 6 ≤ c.size := by
  by_contra! he
  have := ((active_constraints hk h).2 (by omega)).2
  omega

/-- The active gate and residual operation restrictions also apply to 1-SNI. -/
theorem strong_active_constraints (hk : 3 ≤ k) (h : IsSNIB2A c ∨ IsSNIA2B c) :
    5 + c.countOps (fun o => !activeOp o) ≤ c.size ∧
    (c.size ≤ 5 → c.countOps (fun o => !activeOp o) = 0 ∧ 0 < c.countOps residualOp) := by
  apply active_constraints hk
  exact h.imp (fun h => ⟨h.1,h.2.1,h.2.2.isPINI_each_order 1⟩)
    (fun h => ⟨h.1,h.2.1,h.2.2.isPINI_each_order 1⟩)

end Masking.PINILimits
