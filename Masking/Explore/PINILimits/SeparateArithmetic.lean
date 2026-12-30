/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Rows
public import Masking.Explore.PINILimits.Refresh
public import Masking.Explore.A2BCostAlt.SerialProof

/-!
# Arithmetic gates on individual shares

Fix any tape. Each arithmetic gate in the class computes a function of
at most one input share. The other gates may mix both shares. In
particular an arithmetic refresh may precede a Boolean conversion.
-/

@[expose] public section

namespace Masking.PINILimits

open Cslib.Circuits A2BCostAlt PINIConv

variable {k n g : ℕ}

/-- At each arithmetic result one of the input shares can be set to zero. -/
def SingleShare (x : BitVec k → BitVec k → Fin n → BitVec k) :
    {g : ℕ} → Program (wordSignature k) n g → Prop
  | _, .empty => True
  | _, .gate p l => SingleShare x p ∧ (arithmetic l.op = true →
      let f a b := (p.gate l).trace (wordInterp k) (x a b) (.gate (Fin.last _))
      (∀ a b, f a b = f a 0) ∨ (∀ a b, f a b = f 0 b))

/-- The arithmetic gates process one share at a time for each fixed tape. -/
def SeparateArithmetic (c : A2BCircuit k) : Prop :=
  ∀ r, SingleShare (fun a b => c.inputVec (fun _ => ![a,b]) r) c.program

private theorem single_rows {x : BitVec k → BitVec k → Fin n → BitVec k}
    {p : Program (wordSignature k) n g} (h : SingleShare x p) : RowBudget 1 x p := by
  classical
  induction p with
  | empty => trivial
  | gate p l ih =>
    refine ⟨ih h.1, fun ha i => ?_⟩
    rcases h.2 ha with hf | hf <;> dsimp only at hf
    · refine ⟨{fun a => ((p.gate l).trace (wordInterp k) (x a 0)
          (.gate (Fin.last _))).getLsbD i}, by simp, fun a a' b he => ?_⟩
      rw [hf a b, hf a' b]
      exact he _ (Finset.mem_singleton_self _)
    · refine ⟨∅, by simp, fun a a' b _ => ?_⟩
      rw [hf a b, hf a' b]

/-- A fixed zero tape witnesses the row condition. -/
theorem SeparateArithmetic.rows {c : A2BCircuit k} (h : SeparateArithmetic c) :
    HasRowBudget c 1 := ⟨fun _ _ => 0, single_rows (h _)⟩

/-- A correct conversion in this class needs at least twice the ceiling
logarithm of its width minus one gate. -/
theorem two_clog_le_of_separateArithmetic (c : A2BCircuit k) (h : SeparateArithmetic c)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) : 2 * Nat.clog 2 k ≤ c.size + 1 :=
  two_clog_le_of_rowBudget c h.rows hc

private theorem single_of_zero {p : Program (wordSignature k) n g}
    (x : BitVec k → BitVec k → Fin n → BitVec k) (h : countOps p arithmetic = 0) :
    SingleShare x p := by
  induction p with
  | empty => trivial
  | gate p l ih =>
    rw [countOps_gate, Nat.add_eq_zero_iff] at h
    exact ⟨ih h.1, fun ha => by simp [ha] at h⟩

/-- Circuits without arithmetic operations belong to the class. -/
theorem separateArithmetic_of_zero (c : A2BCircuit k) (h : c.countOps arithmetic = 0) :
    SeparateArithmetic c := fun _ => single_of_zero _ h

private theorem single_append {N G : ℕ} (q : Program (wordSignature k) N G)
    (inp : Fin n → Wire N G) (p : Program (wordSignature k) n g)
    (x : BitVec k → BitVec k → Fin N → BitVec k)
    (ha : countOps p arithmetic = 0) (h : SingleShare x q) :
    SingleShare x (appendProgram q inp p) := by
  induction p with
  | empty => exact h
  | gate p l ih =>
    rw [countOps_gate, Nat.add_eq_zero_iff] at ha
    rw [appendProgram, SingleShare]
    refine ⟨ih ha.1, fun e => ?_⟩
    change arithmetic l.op = true at e
    simp [e] at ha

private theorem single_lift {m : ℕ} (p : Program (wordSignature k) n g)
    (x : BitVec k → BitVec k → Fin (n+m) → BitVec k)
    (h : SingleShare (fun a b i => x a b (Fin.castAdd m i)) p) :
    SingleShare x (liftProgram m p) := by
  induction p with
  | empty => trivial
  | gate p l ih =>
    rw [liftProgram, SingleShare]
    refine ⟨ih h.1,fun ha => ?_⟩
    have e (a b : BitVec k) := liftProgram_trace (m := m) (wordInterp k) (p.gate l)
      (x a b) (.gate (Fin.last _))
    simp only [liftProgram, liftWire] at e
    simp only [e]
    exact h.2 ha

/-- A two-gate arithmetic refresh followed by a Boolean program belongs to the class. -/
theorem separateArithmetic_refresh (c : A2BCircuit k) (ha : c.countOps arithmetic = 0) :
    SeparateArithmetic (seqCircuit c (addRefreshTwo k) (addRefreshTwo_wellFormed k)) := by
  intro r
  let q := addRefreshTwo k
  let d := seqCircuit c q (addRefreshTwo_wellFormed k)
  have e : (fun a b i => d.inputVec (fun _ => ![a,b]) r (Fin.castAdd c.randCount i)) =
      fun a b => q.inputVec (fun _ => ![a,b]) (seqRand c q r).1 := by
    funext a b
    exact (congrArg (fun f i => f (Fin.castAdd c.randCount i))
      (show d.inputVec (fun _ => ![a,b]) r = seqVec c q (fun _ => ![a,b]) r from
        seqCircuit_inputVec _ _)).trans (seqVec_left _ _)
  refine single_append _ _ c.program _ ha ?_
  apply single_lift
  rw [e]
  generalize (seqRand c q r).1 = t
  change Fin 1 → BitVec k at t
  refine ⟨⟨trivial, fun _ => Or.inl fun a b => ?_⟩, fun _ => Or.inr fun a b => ?_⟩
  · change a + t 0 = a + t 0
    rfl
  · change b - t 0 = b - t 0
    rfl

/-- A 1-SNI and 1-PINI member at every width, with the exact gate count. -/
theorem separateArithmetic_reuse (k : ℕ) :
    let c := seqCircuit (reuse k) (addRefreshTwo k) (addRefreshTwo_wellFormed k)
    SeparateArithmetic c ∧ IsPINIA2B c ∧ IsSNI (c.toGadget (wordInterp k)) 1 ∧
      c.size = (if k ≤ 1 then 0 else Reuse.gates k) + 2 := by
  have h : IsSecureA2B (reuse k) := (reuse_spec k).1
  have hs := refresh_secure_a2b_isSNI h
  refine ⟨separateArithmetic_refresh _ (reuse_spec k).2.2.2.1,
    ⟨seqCircuit_wellFormed _ _ _ h.1,
     seqCircuit_implements (wordInterp k) h.2.1 (addRefreshTwo_implements k),
     IsSNI.isPINI_each_order hs 1⟩,hs,?_⟩
  change 2 + (reuse k).size = _
  rw [(reuse_spec k).2.2.1, Nat.add_comm]

end Masking.PINILimits
