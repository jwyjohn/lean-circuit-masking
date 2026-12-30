/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.CutStage
public import Masking.Explore.PINIModQ.Reciprocal
public import Masking.Explore.PINIModQ.Parity
public import Masking.Explore.PINIModQ.IntervalCosts
public import Masking.Explore.PINIMixed.CarryBounds

/-!
# A carry-save A2B modulo q

All inputs use the working width. The carry-save tree forms the ordinary
sum once. Parallel tests reduce it with one more layer of prefix additions.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIMixed PINIMixed.Pipeline

/-- The carry-save sum and parallel reduction in a single register circuit. -/
abbrev robustCsaA2BQ (n k q : ℕ) : RegisteredConversion n k :=
  (Cuts.program n k q).stage.indexedCircuit

/-- Valid wires and complete source ports. -/
theorem robustCsaA2BQ_valid (n k q : ℕ) :
    (robustCsaA2BQ n k q).WellFormed ∧ (robustCsaA2BQ n k q).Complete :=
  (Cuts.program n k q).stage.valid

/-- The marks identify the register gates exactly. -/
theorem robustCsaA2BQ_marks (n k q : ℕ) :
    (robustCsaA2BQ n k q).isReg = isRegGate (robustCsaA2BQ n k q).program :=
  Stage.indexMarks_eq _

/-- Every order uses the glitch extension of the emitted circuit. -/
theorem robustCsaA2BQ_isRobustPINI (n k q t : ℕ) :
    IsRobustPINI ((robustCsaA2BQ n k q).toGadget (regInterp (wordInterp k)))
      (robustCsaA2BQ n k q).glitchExt t := by
  rw [robustCsaA2BQ,Stage.indexedCircuit_eq]
  exact (Cuts.program n k q).stage.secure t

/-- Full-order protection for the uniform canonical input encoding. -/
theorem robustCsaA2BQ_isRobustProbingSecure (n k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    RobustCanonicalProbing q ((robustCsaA2BQ (n+1) k q).toGadget (regInterp (wordInterp k)))
      (robustCsaA2BQ (n+1) k q).glitchExt n :=
  robustCanonical_of_ni hk (robustCsaA2BQ_isRobustPINI (n+1) k q n).isRobustNI

/-- Exact output XOR on arbitrary words and every random tape. -/
theorem robustCsaA2BQ_raw (n k q : ℕ) (x : Fin 1 → Words n k)
    (r : Words (robustCsaA2BQ n k q).randCount k) (i : Fin 1) :
    xorSum (((robustCsaA2BQ n k q).toGadget (regInterp (wordInterp k))).output x r i) =
      Cuts.reduce q (BitVec.ofNat k (∑ j, (x 0 j).toNat)) (n-1) := by
  let a := Cuts.program n k q
  refine (congrArg xorSum (a.stage.output x r i)).trans ((a.correct x r i).trans ?_)
  rw [← BitVec.natCast_eq_ofNat,Nat.cast_sum]
  simp

/-- A finite test on sums gives the exact domain at every positive modulus. -/
theorem robustCsaA2BQ_correct_iff (n k q : ℕ) (hq : 0 < q) :
    CorrectA2BQ q ((robustCsaA2BQ n k q).toGadget (regInterp (wordInterp k))) ↔
      ∀ s ≤ n*(min q (2^k)-1), (Cuts.reduce q (BitVec.ofNat k s) (n-1)).toNat = s%q := by
  constructor
  · intro hc s hs
    obtain ⟨x,hx,e⟩ := Compress.realize (lt_min hq (by positivity)) (min_le_right _ (2^k)) hs
    have h := hc (fun _ => x) (fun _ => 0) (fun j => (hx j).trans_le (min_le_left _ _))
    rwa [robustCsaA2BQ_raw,e] at h
  · intro h x r hx
    rw [robustCsaA2BQ_raw]
    exact h _ (Compress.sum_le (x 0) (fun j => lt_min (hx j) (x 0 j).isLt))

/-- One sign bit for the largest threshold suffices. Zero and one shares
need no additional width. -/
theorem robustCsaA2BQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2*((n-1)*q) ≤ 2^k) :
    CorrectA2BQ q ((robustCsaA2BQ n k q).toGadget (regInterp (wordInterp k))) := by
  rw [robustCsaA2BQ_correct_iff n k q hq]
  intro s hs
  by_cases hn : n ≤ 1
  · interval_cases n
    · simp at hs
      simp [hs,Cuts.reduce]
    · rw [one_mul] at hs
      have : 0 < 2^k := by positivity
      simp [Cuts.reduce,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : s < 2^k),
        Nat.mod_eq_of_lt (by omega : s < q)]
  have u := Nat.mul_lt_mul_of_pos_left (show min q (2^k)-1 < q by omega)
    (by omega : 0 < n)
  have z : n*q = (n-1)*q + q := by rw [← Nat.succ_mul,show (n-1).succ = n by omega]
  have h := Nat.le_mul_of_pos_left q (by omega : 0 < n-1)
  have e : (BitVec.ofNat k s).toNat = s := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [Cuts.reduce_toNat hq _ _ (by rw [e,Nat.sub_add_cancel (by omega)]; omega) hk,e]

/-- Exact costs on the emitted circuit. All extra corrections run in parallel. -/
theorem robustCsaA2BQ_cost (n k q : ℕ) :
    let c := robustCsaA2BQ n k q
    c.size = Cuts.count CSA.gateStep (RegSum.size n k) (Cuts.stepG n k) n ∧
    c.regCount = Cuts.count CSA.regStep (RegSum.registers n k) (Cuts.stepR n k) n ∧
    c.randCount = Cuts.count CSA.wordStep (RegSum.words n k) (RegSum.words n k) n ∧
    c.depth regCost = Cuts.depth n k := by
  rw [robustCsaA2BQ,Stage.indexedCircuit_eq]
  obtain ⟨g,r,w,h⟩ := (Cuts.program n k q).cost (by decide) (by rintro rfl; rfl)
  refine ⟨g,r,w,h.trans ?_⟩
  split
  · subst n; rfl
  · rfl

end Masking.PINIModQ
