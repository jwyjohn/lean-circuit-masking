/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.OneWord
public import Masking.Explore.PINIModQ.RegisteredA2B

/-!
# Exact random word minima for two residue shares

The same complete witness attains the NI and PINI minima at every
positive order. The lower bound only uses one-probe NI and canonical
inputs. At modulus one or two the input wires suffice.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIConv

/-- Choose direct wiring for the two smallest moduli and a masked table otherwise. -/
def minRandRobustA2BQ (k q : ℕ) : RegConversion k :=
  if q ≤ 2 then (Registered.A2B.direct k).circuit else oneRandRobustA2BQ k q

private theorem low {q a b : ℕ} (hq : q ≤ 2) (ha : a < q) (hb : b < q) :
    a ^^^ b = (a+b) % q := by
  interval_cases q <;> interval_cases a <;> interval_cases b <;> decide

/-- A complete witness with the minimum tape, including genuine register tags. -/
theorem minRandRobustA2BQ_spec (k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) :
    let c := minRandRobustA2BQ k q
    let G := c.toGadget (regInterp (wordInterp k))
    c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program ∧
    CorrectA2BQ q G ∧ IsRobustPINI G c.glitchExt t ∧ c.randCount = if q ≤ 2 then 0 else 1 := by
  unfold minRandRobustA2BQ
  by_cases h : q ≤ 2
  · rw [ite_eq_left h,ite_eq_left h]
    let a := Registered.A2B.direct k
    refine ⟨a.wellFormed, a.complete, rfl, ?_, a.secure t, rfl⟩
    intro x r hx
    change Fin 0 → BitVec k at r
    rw [a.output]
    simpa [xorSum_two, Fin.sum_univ_two] using low h (hx 0) (hx 1)
  rw [ite_eq_right h,ite_eq_right h]
  obtain ⟨a,b,c⟩ := oneRandRobustA2BQ_valid k q
  exact ⟨a,b,c, fun x r _ => oneRandRobustA2BQ_toNat k q hq hk x r 0,
    oneRandRobustA2BQ_isRobustPINI k q t, rfl⟩

/-- For `0 < q ≤ 2^k`, two uniform canonical shares give privacy
against one extended probe. -/
theorem minRandRobustA2BQ_isRobustProbingSecure (k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    RobustCanonicalProbing q
      ((minRandRobustA2BQ k q).toGadget (regInterp (wordInterp k)))
      (minRandRobustA2BQ k q).glitchExt 1 :=
  robustCanonical_of_ni hk
    (minRandRobustA2BQ_spec k q 1 (NeZero.pos _) hk).2.2.2.2.1.isRobustNI

/-- The stable wire functions give one ordinary circuit with the same minimum tape. -/
def minRandA2BQ (k q : ℕ) := stable (minRandRobustA2BQ k q)

/-- The ordinary witness is complete and has perfect PINI at every order. -/
theorem minRandA2BQ_spec (k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) :
    let c := minRandA2BQ k q
    let G := c.toGadget (wordInterp k)
    c.WellFormed ∧ c.Complete ∧ CorrectA2BQ q G ∧ IsPINI G t ∧
      c.randCount = if q ≤ 2 then 0 else 1 := by
  obtain ⟨w,m,_,v,s,r⟩ := minRandRobustA2BQ_spec k q t hq hk
  refine ⟨w,m,?_,stable_isPINI _ s,r⟩
  rw [minRandA2BQ, stable_gadget]
  exact v

private theorem lower {k q t : ℕ} (hk : q ≤ 2^k) (ht : 1 ≤ t)
    (c : Rec.Circuit 2 k) (hc : CorrectA2BQ q (c.toGadget (wordInterp k)))
    (hs : IsNI (c.toGadget (wordInterp k)) t) :
    (if q ≤ 2 then 0 else 1) ≤ c.randCount := by
  split
  · exact Nat.zero_le _
  exact one_le_randCount_of_isNI_a2bQ (by omega) hk c hc hs ht

/-- Least number of random words for two-share positive-order NI. -/
theorem isLeast_randCount_isNI_a2bQ (k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    IsLeast {w | ∃ c : Rec.Circuit 2 k, c.WellFormed ∧
      CorrectA2BQ q (c.toGadget (wordInterp k)) ∧ IsNI (c.toGadget (wordInterp k)) t ∧
      c.randCount = w} (if q ≤ 2 then 0 else 1) := by
  obtain ⟨wf,_,hc,hs,r⟩ := minRandA2BQ_spec k q t hq hk
  refine ⟨⟨_,wf,hc,hs.isNI,r⟩,?_⟩
  rintro _ ⟨c,_,v,s,rfl⟩
  exact lower hk ht c v s

/-- Least number of random words for two-share positive-order PINI. -/
theorem isLeast_randCount_isPINI_a2bQ (k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    IsLeast {w | ∃ c : Rec.Circuit 2 k, c.WellFormed ∧
      CorrectA2BQ q (c.toGadget (wordInterp k)) ∧ IsPINI (c.toGadget (wordInterp k)) t ∧
      c.randCount = w} (if q ≤ 2 then 0 else 1) := by
  obtain ⟨wf,_,hc,hs,r⟩ := minRandA2BQ_spec k q t hq hk
  refine ⟨⟨_,wf,hc,hs,r⟩,?_⟩
  rintro _ ⟨c,_,v,s,rfl⟩
  exact lower hk ht c v s.isNI

private theorem registered_lower {k q t : ℕ} (hk : q ≤ 2^k) (ht : 1 ≤ t)
    (c : RegConversion k) (hc : CorrectA2BQ q (c.toGadget (regInterp (wordInterp k))))
    (hs : IsRobustNI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) :
    (if q ≤ 2 then 0 else 1) ≤ c.randCount := by
  apply lower hk ht (stable c)
  · rw [stable_gadget]
    exact hc
  rw [stable_gadget]
  exact hs.isNI (c.isExtension_glitchExt _)

/-- Least tape for robust NI with the register marks of the program. -/
theorem isLeast_randCount_isRobustNI_a2bQ (k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    IsLeast {w | ∃ c : RegConversion k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
      CorrectA2BQ q (c.toGadget (regInterp (wordInterp k))) ∧
      IsRobustNI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t ∧ c.randCount = w}
      (if q ≤ 2 then 0 else 1) := by
  obtain ⟨wf,_,m,hc,hs,r⟩ := minRandRobustA2BQ_spec k q t hq hk
  refine ⟨⟨_,wf,m,hc,hs.isRobustNI,r⟩,?_⟩
  rintro _ ⟨c,_,_,v,s,rfl⟩
  exact registered_lower hk ht c v s

/-- Least tape for robust PINI with the register marks of the program. -/
theorem isLeast_randCount_isRobustPINI_a2bQ (k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    IsLeast {w | ∃ c : RegConversion k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
      CorrectA2BQ q (c.toGadget (regInterp (wordInterp k))) ∧
      IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t ∧ c.randCount = w}
      (if q ≤ 2 then 0 else 1) := by
  obtain ⟨wf,_,m,hc,hs,r⟩ := minRandRobustA2BQ_spec k q t hq hk
  refine ⟨⟨_,wf,m,hc,hs,r⟩,?_⟩
  rintro _ ⟨c,_,_,v,s,rfl⟩
  exact registered_lower hk ht c v s.isRobustNI

end Masking.PINIModQ
