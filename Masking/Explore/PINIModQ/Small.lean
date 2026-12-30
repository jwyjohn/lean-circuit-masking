/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.FullProgram
public import Masking.Explore.PINIModQ.Minimum
public import Masking.Explore.PINIModQ.BlockBounds

/-!
# Linear-size witnesses for the two-share tape minimum

Use the carry bit when it fits. Otherwise run both fields of the
full-width selection. The two smallest moduli need only the input wires.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv

namespace Rail

variable {k q n : ℕ}

/-- Read the full masked result and the common mask. -/
def Full.circuit (a : Full k q n) : Rec.Circuit 2 k := close a.first a.last

/-- A one-probe simulation covers each of the two fields. -/
theorem Full.sni (a : Full k q n) : IsSNI (a.circuit.toGadget (wordInterp k)) 1 :=
  close_sni a.first a.last (flag_free _) mask_free

/-- For `2^k < 2*q` and `q ≤ 2^k`, each canonical pair gives the
natural remainder on every tape. -/
theorem Full.correct (a : Full k q n) (hq : 2^k < 2*q) (hk : q ≤ 2^k) :
    CorrectA2BQ q (a.circuit.toGadget (wordInterp k)) := by
  intro x r hx
  refine (congrArg BitVec.toNat (close_val a.first a.last x r)).trans ?_
  rw [Fin.sum_univ_two, ← reduced_nat x hq hk hx]
  simp [flag, BitVec.xor_comm (mask x r), BitVec.xor_assoc]

end Rail

/-- A two-share A2B for `0 < q ≤ 2^k` with linear size and the minimum
number of random words at every positive PINI order. -/
def smallA2BQ (k q : ℕ) : Rec.Circuit 2 k :=
  if q ≤ 2 then minRandA2BQ k q
  else if h : 2 ≤ k ∧ 2^k < 2*q then (Rail.fullProgram k q h.1).circuit
  else linearA2BQ k q

/-- Exact gate count on the fitting range. -/
def smallGates (k q : ℕ) :=
  if q ≤ 2 then 0 else if 2*q ≤ 2^k then 10*k+31 else 10*k+182

private theorem width {k q : ℕ} (hq : 2 < q) (hk : q ≤ 2^k) : 2 ≤ k := by
  by_contra! h
  interval_cases k <;> simp at hk <;> omega

/-- Every nontrivial fitting modulus above two gives a 1-SNI circuit. -/
theorem smallA2BQ_isSNI (k q : ℕ) (hq : 2 < q) (hk : q ≤ 2^k) :
    IsSNI ((smallA2BQ k q).toGadget (wordInterp k)) 1 := by
  unfold smallA2BQ
  rw [ite_eq_right (by omega)]
  have := width hq hk
  by_cases h : 2^k < 2*q
  · rw [dite_eq_left ⟨this,h⟩]
    exact Rail.Full.sni _
  rw [dite_eq_right (by omega)]
  exact linearA2BQ_isSNI _ _

/-- Correctness, PINI at every order, and both exact costs for the
whole fitting range, including width zero. -/
theorem smallA2BQ_spec (k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) :
    let c := smallA2BQ k q
    c.WellFormed ∧ c.Complete ∧ CorrectA2BQ q (c.toGadget (wordInterp k)) ∧
      IsPINI (c.toGadget (wordInterp k)) t ∧ c.size = smallGates k q ∧
      c.randCount = if q ≤ 2 then 0 else 1 := by
  by_cases h : q ≤ 2
  · obtain ⟨wf,cp,v,s,r⟩ := minRandA2BQ_spec k q t hq hk
    rw [smallA2BQ,ite_eq_left h]
    refine ⟨wf,cp,v,s,?_,r⟩
    rw [minRandA2BQ,minRandRobustA2BQ,ite_eq_left h,smallGates,ite_eq_left h]
    rfl
  have hw := width (by omega : 2 < q) hk
  have hs := (smallA2BQ_isSNI k q (by omega) hk).isPINI_each_order t
  unfold smallA2BQ at hs ⊢
  rw [ite_eq_right h] at hs ⊢
  rw [smallGates,ite_eq_right h,ite_eq_right h]
  by_cases wide : 2*q ≤ 2^k
  · rw [dite_eq_right (by omega)] at hs ⊢
    rw [ite_eq_left wide]
    exact ⟨(linearA2BQ_valid k q).1,(linearA2BQ_valid k q).2,
      linearA2BQ_correct k q hq wide,hs,linearA2BQ_cost k q (by omega)⟩
  have e : 2 ≤ k ∧ 2^k < 2*q := by omega
  rw [dite_eq_left e] at hs ⊢
  rw [ite_eq_right wide]
  let a := Rail.fullProgram k q hw
  refine ⟨fun _ _ => rfl,MaskedCircuit.complete_build 1 2 2 1 1 (goubinA2BOneRandBody k),
    a.correct e.2 hk, hs, a.gates.trans ?_, rfl⟩
  rw [goubinA2BOneRand_size k (by omega)]
  omega

/-- For `0 < q ≤ 2^k` and `t ≥ 1`, this circuit attains the least tape
length among well-formed circuits with `CorrectA2BQ` and order-`t` PINI. -/
theorem smallA2BQ_minimum (k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    IsLeast (wordCostsQ 1 k q t) (smallA2BQ k q).randCount := by
  rw [(smallA2BQ_spec k q t hq hk).2.2.2.2.2]
  exact isLeast_randCount_isPINI_a2bQ k q t hq hk ht

/-- At a positive fitting modulus, uniform canonical shares protect
against one probe. -/
theorem smallA2BQ_isProbingSecure (k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    IsResidueProbingSecure q (smallA2BQ k q) 1 :=
  probing_of_isNI hk (smallA2BQ_spec k q 1 (NeZero.pos _) hk).2.2.2.1.isNI

/-- At positive width and modulus the shorter circuit works exactly
when the modulus leaves room for the carry. -/
theorem linearA2BQ_correct_iff (k q : ℕ) (hq : 0 < q) (hk : 1 ≤ k) :
    CorrectA2BQ q ((linearA2BQ k q).toGadget (wordInterp k)) ↔ 2*q ≤ 2^k := by
  refine ⟨fun hc => ?_,linearA2BQ_correct k q hq⟩
  by_contra! wide
  let a := BitVec.ofNat k (2^(k-1))
  have h : 2*2^(k-1) = 2^k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have v : a.toNat = 2^(k-1) :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  let x : Rail.Input k := fun _ => ![a,0]
  have e := hc x (fun _ => 0) (by
    intro i
    fin_cases i <;> simp [x,v] <;> omega)
  have s := (Rail.program k q).raw x (fun _ => 0)
  have t := (congrArg BitVec.toNat s).symm.trans e
  have low (w : BitVec k) : 2*(Rail.cut w).toNat < 2^k := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mp
    simp [Rail.cut, BitVec.msb_twoPow,show k-1 < k by omega]
  have l := low (conditionalSub q (Rail.total x))
  rw [t] at l
  simp [x,Fin.sum_univ_two,v,Nat.mod_eq_of_lt (by omega : 2^(k-1) < q)] at l
  omega

/-- The linear circuit uses fewer gates than the ordinary table witness
for each fitting modulus above two. Both have one random word. -/
theorem smallA2BQ_vs_minRandA2BQ (k q : ℕ) (hq : 2 < q) (hk : q ≤ 2^k) :
    (smallA2BQ k q).size < (minRandA2BQ k q).size ∧
      (smallA2BQ k q).randCount = (minRandA2BQ k q).randCount := by
  obtain ⟨_,_,_,_,gs,ws⟩ := smallA2BQ_spec k q 1 (by omega) hk
  have wt := (minRandA2BQ_spec k q 1 (by omega) hk).2.2.2.2
  refine ⟨?_,ws.trans wt.symm⟩
  rw [gs,minRandA2BQ,minRandRobustA2BQ,ite_eq_right (by omega)]
  change smallGates k q < (oneRandRobustA2BQ k q).size
  rw [(oneRandRobustA2BQ_cost k q).1, smallGates,ite_eq_right (by omega)]
  have hw := width hq hk
  have upper : (if 2*q ≤ 2^k then 10*k+31 else 10*k+182) ≤ 10*k+182 := by split <;> omega
  refine upper.trans_lt ?_
  by_cases h : k = 2
  · subst k; decide
  have a : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
  have b : 91 ≤ Lookup.cost k + 12 := by unfold Lookup.cost; omega
  have := Nat.mul_le_mul_left (2^k) b
  have := Nat.lt_two_pow_self (n := k)
  omega

end Masking.PINIModQ
