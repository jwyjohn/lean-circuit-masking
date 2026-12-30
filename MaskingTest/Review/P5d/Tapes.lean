/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Small
import Masking.Explore.PINIModQ.Order
import Masking.Explore.PINIJoined.IntervalPaths
import Masking.Explore.PINIMixed.TwoCosts

namespace MaskingTest.Review.P5d
open Masking Masking.BCZ Masking.PINIModQ Masking.PINIConv

example : Rail.adjust 1#2 = 1#2 ∧ Rail.adjust 2#2 = 1#2 := by decide

/-- The short program has one exceptional width. Zero modulus admits no input. -/
theorem short_domain (k q : ℕ) :
    (CorrectA2BQ q ((linearA2BQ k q).toGadget (wordInterp k)) ↔ k = 0 ∨ 2*q ≤ 2^k) ∧
    (linearA2BQ k q).size = 10 * max 1 k + 31 ∧ (linearA2BQ k q).randCount = 1 := by
  cases k with
  | zero =>
    refine ⟨iff_of_true ?_ (Or.inl rfl), (Rail.program 0 q).gates.trans ?_, rfl⟩
    · intro x r _
      have z (w : BitVec 0) : w.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ w.isLt)
      simp only [z,Finset.sum_const_zero,Nat.zero_mod]
    · rw [PINIMixed.goubinA2BOneRand_size_all]
      decide
  | succ k =>
    refine ⟨?_,by rw [max_eq_right (by omega)]; exact linearA2BQ_cost (k+1) q (by omega)⟩
    by_cases hq : 0 < q
    · rw [linearA2BQ_correct_iff (k+1) q hq (by omega)]
      simp
    exact iff_of_true (fun _ _ hx => False.elim (hq ((Nat.zero_le _).trans_lt (hx 0))))
      (Or.inr (by simp [show q = 0 by omega]))

/-- At width two, deleting the register instructions changes the gate comparison. -/
theorem table_cost (q t : ℕ) (hq : 2 < q) (hk : q ≤ 4) :
    let d := eraseRegisters (oneRandRobustA2BQ 2 q)
    d.WellFormed ∧ d.Complete ∧ CorrectA2BQ q (d.toGadget (wordInterp 2)) ∧
    IsPINI (d.toGadget (wordInterp 2)) t ∧ d.randCount = 1 ∧
    d.size = 195 ∧ (smallA2BQ 2 q).size = 202 ∧ (minRandA2BQ 2 q).size = 206 := by
  obtain ⟨v,c,m⟩ := oneRandRobustA2BQ_valid 2 q
  obtain ⟨f,u,g,w,o,s⟩ := PINIJoined.erase_path (oneRandRobustA2BQ 2 q) m ⟨v,c⟩
    (oneRandRobustA2BQ_isRobustPINI 2 q)
  obtain ⟨a,b,z,_⟩ := oneRandRobustA2BQ_cost 2 q
  have gates : (oneRandRobustA2BQ 2 q).size = 206 := a.trans (by decide)
  refine ⟨f,u,?_,s t,w.trans z,?_,?_,?_⟩
  · intro x r _
    rw [o]
    exact oneRandRobustA2BQ_toNat 2 q (by omega) hk x r 0
  · rw [b,gates] at g
    exact Nat.add_right_cancel (g.trans (by decide : 206 = 195 + (2*2^2+3)))
  · rw [(smallA2BQ_spec 2 q t (by omega) hk).2.2.2.2.1,smallGates,
      ite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [minRandA2BQ,minRandRobustA2BQ,ite_eq_right (by omega)]
    exact gates

/-- PINI gives the capped NI bound, including orders beyond the privacy order. -/
theorem capped {n k q t : ℕ} (c : Rec.Circuit (n+1) k)
    (hq : 0 < q) (hk : q ≤ 2^k) (hd : ¬q ∣ 2^k)
    (hc : CorrectA2BQ q (c.toGadget (wordInterp k))) (hp : IsPINI (c.toGadget (wordInterp k)) t) :
    min t n ≤ k * c.randCount := by
  have h := two_pow_dvd_card_of_isNI_a2bQ hq hk hd hc hp.isNI
  rw [tape_card] at h
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h

end MaskingTest.Review.P5d
