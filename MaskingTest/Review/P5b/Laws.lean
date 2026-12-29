/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RoundTrips
import Masking.Tools.FastCheck.Decide
import MaskingTest.Review.P5.Sampling

/-! # Domains of the output and composition laws -/

namespace MaskingTest.Review.P5b

open Masking Masking.BCZ Masking.PINIModQ Masking.PINIConv

#guard [1, 2].all fun q => fastIsSNI (b2aQ 2 1 q) 1 && fastIsPINI (b2aQ 2 1 q) 1

#guard
  let a := (recA2BQ 2 3 4).toGadget (wordInterp 3)
  let b := (b2aQ 2 3 4).toGadget (wordInterp 3)
  let y := (b.comp a).output (fun _ _ => 0) ((fun _ => 0), (fun _ => 1)) 0
  ((y 0).toNat, (y 1).toNat) == (1, 3)

#guard [(0, 2, 2), (1, 3, 4), (2, 3, 4), (3, 2, 2)].map (fun (n, k, q) =>
  let c := b2aQ n k q
  ((List.range 3).map (fun b =>
    List.ofFn fun j : Fin c.randCount => BitVec.ofNat k (b * (j.val + 1)))).dedup.length)
  == [1, 1, 3, 3]

example : SameDist (fun _ : Fin 0 => false) (fun b : Bool => b) := by decide

example (n q t : ℕ) :
    let c := recB2A n 0
    c.WellFormed ∧ c.Complete ∧ CorrectB2AQ q (c.toGadget (wordInterp 0)) ∧
      IsPINI (c.toGadget (wordInterp 0)) t := by
  refine ⟨recB2A_wellFormed _ _, recB2A_complete _ _, ?_, recB2A_isPINI _ _ _⟩
  have z (v : BitVec 0) : v.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.isLt)
  intro x r _
  simp only [z, Nat.cast_zero, Finset.sum_const_zero]

example : ¬ 7 ∣ 2 ^ 2 ∧ IsProbingSecure ((recA2BQ 2 2 7).toGadget (wordInterp 2))
    (residueEncoding 2 2 7) 1 := by
  rw [P5.wide_modulus 2 2 7 (by decide)]
  exact ⟨by decide, (recA2BQ_isSNI _ _ _).isProbingSecure (addEncoding_isPrivate 1 (BitVec 2))⟩

#guard
  let c := (recB2A 2 1).toGadget (wordInterp 1)
  let y := c.output (fun _ _ => 0) (fun _ => 1) 0
  (y 0).toNat + (y 1).toNat == 2

variable {n k q : ℕ} {R W : Type*} [Fintype R] [DecidableEq W]

/-- Simulating every proper output projection forces the modulus to fit one word. -/
theorem fit_of_outputs [Nonempty R]
    {G : Gadget (Fin 1) (Fin 1) (n + 2) (n + 2) (BitVec k) R W}
    (hk : 0 < k) (hc : CorrectB2AQ q G) (ho : OutputsSimulatable G (n + 1)) :
    q ≤ 2 ^ k := by
  by_contra! over
  have pos := Nat.one_lt_two_pow hk.ne'
  obtain ⟨u, hu⟩ := xorEncoding_isSurjective (n + 1) k 0
  obtain ⟨v, hv⟩ := xorEncoding_isSurjective (n + 1) k 1
  change xorSum u = 0 at hu
  change xorSum v = 1 at hv
  let x := fun _ : Fin 1 => u
  let y := fun _ : Fin 1 => v
  let T := (Finset.univ : Finset (Fin (n + 2))).erase 0
  obtain ⟨e, he⟩ := (ho.sameDist_restrict 0 T (by simp [T]) x y).exists_equiv
  obtain ⟨f, hf⟩ := (ho.sameDist_restrict 0 {0} (by simp) y x).exists_equiv
  obtain ⟨r, _, biggest⟩ := Finset.exists_max_image Finset.univ
    (fun s => (G.output x s 0 0).toNat) Finset.univ_nonempty
  let a := G.output x r 0
  let b := G.output y (e r) 0
  have upper : (b 0).toNat ≤ (a 0).toNat := by
    have h : G.output x (f (e r)) 0 0 = b 0 := congrFun (hf (e r)) ⟨0, by simp⟩
    exact (congrArg BitVec.toNat h.symm).trans_le (biggest _ (Finset.mem_univ _))
  have rest : ∑ j ∈ T, ((a j).toNat : ZMod q) = ∑ j ∈ T, ((b j).toNat : ZMod q) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show a j = b j from (congrFun (he r) ⟨j, hj⟩).symm]
  have vu : (xorSum (x 0)).toNat = 0 := by simp [x, hu]
  have vv : (xorSum (y 0)).toNat = 1 := by simp [y, hv, Nat.mod_eq_of_lt pos]
  have ha := hc x r (vu.trans_lt (by omega))
  have hb := hc y (e r) (vv.trans_lt (by omega))
  rw [vu, Nat.cast_zero, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0)] at ha
  rw [vv, Nat.cast_one, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0)] at hb
  have eq : ((b 0).toNat : ZMod q) = ((a 0).toNat : ZMod q) + 1 := by
    apply add_left_cancel (a := ∑ j ∈ T, ((a j).toNat : ZMod q))
    rw [← add_assoc, show ∑ j ∈ T, ((a j).toNat : ZMod q) + ((a 0).toNat : ZMod q) = 0
      from ha, zero_add, rest]
    exact hb
  have bound := (a 0).isLt
  have one : ((b 0).toNat : ZMod q) = ↑((a 0).toNat + 1) := by simpa using eq
  have nat := congrArg ZMod.val one
  rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at nat
  omega

/-- With positive width the divisibility theorem needs no upper bound on the modulus. -/
theorem full_order_dvd [NeZero q]
    {G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W}
    (hk : 0 < k) (hc : CorrectB2AQ q G) (hs : IsSNI G n) :
    q ^ n ∣ Fintype.card R := by
  cases n with
  | zero => simp
  | succ n =>
    cases isEmpty_or_nonempty R with
    | inl h => simp
    | inr h =>
      exact dvd_pow_card_of_isSNI_b2aQ (fit_of_outputs hk hc hs.outputsSimulatable) hc hs

end MaskingTest.Review.P5b
