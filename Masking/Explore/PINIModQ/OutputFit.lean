/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.OutputLaw

/-!
# A width bound from the proper output projections

Match all but one output for secrets zero and one. If the modulus
exceeds the word range, the remaining output increases by one as a
natural number. Its total over the tape must also be unchanged.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ

variable {n k q : ℕ} {R W : Type*} [Fintype R] [DecidableEq W]

private theorem next_word (over : 2^k < q) (a b : Words (n+2) k)
    (ha : ∑ j, ((a j).toNat : ZMod q) = 0) (hb : ∑ j, ((b j).toNat : ZMod q) = 1)
    (h : ∀ j ≠ 0, a j = b j) : (b 0).toNat = (a 0).toNat + 1 := by
  have rest : ∑ j ∈ Finset.univ.erase 0, ((a j).toNat : ZMod q) =
      ∑ j ∈ Finset.univ.erase 0, ((b j).toNat : ZMod q) := by
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0), rest] at ha
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)] at hb
  have eq : ((b 0).toNat : ZMod q) = ↑((a 0).toNat + 1) := by
    apply add_left_cancel (a := ∑ j ∈ Finset.univ.erase 0, ((b j).toNat : ZMod q))
    rw [hb, Nat.cast_add, Nat.cast_one, ← add_assoc, ha, zero_add]
  have e := congrArg ZMod.val eq
  have lt : (a 0).toNat + 1 < q := Nat.lt_of_le_of_lt (a 0).isLt over
  rwa [ZMod.val_cast_of_lt ((b 0).isLt.trans over), ZMod.val_cast_of_lt lt] at e

/-- At positive width with at least two shares and a finite nonempty
tape space, `CorrectB2AQ` and simulation of all proper output projections
imply `q ≤ 2^k`. -/
theorem fit_of_outputs [Nonempty R]
    {G : Gadget (Fin 1) (Fin 1) (n+2) (n+2) (BitVec k) R W}
    (hk : 0 < k) (hc : CorrectB2AQ q G) (ho : OutputsSimulatable G (n+1)) :
    q ≤ 2^k := by
  by_contra! over
  have pos := Nat.one_lt_two_pow hk.ne'
  obtain ⟨u, hu⟩ := xorEncoding_isSurjective (n+1) k 0
  obtain ⟨v, hv⟩ := xorEncoding_isSurjective (n+1) k 1
  let x := fun _ : Fin 1 => u
  let y := fun _ : Fin 1 => v
  change xorSum u = 0 at hu
  change xorSum v = 1 at hv
  have zero : (xorSum (x 0)).toNat = 0 := by simp [x, hu]
  have one : (xorSum (y 0)).toNat = 1 := by simp [y, hv, Nat.mod_eq_of_lt pos]
  obtain ⟨e, he⟩ := (ho.sameDist_restrict 0 (Finset.univ.erase 0) (by simp) x y).exists_equiv
  obtain ⟨f, hf⟩ := (ho.sameDist_restrict 0 {0} (by simp) x y).exists_equiv
  let a (r : R) := (G.output x r 0 0).toNat
  let b (r : R) := (G.output y r 0 0).toNat
  have step (r : R) : b (e r) = a r + 1 := by
    refine next_word over (G.output x r 0) (G.output y (e r) 0) ?_ ?_ ?_
    · rw [hc x r (by omega), zero, Nat.cast_zero]
    · rw [hc y (e r) (by omega), one, Nat.cast_one]
    · exact fun j hj => (congrFun (he r) ⟨j, by simp [hj]⟩).symm
  have totals : ∑ r, a r = ∑ r, (a r + 1) := by
    refine (Fintype.sum_equiv f a b ?_).trans (Fintype.sum_equiv e.symm b _ ?_)
    · exact fun r => congrArg BitVec.toNat (congrFun (hf r) ⟨0, by simp⟩).symm
    · exact fun r => by simpa using step (e.symm r)
  simp [Finset.sum_add_distrib, Fintype.card_ne_zero] at totals

/-- At positive width full SNI and weak B2A correctness force divisibility
by the full fibre size for every positive modulus. -/
theorem full_order_dvd [NeZero q]
    {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W}
    (hk : 0 < k) (hc : CorrectB2AQ q G) (hs : IsSNI G n) :
    q^n ∣ Fintype.card R := by
  cases n with
  | zero => simp
  | succ n =>
    rcases isEmpty_or_nonempty R with h | h
    · simp
    exact dvd_pow_card_of_isSNI_b2aQ (fit_of_outputs hk hc hs.outputsSimulatable) hc hs

end Masking.PINIModQ
