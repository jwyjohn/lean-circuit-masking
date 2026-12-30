/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ReverseLaw
public import Masking.Explore.PINIModQ.TreeWidth
public import Masking.Robust.Composition

/-!
# Round trips with the composed glitch extension

Each input port of the second circuit points to the corresponding
output of the first. The two tapes are independent.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIMixed

/-- Robust PINI holds for both orders of the circuits at all parameters.
The second circuit supplies the full map of input ports. -/
theorem robustRoundTrips_isRobustPINI (n k q t : ℕ) :
    let a := robustRecA2BQ n k q
    let b := robustB2AQ n k q
    let A := a.toGadget (regInterp (wordInterp k))
    let B := b.toGadget (regInterp (wordInterp k))
    IsRobustPINI (A.comp B) (compExt B b.glitchExt a.glitchExt a.inputSrc) t ∧
    IsRobustPINI (B.comp A) (compExt A a.glitchExt b.glitchExt b.inputSrc) t := by
  intro a b A B
  have ha := robustRecA2BQ_isRobustPINI n k q t
  have hb := robustB2AQ_isRobustPINI n k q t
  exact ⟨ha.comp hb (b.isExtension_glitchExt _) (a.isInputMap_inputSrc _),
    hb.comp ha (a.isExtension_glitchExt _) (b.isInputMap_inputSrc _)⟩

/-- The Boolean round trip preserves every canonical secret. The arithmetic
round trip preserves the remainder of the sum and returns canonical words. -/
theorem robustRoundTrips (n k q : ℕ) (hq : 0 < q) (hk : q ≤ 2^k)
    (hd : n ≤ 1 ∨ q ∣ 2^k) :
    let A := (robustRecA2BQ n k q).toGadget (regInterp (wordInterp k))
    let B := (robustB2AQ n k q).toGadget (regInterp (wordInterp k))
    (∀ x r i, (xorSum (x 0)).toNat < q → xorSum ((A.comp B).output x r i) = xorSum (x 0)) ∧
    (∀ x r i, ResidueShares q (x 0) →
      let y := (B.comp A).output x r i
      ResidueShares q y ∧ (∑ j, (y j).toNat)%q = (∑ j, (x 0 j).toNat)%q) := by
  intro A B
  have h : n ≤ 1 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k := by
    rcases hd with hn | hd
    · exact Or.inl hn
    by_cases e : q = 2^k
    · exact Or.inr (Or.inr (Or.inr e))
    have := Nat.le_of_dvd (show 0 < 2^k-q by omega) (Nat.dvd_sub hd (dvd_refl q))
    omega
  have a := (robustRecA2BQ_width_iff n k q hq).mpr h
  have b := (robustB2AQ_correct_iff n k q hq hk).mpr hd
  constructor
  · intro x r i hx
    obtain ⟨hy,e⟩ := b x r.1 hx
    exact BitVec.eq_of_toNat_eq ((a _ r.2 i hy).trans e)
  · intro x r i hx
    rw [Subsingleton.elim i 0]
    have e := a x r.1 0 hx
    obtain ⟨hy,z⟩ := b (A.output x r.1) r.2 (e.trans_lt (Nat.mod_lt _ hq))
    exact ⟨hy,z.trans e⟩

/-- Even with unrestricted arithmetic representatives no other registered
word circuit can extend the fitting domain at a positive order. -/
theorem exists_robustPINI_b2aQ_iff (n k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    (∃ c : RegisteredConversion n k, c.WellFormed ∧ c.Complete ∧
      c.isReg = isRegGate c.program ∧
      CorrectB2AQ q (c.toGadget (regInterp (wordInterp k))) ∧
      IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) ↔
      n ≤ 1 ∨ q ∣ 2^k := by
  constructor
  · rintro ⟨c,w,u,_,v,p⟩
    have h := (exists_pini_b2aQ_all_iff n k q t hq hk).mp
      ⟨stable c,w,u,by rw [stable_gadget]; exact v,stable_isPINI c p⟩
    exact h.imp_right (fun e => e.resolve_left (by omega))
  intro h
  obtain ⟨w,u⟩ := robustB2AQ_valid n k q
  refine ⟨_,w,u,robustB2AQ_marks n k q,?_,robustB2AQ_isRobustPINI n k q t⟩
  intro x r hx
  rw [← Nat.cast_sum, ← ((robustB2AQ_correct_iff n k q hq hk).mpr h x r hx).2,
    ZMod.natCast_mod]

end Masking.PINIModQ
