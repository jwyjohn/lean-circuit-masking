/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredWord
import Masking.Explore.PINIModQ.Minimum
import Masking.Security.MixedPINI.Decoded

/-! # Sampling at moduli larger than a word -/

namespace MaskingTest.Review.P5c
open Masking Masking.PINIModQ Masking.PINIMixed Masking.BCZ

variable {n k q : ℕ}

private theorem realize (s : ℕ) (h : s ≤ n*(2^k-1)) :
    ∃ v : Words n k, (∑ j, (v j).toNat) = s := by
  induction n generalizing s with
  | zero => exact ⟨0, by simp at h; simp [h]⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    let a := min s (2^k-1)
    have u : a < 2^k := by have := Nat.two_pow_pos k; unfold a; omega
    obtain ⟨v,hv⟩ := ih (s-a) (by unfold a; omega)
    refine ⟨Fin.cons (BitVec.ofNat k a) v, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt u]
    unfold a
    omega

private theorem multiple (large : 2^k < q) (reach : q ≤ (n+2)*(2^k-1))
    (hp : (residueEncoding (n+2) k q).IsPrivate (n+1)) : 2^k ∣ q := by
  have surj : (residueEncoding (n+2) k q).IsSurjective := by
    intro w
    refine ⟨Fin.cons w 0, ?_⟩
    simp [residueEncoding, Fin.sum_univ_succ, Nat.mod_eq_of_lt (w.isLt.trans large)]
  rw [Nat.succ_mul] at reach
  obtain ⟨v,hv⟩ := realize (n := n+1) (k := k) (q-(2^k-1)) (by omega)
  let U := (Finset.univ : Finset (Fin (n+2))).erase 0
  obtain ⟨y,hy,e⟩ := hp.exists_completion surj U (by simp [U])
    (Fin.cons 0 v) (BitVec.ofNat k q)
  have tail (i : Fin (n+1)) : y i.succ = v i := by
    simpa using hy i.succ (by simp [U])
  let s := (y 0).toNat + (q-(2^k-1))
  have ht := (y 0).isLt
  have eq := congrArg BitVec.toNat e
  simp only [residueEncoding, BitVec.toNat_ofNat] at eq
  rw [Fin.sum_univ_succ] at eq
  simp only [tail, hv] at eq
  change (s%q)%2^k = q%2^k at eq
  by_cases full : s = q
  · rw [full,Nat.mod_self,Nat.zero_mod] at eq
    exact Nat.dvd_of_mod_eq_zero eq.symm
  have lt : s < q := by unfold s at *; omega
  rw [Nat.mod_eq_of_lt lt] at eq
  have h := (Nat.modEq_iff_dvd' lt.le).mp eq
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) h
  unfold s at this
  omega

/-- Full-order input privacy for the unrestricted word decoder, including oversize moduli. -/
theorem full_fibres (n k q : ℕ) [NeZero q] :
    (residueEncoding (n+2) k q).IsPrivate (n+1) ↔
      q ∣ 2^k ∨ 2^k ∣ q ∨ (n+2)*(2^k-1) < q := by
  constructor
  · intro hp
    by_cases fit : q ≤ 2^k
    · exact .inl ((residueEncoding_private_iff n fit).mp hp)
    by_cases reach : q ≤ (n+2)*(2^k-1)
    · exact .inr (.inl (multiple (by omega) reach hp))
    exact .inr (.inr (by omega))
  · rintro (hd | hd | hw)
    · exact residueEncoding_private_of_dvd _ hd
    · have e : residueEncoding (n+2) k q = addEncoding (n+2) (BitVec k) := by
        apply congrArg Encoding.mk
        funext x
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hd, toNat_sum_words]
      rw [e]
      exact addEncoding_isPrivate _ _
    · rw [wide_modulus _ _ _ hw]
      exact addEncoding_isPrivate _ _

private theorem unrestricted [NeZero q] (large : 2^k < q)
    (c : RegisteredConversion n k) (t : ℕ) :
    let G := c.toGadget (regInterp (wordInterp k))
    RobustCanonicalProbing q G c.glitchExt t ↔
      IsRobustProbingSecure G c.glitchExt (residueEncoding n k q) t := by
  let E := residueEncoding n k q
  let fibre (s : ZMod q) : CanonicalSharing n k s ≃ E.Sharing (residueWord k s) :=
    { toFun x := ⟨x.val,x.property.2⟩
      invFun x := ⟨x.val,fun i => (x.val i).isLt.trans large,x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let e (s : Fin 1 → ZMod q) :=
    (Equiv.piCongrRight fun i => fibre (s i)).prodCongr (Equiv.refl (Words c.randCount k))
  dsimp only
  constructor
  · intro h P hp a b v
    let lift (s : Fin 1 → BitVec k) := fun i => ((s i).toNat : ZMod q)
    have rep (s : Fin 1 → BitVec k) : (fun i => residueWord k (lift s i)) = s := by
      funext i
      simp [lift, residueWord, ZMod.val_cast_of_lt ((s i).isLt.trans large)]
    rw [← rep a, ← rep b, ← count_comp_equiv (e (lift a)), ← count_comp_equiv (e (lift b)),
      ← Fintype.card_congr (e (lift a)), ← Fintype.card_congr (e (lift b))]
    exact h P hp (lift a) (lift b) v
  · intro h P hp a b v
    have d := h P hp (fun i => residueWord k (a i)) (fun i => residueWord k (b i)) v
    rw [← count_comp_equiv (e a), ← count_comp_equiv (e b),
      ← Fintype.card_congr (e a), ← Fintype.card_congr (e b)] at d
    exact d

/-- Exact canonical sampling criterion for complete robust PINI word conversions. -/
theorem canonical_fibres [NeZero q] (c : RegisteredConversion (n+2) k)
    (hc : c.Complete)
    (hp : IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt (n+1)) :
    RobustCanonicalProbing q (c.toGadget (regInterp (wordInterp k))) c.glitchExt (n+1) ↔
      q ≤ 2^k ∨ 2^k ∣ q ∨ (n+2)*(2^k-1) < q := by
  by_cases fit : q ≤ 2^k
  · exact iff_of_true (robustCanonical_of_ni fit hp.isRobustNI) (.inl fit)
  refine (unrestricted (q := q) (by omega) c (n+1)).trans ?_
  have h : ¬ q ∣ 2^k := fun e => fit (Nat.le_of_dvd (by positivity) e)
  have d := full_fibres n k q
  simp only [h,false_or] at d
  rw [or_iff_right fit, ← d]
  exact ⟨fun p => private_of_probing (hc.inputsProbeable _)
    (p.isProbingSecure (c.isExtension_glitchExt _)), hp.isRobustProbingSecure⟩

example :
    let I := regInterp (wordInterp 2)
    let a := robustRecA2BQ 2 2 5
    let b := robustToWord 2 2 5
    let c := minRandRobustA2BQ 2 5
    ¬ RobustCanonicalProbing 5 (a.toGadget I) a.glitchExt 1 ∧
    ¬ RobustCanonicalProbing 5 (b.toGadget I) b.glitchExt 1 ∧
    ¬ RobustCanonicalProbing 5 (c.toGadget I) c.glitchExt 1 := by
  have fail (c : RegisteredConversion 2 2) (hc : c.Complete)
      (hp : IsRobustPINI (c.toGadget (regInterp (wordInterp 2))) c.glitchExt 1) :
      ¬ RobustCanonicalProbing 5 (c.toGadget (regInterp (wordInterp 2))) c.glitchExt 1 :=
    fun h => absurd ((canonical_fibres (n := 0) c hc hp).mp h) (by decide)
  exact ⟨fail _ (robustRecA2BQ_valid 2 2 5).2 (robustRecA2BQ_isRobustPINI 2 2 5 1),
    fail _ (robustToWord_valid 2 2 5).2 (robustToWord_isRobustPINI 2 2 5 1),
    fail _ (oneRandRobustA2BQ_valid 2 5).2.1 (oneRandRobustA2BQ_isRobustPINI 2 5 1)⟩

end MaskingTest.Review.P5c
