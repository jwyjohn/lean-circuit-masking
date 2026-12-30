/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ChangeSufficient
public import Masking.Explore.PINIModQ.Stable
public import Masking.Explore.PINIModQ.B2A

/-!
# Exact existence criteria for changes of modulus

There are at least two shares and the order is positive. The target
and source moduli fit the word space. The ordinary circuit sees stable
probes. The registered circuit uses the register tags in its program.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIMixed PINIConv

variable {n k p q t : ℕ}

/-- A correct ordinary conversion at order `t` with a fixed word tape. -/
def WordChange (E : Encoding n (BitVec k)) (P : Words n k → Prop) (q t : ℕ) : Prop :=
  ∃ c : Rec.Circuit n k, c.WellFormed ∧ c.Complete ∧
    Preserves E P q (c.toGadget (wordInterp k)) ∧ IsPINI (c.toGadget (wordInterp k)) t

/-- A correct conversion with explicit registers and robust PINI at order `t`. -/
def RegisteredChange (E : Encoding n (BitVec k)) (P : Words n k → Prop) (q t : ℕ) : Prop :=
  ∃ c : RegisteredConversion n k, c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program ∧
    Preserves E P q (c.toGadget (regInterp (wordInterp k))) ∧
    IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t

/-- Stable evaluation transfers the existence of a registered implementation. -/
theorem RegisteredChange.word {E : Encoding n (BitVec k)} {P : Words n k → Prop}
    (h : RegisteredChange E P q t) : WordChange E P q t := by
  obtain ⟨c,w,v,_,hc,hs⟩ := h
  exact ⟨stable c,w,v,by rw [stable_gadget]; exact hc,stable_isPINI c hs⟩

/-- With at least two shares and `1 < p,q ≤ 2^k`, a word circuit that
satisfies `Preserves` on canonical residues modulo `p` and positive-order
NI requires `q ∣ p*2^k`. -/
theorem dvd_of_isNI_change (hp : 1 < p) (hw : p ≤ 2^k) (hq : 1 < q) (hk : q ≤ 2^k)
    (c : Rec.Circuit (n+2) k)
    (hc : Preserves (residueEncoding (n+2) k p) (ResidueShares p) q (c.toGadget (wordInterp k)))
    (hs : IsNI (c.toGadget (wordInterp k)) t) (ht : 1 ≤ t) : q ∣ p*2^k := by
  let : NeZero p := ⟨by omega⟩
  simpa only [ZMod.card] using (pairedResidues n hp hw).word hq hk c hc hs ht

private theorem sufficient (n t : ℕ) (hp : 1 < p) (hw : p ≤ 2^k) (hq : 1 < q)
    (hk : q ≤ 2^k) (hd : q ∣ p*2^k) :
    RegisteredChange (residueEncoding (n+2) k p) (ResidueShares p) q t := by
  obtain ⟨F,hF⟩ := exists_change_stage (n := n+2) (by omega)
    (by omega : 0 < p) hw (by omega : 0 < q) hk hd
  refine ⟨F.circuit,F.valid.1,F.valid.2,rfl,?_,F.secure t⟩
  intro x r _ _
  rw [F.output x r 0]
  exact (hF x r).2

/-- The exact criterion between two arithmetic moduli in the ordinary model. -/
theorem exists_pini_change_iff (n k p q t : ℕ) (hp : 1 < p) (hw : p ≤ 2^k)
    (hq : 1 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    WordChange (residueEncoding (n+2) k p) (ResidueShares p) q t ↔ q ∣ p*2^k := by
  constructor
  · rintro ⟨c,_,_,hc,hs⟩
    exact dvd_of_isNI_change hp hw hq hk c hc hs.isNI ht
  exact fun h => (sufficient n t hp hw hq hk h).word

/-- Explicit registers and glitch probes give the same arithmetic criterion. -/
theorem exists_robustPINI_change_iff (n k p q t : ℕ) (hp : 1 < p) (hw : p ≤ 2^k)
    (hq : 1 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    RegisteredChange (residueEncoding (n+2) k p) (ResidueShares p) q t ↔ q ∣ p*2^k :=
  ⟨fun h => (exists_pini_change_iff n k p q t hp hw hq hk ht).mp h.word,
    sufficient n t hp hw hq hk⟩

/-- The full word modulus gives ordinary word addition. -/
theorem residueEncoding_word (n k : ℕ) :
    residueEncoding n k (2^k) = addEncoding n (BitVec k) := by
  apply congrArg Encoding.mk
  funext x
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,toNat_sum_words,Nat.mod_mod]

private theorem all_words (n k : ℕ) : (ResidueShares (k := k) (n := n) (2^k)) = fun _ => True :=
  funext fun x => propext ⟨fun _ => trivial,fun _ i => (x i).isLt⟩

private theorem word_dvd (hk : q ≤ 2^k) : q ∣ 2^k*2^k ↔ q ∣ 2^k := by
  rw [← pow_add]
  exact ⟨dvd_word_of_dvd_pow hk,fun h => h.trans (Nat.pow_dvd_pow _ (by omega))⟩

/-- A change from word addition permits exactly the divisors of `2^k`. -/
theorem exists_pini_word_iff (n k q t : ℕ) (hq : 1 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    WordChange (addEncoding (n+2) (BitVec k)) (fun _ => True) q t ↔ q ∣ 2^k := by
  simpa only [residueEncoding_word,all_words,word_dvd hk] using
    exists_pini_change_iff n k (2^k) q t (hq.trans_le hk) le_rfl hq hk ht

/-- The word addition criterion also holds for registered implementations. -/
theorem exists_robustPINI_word_iff (n k q t : ℕ) (hq : 1 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    RegisteredChange (addEncoding (n+2) (BitVec k)) (fun _ => True) q t ↔ q ∣ 2^k := by
  simpa only [residueEncoding_word,all_words,word_dvd hk] using
    exists_robustPINI_change_iff n k (2^k) q t (hq.trans_le hk) le_rfl hq hk ht

/-- The Boolean specialization uses the same weak correctness condition as `CorrectB2AQ`. -/
theorem exists_pini_boolean_iff (n k q t : ℕ) (hq : 1 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    WordChange (xorEncoding (n+2) k) (fun _ => True) q t ↔ q ∣ 2^k := by
  simpa only [WordChange,Preserves,xorEncoding,true_implies,CorrectB2AQ] using
    exists_pini_b2aQ_iff n k q t (by omega) hk ht

/-- The registered Boolean source permits exactly the divisors of `2^k`. -/
theorem exists_robustPINI_boolean_iff (n k q t : ℕ) (hq : 1 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    RegisteredChange (xorEncoding (n+2) k) (fun _ => True) q t ↔ q ∣ 2^k := by
  refine ⟨fun h => (exists_pini_boolean_iff n k q t hq hk ht).mp h.word,fun hd => ?_⟩
  let c := robustKsB2A (n+2) k
  have valid := robustKsB2A_valid (n+2) k
  refine ⟨c,valid.1,valid.2,rfl,?_,robustKsB2A_isRobustPINI _ _ _⟩
  intro x r _ _
  let y := (c.toGadget (regInterp (wordInterp k))).output x r 0
  have e : ∑ i, y i = xorSum (x 0) := robustKsB2A_implements _ _ x r 0
  change ∑ i, ((y i).toNat : ZMod q) = ((xorSum (x 0)).toNat : ZMod q)
  rw [← Nat.cast_sum,← e,toNat_sum_words]
  symm
  rw [← ZMod.natCast_mod,Nat.mod_mod_of_dvd _ hd,ZMod.natCast_mod]

end Masking.PINIModQ
