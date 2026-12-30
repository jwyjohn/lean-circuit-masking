/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.BlockLaw
public import Masking.Explore.PINILimits.Words
public import Masking.Explore.PINIModQ.RecA2B

/-!
# Randomness for a modular A2B at intermediate orders

Doubles below the modulus generate every even word at the residue width.
For an odd modulus a wrap at the modulus also generates the low bit.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINILimits PINIConv

variable {q n k m t d : ℕ} {R W : Type*} [Fintype R]

/-- Number of independent bit translations in a block of residue outputs. -/
def blockBits (q : ℕ) := if q % 2 = 1 then Nat.clog 2 q else Nat.clog 2 q - 1

namespace BlockLaw

variable {f : R → Words m d} {i : Fin m}

private theorem combine {x y : BitVec d} (h : Shift f i x) (g : Shift f i y) :
    Shift f i (x ^^^ y) := by
  intro u
  rw [h u, g (Function.update u i _), Function.update_self, Function.update_idem,
    BitVec.xor_assoc]

private theorem even (hd : 2 ≤ d) (h : 2^(d-1) < q)
    (H : ∀ a b, a < q → b < q →
      Shift f i (BitVec.ofNat d a ^^^ BitVec.ofNat d b ^^^ BitVec.ofNat d ((a+b)%q)))
    (v : BitVec d) (hv : par v = false) : Shift f i v := by
  have small (x : ℕ) (hx : x < q) (hp : x%2 = 0) : Shift f i (BitVec.ofNat d x) := by
    have a : x/2 < q := by omega
    have e := H _ _ a a
    rw [BitVec.xor_self,BitVec.zero_xor,show x/2+x/2=x by omega,Nat.mod_eq_of_lt hx] at e
    exact e
  have lo (w : BitVec d) (hw : par w = false) (hl : w.msb = false) : Shift f i w := by
    have he := BitVec.msb_eq_false_iff_two_mul_lt.mp hl
    have half : 2*2^(d-1) = 2^d := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have p : w.toNat%2 = 0 := by simpa [par, BitVec.getLsbD, Nat.testBit_zero] using hw
    simpa using small w.toNat (by omega) p
  cases ms : v.msb with
  | false => exact lo v hv ms
  | true =>
    let u := BitVec.ofNat d (2^(d-1))
    have top : u.toNat = 2^(d-1) := (BitVec.toNat_ofNat ..).trans
      (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    have half : 2*2^(d-1) = 2^d := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have um : u.msb = true := BitVec.msb_eq_true_iff_two_mul_ge.mpr (by rw [top,half])
    have up : 2^(d-1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have up' : par u = false := by simp [par, BitVec.getLsbD, Nat.testBit_zero, top, up]
    have l := lo (v ^^^ u) (by simp [par_xor,hv,up']) (by simp [ms,um])
    have su : Shift f i u := small _ h up
    simpa [BitVec.xor_assoc] using combine l su

private theorem change {u : Words m d} {c : BitVec d} (h : Shift f i (u i ^^^ c)) :
    count f (Function.update u i c) = count f u := by
  simpa [← BitVec.xor_assoc] using (h u).symm

private theorem full (h : ∀ i v, Shift f i v) : (2^d)^m ∣ Fintype.card R := by
  suffices IsUniform f by simpa [Words,Fintype.card_fun,card_word] using this.card_dvd
  apply isUniform_of_count_eq
  intro x y
  have replace (S : Finset (Fin m)) : count f x = count f (S.piecewise y x) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.piecewise_insert,change (h j _),ih]
  simpa using replace Finset.univ

/-- Each translated block contributes the full residue width for odd q,
and all but its low bit for even q. -/
theorem dvd [DecidableEq W] {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    (ht : t < n) (hm : (m+1)*(n-t) ≤ n) (hq : 2 < q) (hk : q ≤ 2^k)
    (hc : CorrectA2BQ q G) (hs : IsPINI G t) :
    (2^blockBits q)^m ∣ Fintype.card R := by
  let d := Nat.clog 2 q
  have hd : 2 ≤ d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa)
  have h := Nat.pow_pred_clog_lt_self 2 (show 1 < q by omega)
  obtain ⟨f,H⟩ := shifts ht hm hk hc hs d (Nat.clog_le_of_le_pow hk)
  have ev := fun i => even hd h (H i)
  unfold blockBits
  split
  next odd =>
    apply full (f := f)
    intro i v
    have a : q-1 < q := by omega
    have b : 1 < q := by omega
    have w := H i _ _ a b
    rw [Nat.sub_add_cancel b.le,Nat.mod_self] at w
    have fit : q ≤ 2^d := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    have p : par (BitVec.ofNat d (q-1)) = false := by
      simp [par, BitVec.getLsbD, Nat.testBit_zero, Nat.mod_eq_of_lt (a.trans_le fit),
        show (q-1)%2 = 0 by omega]
    have one : Shift f i 1 := by
      simpa [← BitVec.xor_assoc] using combine (ev i _ p) w
    cases e : par v with
    | false => exact ev i _ e
    | true =>
      have hv := ev i (v ^^^ 1) (by rw [par_xor_one (by omega),e]; rfl)
      simpa [BitVec.xor_assoc] using combine hv one
  next =>
    apply EvenInvariant.dvd_card (f := f)
    apply evenInvariant_of_update
    intro u i c e
    apply change
    exact ev i _ (by simp [par_xor,e])

end BlockLaw

/-- The block bound in bits for a word tape. The circuit needs no
assumptions on internal wires beyond PINI. -/
theorem blocks_bits_of_isPINI_a2bQ (ht : t < n) (hm : (m+1)*(n-t) ≤ n)
    (hq : 2 < q) (hk : q ≤ 2^k) (c : Rec.Circuit n k)
    (hc : CorrectA2BQ q (c.toGadget (wordInterp k)))
    (hs : IsPINI (c.toGadget (wordInterp k)) t) :
    blockBits q * m ≤ k * c.randCount := by
  have h := BlockLaw.dvd ht hm hq hk hc hs
  rw [tape_card, ← pow_mul] at h
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h

/-- The usual word lower bound holds when the residue supplies at
least k minus one bit translations per block. -/
theorem blocks_le_randCount_of_isPINI_a2bQ (ht : t < n) (hm : (m+1)*(n-t) ≤ n)
    (hq : 2 < q) (hk : q ≤ 2^k) (hb : k-1 ≤ blockBits q) (c : Rec.Circuit n k)
    (hc : CorrectA2BQ q (c.toGadget (wordInterp k)))
    (hs : IsPINI (c.toGadget (wordInterp k)) t) :
    m - m / k ≤ c.randCount := by
  have kp : 1 ≤ k := by by_contra! h; interval_cases k; simp at hk; omega
  exact (word_rounding kp m _).mp ((Nat.mul_le_mul_right m hb).trans
    (blocks_bits_of_isPINI_a2bQ ht hm hq hk c hc hs))

/-- Word counts of correct PINI residue conversions on n plus one shares. -/
def wordCostsQ (n k q t : ℕ) : Set ℕ :=
  {w | ∃ c : Rec.Circuit (n+1) k, c.WellFormed ∧
    CorrectA2BQ q (c.toGadget (wordInterp k)) ∧ IsPINI (c.toGadget (wordInterp k)) t ∧
    c.randCount = w}

/-- The minimum at full order lies between the block bound and the
balanced conversion wherever the latter has room for a carry. -/
theorem a2bQ_word_interval (n k q : ℕ) (hq : 2 < q) (hk : 2*q ≤ 2^k) :
    ∃ w, IsLeast (wordCostsQ n k q n) w ∧ blockBits q * n ≤ k * w ∧
      w ≤ (recA2BQ (n+1) k q).randCount := by
  classical
  have hu : (recA2BQ (n+1) k q).randCount ∈ wordCostsQ n k q n :=
    ⟨_,recA2BQ_wellFormed _ _ _,fun x r => recA2BQ_toNat _ _ _ (by omega) hk x r 0,
      recA2BQ_isPINI _ _ _ _,rfl⟩
  have ne : ∃ w, w ∈ wordCostsQ n k q n := ⟨_,hu⟩
  refine ⟨Nat.find ne, ⟨Nat.find_spec ne, fun _ h => Nat.find_min' ne h⟩, ?_,
    Nat.find_min' ne hu⟩
  obtain ⟨c,_,hc,hs,he⟩ := Nat.find_spec ne
  rw [← he]
  exact blocks_bits_of_isPINI_a2bQ (by omega) (by simp) hq (by omega) c hc hs

end Masking.PINIModQ
