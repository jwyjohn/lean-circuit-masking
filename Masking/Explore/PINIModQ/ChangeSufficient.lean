/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ChangeNecessary
public import Masking.Explore.PINIModQ.Lookup
public import Masking.Explore.PINIMixed.BooleanTree
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Arithmetic shares between two fitting moduli

One branch retains the original additive shares. A second branch
shares their canonical sum in the word ring. A local linear combination
in the target ring reconciles the two possible carry moduli.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIMixed PINIMixed.Pipeline

variable {n k p q : ℕ}

/-- The first coefficient kills source carries. The second kills word carries. -/
theorem change_coefficients (hq : 0 < q) (hk : q ≤ 2^k) (hd : q ∣ p*2^k) :
    ∃ a b : ZMod q, a+b = 1 ∧ a*p = 0 ∧ b*(2^k : ℕ) = 0 := by
  obtain ⟨d,s,hs,e⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have h : 2^d ∣ q := e.symm ▸ dvd_mul_right _ _
  have w : 2^d ∣ 2^k := dvd_word_of_dvd_pow ((Nat.le_of_dvd hq h).trans hk) dvd_rfl
  have z : q ∣ s*2^k := by rw [e,mul_comm s]; exact Nat.mul_dvd_mul w dvd_rfl
  have co : IsCoprime ((2^k : ℕ) : ZMod q) (s : ZMod q) := by
    simpa only [map_natCast] using
      (hs.coprime_two_left.pow_left k).isCoprime.map (Int.castRingHom (ZMod q))
  obtain ⟨x,y,eq⟩ := co
  exact ⟨_,_,eq,by rw [mul_assoc,← Nat.cast_mul,mul_comm (2^k : ℕ),
    (ZMod.natCast_eq_zero_iff _ _).mpr hd,mul_zero],
    by rw [mul_assoc,← Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr z,mul_zero]⟩

/-- A coefficient annihilating a modulus makes reduction invisible in the target ring. -/
theorem mul_mod_eq {a : ZMod q} (h : a*p = 0) (m : ℕ) :
    a*(m : ZMod q) = a*((m%p : ℕ) : ZMod q) := by
  calc
    _ = a*((m%p+p*(m/p) : ℕ) : ZMod q) := by rw [Nat.mod_add_div]
    _ = _ := by rw [Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,h,zero_mul,add_zero]

/-- Take the low `k` bits of the canonical representative in the target
ring. The representative fits when `q ≤ 2^k`. -/
def changeRow (a b : ZMod q) (x y : BitVec k) : BitVec k :=
  residueWord k (a*(x.toNat : ZMod q) + b*(y.toNat : ZMod q))

private theorem mix [NeZero q] {a b : ZMod q} (hpos : 0 < p) (hp : p ≤ 2^k) (hk : q ≤ 2^k)
    (e : a+b = 1) (ha : a*p = 0) (hb : b*(2^k : ℕ) = 0)
    (x y : Words n k)
    (hy : ∑ i, y i = (residueEncoding n k p).decode x) :
    ResidueShares q (fun i => changeRow a b (x i) (y i)) ∧
      ∑ i, ((changeRow a b (x i) (y i)).toNat : ZMod q) =
        (((residueEncoding n k p).decode x).toNat : ZMod q) := by
  refine ⟨fun i => (residueWord_toNat hk _).trans_lt (ZMod.val_lt _),?_⟩
  simp only [changeRow,residueWord_toNat hk,ZMod.natCast_zmod_val,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Nat.cast_sum]
  have dx : ((residueEncoding n k p).decode x).toNat = (∑ i, (x i).toNat)%p := by
    rw [decode_eq_sum,residueWord,← Nat.cast_sum,ZMod.val_natCast,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ hpos).trans_le hp)
  rw [mul_mod_eq ha,← dx,mul_mod_eq hb,← toNat_sum_words,hy,← add_mul,e,one_mul]

/-- Every function of the raw shares has a registered additive realization over the word ring. -/
theorem Lookup.arithmetic (hn : 0 < n) (f : Words n k → BitVec k) :
    ∃ F : Stage n k (Fin 1) (Fin 1), ∀ x r, ∑ i, F.run x r 0 i = f (x 0) := by
  obtain ⟨_,_,_,_,⟨A⟩⟩ := Lookup.universal hn f
  let B := MaskedSum.conversion n k
  refine ⟨A.stage.seq B,fun x r => ?_⟩
  let z := splitTape A.stage.r B.r r
  let y := A.stage.run x z.1
  have e : ∑ i, ((robustKsB2A n k).toGadget (regInterp (wordInterp k))).output y z.2 0 i =
      xorSum (y 0) := robustKsB2A_implements n k y z.2 0
  rw [B.output y z.2 0] at e
  exact e.trans (A.correct x z.1 0)

/-- At every fitting source and target, divisibility suffices even with unrestricted
input words, canonical output words and every secret reduced modulo the target. -/
theorem exists_change_stage (hn : 0 < n) (hp : 0 < p) (hw : p ≤ 2^k)
    (hq : 0 < q) (hk : q ≤ 2^k) (hd : q ∣ p*2^k) :
    ∃ F : Stage n k (Fin 1) (Fin 1), ∀ x r, ResidueShares q (F.run x r 0) ∧
      ∑ i, ((F.run x r 0 i).toNat : ZMod q) =
        (((residueEncoding n k p).decode (x 0)).toNat : ZMod q) := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨a,b,e,ha,hb⟩ := change_coefficients hq hk hd
  obtain ⟨F,hF⟩ := Lookup.arithmetic hn (residueEncoding n k p).decode
  let D := Box.delay n k (0 : Fin 1) F.d
  let sel := fun i : Fin 2 => if i = 0 then Sum.inl (0 : Fin 1) else Sum.inr (0 : Fin 1)
  let L := D.stage.fork F sel D.depth
  let T := Lookup.localPair (k := k) n (changeRow a b)
  refine ⟨L.seq T,fun x r => ?_⟩
  let t := splitTape L.r T.r r
  let u := splitTape D.stage.r F.r t.1
  exact mix hp hw hk e ha hb (x 0) (F.run x u.2 0) (hF x u.2)

end Masking.PINIModQ
