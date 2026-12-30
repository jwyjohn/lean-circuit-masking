/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Necessity
public import Masking.Explore.PINIMixed.TreeConversion
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# A tape condition for changes of encoding

Compare two finite lists of admissible inputs with secrets zero and one.
Each input share has the same multiset in both lists. Single-probe NI
transfers this property to each output share after adjoining the tape.
Summing the resulting equalities in the target ring counts the samples.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIMixed PINIConv

variable {n k p q t : ℕ} {R W : Type*}

/-- The target sum is correct on admissible inputs whose secret fits the target.
Each output position may use any word representative. -/
def Preserves (E : Encoding n (BitVec k)) (P : Words n k → Prop) (q : ℕ)
    (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) : Prop :=
  ∀ (x : Fin 1 → Words n k) (ρ : R), P (x 0) → (E.decode (x 0)).toNat < q →
    ∑ i, ((G.output x ρ 0 i).toNat : ZMod q) = ((E.decode (x 0)).toNat : ZMod q)

/-- Admissible inputs for zero and one, paired separately at each coordinate. -/
structure PairedInputs (E : Encoding n (BitVec k)) (P : Words n k → Prop) (A : Type*) where
  /-- The inputs encoding zero. -/
  left : A → Words n k
  /-- The inputs encoding one. -/
  right : A → Words n k
  /-- The left inputs satisfy the source restriction. -/
  zero : ∀ a, P (left a) ∧ (E.decode (left a)).toNat = 0
  /-- The right inputs satisfy the source restriction. -/
  one : ∀ a, P (right a) ∧ (E.decode (right a)).toNat = 1
  /-- A permutation pairs equal words at any specified input index. -/
  pair : ∀ i, ∃ e : Equiv.Perm A, ∀ a, left a i = right (e a) i

variable {E : Encoding n (BitVec k)} {P : Words n k → Prop} {A : Type*}

/-- A single probe transfers paired input marginals to any additive output statistic. -/
theorem sum_of_paired [Fintype A] [Fintype R] {M : Type*} [AddCommMonoid M]
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W} (h : IsNI G t) (ht : 1 ≤ t)
    (f : BitVec k → M) (x y : A → Words n k)
    (pair : ∀ i, ∃ e : Equiv.Perm A, ∀ a, x a i = y (e a) i) :
    (∑ a, ∑ r, ∑ j, f (G.output (fun _ => x a) r 0 j)) =
      ∑ a, ∑ r, ∑ j, f (G.output (fun _ => y a) r 0 j) := by
  let m (v : A → Words n k) (j : Fin n) : M :=
    ∑ a, ∑ r, f (G.output (fun _ => v a) r 0 j)
  have eq (j : Fin n) : m x j = m y j := by
    obtain ⟨S,c,sim⟩ := h {G.out 0 j} (by simpa using ht)
    have small : (S 0).card ≤ 1 := by simpa using c 0
    obtain ⟨e,he⟩ : ∃ e : Equiv.Perm A, ∀ a, ∀ i ∈ S 0, x a i = y (e a) i := by
      by_cases b : (S 0).Nonempty
      · obtain ⟨i,hi⟩ := b
        obtain ⟨e,he⟩ := pair i
        exact ⟨e, fun a l hl => (Finset.card_le_one.mp small i hi l hl) ▸ he a⟩
      exact ⟨Equiv.refl _,fun _ i hi => (b ⟨i,hi⟩).elim⟩
    refine Fintype.sum_equiv e _ _ fun a => ?_
    have same := (sim.comp (fun o => o ⟨G.out 0 j,by simp⟩))
      (fun _ => x a) (fun _ => y (e a)) (by
        intro i l hl
        rw [Subsingleton.elim i 0] at hl
        exact he a l hl)
    obtain ⟨u,hu⟩ := same.exists_equiv
    exact Fintype.sum_equiv u _ _ fun r => congrArg f (hu r).symm
  have perm (v : A → Words n k) : ∑ j, m v j =
      ∑ a, ∑ r, ∑ j, f (G.output (fun _ => v a) r 0 j) := by
    unfold m
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [← perm,← perm]
  exact Finset.sum_congr rfl fun j _ => eq j

/-- For finite samples and tapes, paired inputs for zero and one,
`1 < q`, `Preserves E P q G` and positive-order NI imply
`q ∣ Fintype.card A * Fintype.card R`. -/
theorem PairedInputs.dvd_card [Fintype A] [Fintype R] (z : PairedInputs E P A)
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W} (hq : 1 < q)
    (hc : Preserves E P q G) (h : IsNI G t) (ht : 1 ≤ t) :
    q ∣ Fintype.card A * Fintype.card R := by
  have total (f : A → Words n k) (b : ℕ) (hb : b < q)
      (u : ∀ a, P (f a) ∧ (E.decode (f a)).toNat = b) :
      ∑ a, ∑ r, ∑ j, ((G.output (fun _ => f a) r 0 j).toNat : ZMod q) =
        Fintype.card A • Fintype.card R • (b : ZMod q) := by
    rw [← Finset.card_univ,← Finset.sum_const]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun r _ =>
      hc (fun _ => f a) r (u a).1 ((u a).2.trans_lt hb),(u a).2,
      Finset.sum_const,Finset.card_univ]
  have w := sum_of_paired h ht (fun v => (v.toNat : ZMod q)) z.left z.right z.pair
  rw [total z.left 0 (by omega) z.zero,total z.right 1 hq z.one] at w
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [nsmul_eq_mul] using w.symm)

/-- On word tapes the odd part of a fitting modulus must divide the sample count. -/
theorem dvd_mul_word {a b : ℕ} (hq : 0 < q) (hk : q ≤ 2^k)
    (h : q ∣ a * 2^b) : q ∣ a * 2^k := by
  obtain ⟨d,s,hs,e⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have hd : 2^d ∣ q := e.symm ▸ dvd_mul_right _ _
  have hw : 2^d ∣ 2^k := dvd_word_of_dvd_pow ((Nat.le_of_dvd hq hd).trans hk) dvd_rfl
  have ds : s ∣ q := e.symm ▸ dvd_mul_left _ _
  have ha := (hs.coprime_two_right.pow_right b).dvd_of_dvd_mul_right (ds.trans h)
  rw [e,mul_comm a]
  exact Nat.mul_dvd_mul hw ha

/-- Necessary condition for any ordinary circuit on a uniform word tape. -/
theorem PairedInputs.word [Fintype A] (z : PairedInputs E P A) (hq : 1 < q)
    (hk : q ≤ 2^k) (c : Rec.Circuit n k)
    (hc : Preserves E P q (c.toGadget (wordInterp k)))
    (h : IsNI (c.toGadget (wordInterp k)) t) (ht : 1 ≤ t) :
    q ∣ Fintype.card A * 2^k := by
  have d := z.dvd_card hq hc h ht
  rw [tape_card] at d
  exact dvd_mul_word (by omega) hk d

/-- A registered circuit obeys the same condition under its actual extended probes. -/
theorem PairedInputs.registered [Fintype A] (z : PairedInputs E P A) (hq : 1 < q)
    (hk : q ≤ 2^k) (c : RegisteredConversion n k)
    (hc : Preserves E P q (c.toGadget (regInterp (wordInterp k))))
    (h : IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) (ht : 1 ≤ t) :
    q ∣ Fintype.card A * 2^k := by
  have d := z.dvd_card hq hc (h.isPINI (c.isExtension_glitchExt _)).isNI ht
  rw [tape_card] at d
  exact dvd_mul_word (by omega) hk d

/-- Two free positions suffice. The inputs are `(a,s-a,0,…)` for each residue `a`. -/
def pairedResidues (n : ℕ) (hp : 1 < p) (hw : p ≤ 2^k) :
    PairedInputs (residueEncoding (n+2) k p) (ResidueShares p) (ZMod p) := by
  letI : Fact (1 < p) := ⟨hp⟩
  let f (s a : ZMod p) : Fin (n+2) → ZMod p := Fin.cons a (Fin.cons (s-a) (fun _ => 0))
  let w (s a : ZMod p) : Words (n+2) k := fun j => residueWord k (f s a j)
  have good (s a : ZMod p) : ResidueShares p (w s a) ∧
      ((residueEncoding (n+2) k p).decode (w s a)).toNat = s.val := by
    refine ⟨fun j => (residueWord_toNat hw _).trans_lt (f s a j).val_lt,?_⟩
    rw [decode_eq_sum,residueWord_toNat hw]
    simp only [w,residueWord_toNat hw,ZMod.natCast_zmod_val]
    simp [f,Fin.sum_univ_succ]
  have one : (1 : ZMod p).val = 1 := by
    simpa [Nat.mod_eq_of_lt hp] using ZMod.val_natCast p 1
  refine ⟨w 0,w 1,fun a => by simpa using good 0 a,fun a => by simpa [one] using good 1 a,?_⟩
  intro j
  refine Fin.cases ⟨Equiv.refl _,fun _ => rfl⟩ (fun i => ?_) j
  refine ⟨Equiv.addRight 1,fun a => ?_⟩
  cases i using Fin.cases with
  | zero => simp [w,f]
  | succ => rfl

end Masking.PINIModQ
