/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.Conversion
import Mathlib.Tactic.Ring

/-!
# The conversion of one bit from Boolean to arithmetic masking modulo `q`

This file proves the properties of the circuits `Masking.b2aBit` and `Masking.secB2ABit`
(Algorithms 6 and 5 of the reference). The correctness holds for each number of shares `n` and each
modulus `q`. The security statements need `q ≠ 0`, because the set of the random values must be
finite. The modulus does not have to be a prime number.

## Main statements

* `Masking.b2aBit_implements`, `Masking.secB2ABit_implements`: correctness.
* `Masking.b2aBit_isNI`: for `q ≠ 0`, the conversion without the final refresh is NI for each
  order (Proposition 3 of the reference).
* `Masking.secB2ABit_isSNI`: for `q ≠ 0`, the conversion with the final refresh is `(n - 1)`-SNI
  (Proposition 4 of the reference).
* `Masking.secB2ABit_probing_bits`: for `q ≠ 0`, for `n + 1` shares, and for random Boolean
  sharings of a bit, each set of at most `n` wires has a distribution that does not depend on the
  bit.
* `Masking.secB2ABit_size`: for `n ≥ 1`, the number of gates is `(7 * n ^ 2 - n - 6) / 2`.
* `Masking.secB2ABit_randCount`: the number of random values is `n * (n - 1)`.
* `Masking.secB2ABit_ops`: for `n ≥ 1`, the number of gates and random values is
  `(9 * n ^ 2 - 3 * n - 6) / 2`.

For `n = 0`, the circuits have no gate, and the closed formulas for the number of gates are not
true.

## References

* T. Schneider, C. Paglialonga, T. Oder, T. Güneysu, *Efficiently Masking Binomial Sampling at
  Arbitrary Orders for Lattice-Based Crypto*, PKC 2019.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits B2ABit
open MaskedMatrix (Pair acc ext)

namespace ModQ

variable {q N n : ℕ}

/-! ### The numbering of the random values -/

/-- The number of random values before stage `m`: the triangular number `m * (m - 1) / 2`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + m

private theorem succ_sq (m : ℕ) : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring

theorem randId_add (m n a b : ℕ) : randId m n a + b = randId m n (a + b) :=
  Nat.add_assoc _ _ _

theorem two_mul_tri (n : ℕ) : 2 * tri n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, succ_sq]
    omega

theorem tri_eq (n : ℕ) : tri n = n * (n - 1) / 2 := by
  have h := two_mul_tri n
  have h' := two_mul_card_pair n
  have h'' := card_pair n
  omega

theorem tri_add_tri (n : ℕ) : tri n + tri n = n * (n - 1) := by
  have h := two_mul_tri n
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.mul_succ (n + 1) n] at h
    rw [Nat.add_sub_cancel]
    omega

theorem tri_pred (n : ℕ) : tri (n - 1 + 1) = tri n := by
  cases n <;> rfl

theorem tri_add_le {a b : ℕ} (h : a < b) : tri a + a ≤ tri b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [tri]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have := ih h
      omega
    · exact le_rfl

/-- The position of the random value `l` of stage `m`. -/
def convIdx (p : Pair n) : ℕ := tri p.1.2 + p.1.1

theorem convIdx_lt (p : Pair n) : convIdx p < tri n := by
  have h₁ : p.1.1.val < p.1.2.val := p.2
  have h₂ := tri_add_le p.1.2.isLt
  unfold convIdx
  omega

theorem convIdx_inj : Function.Injective (convIdx (n := n)) := by
  intro p p' h
  have h₁ : p.1.1.val < p.1.2.val := p.2
  have h₂ : p'.1.1.val < p'.1.2.val := p'.2
  unfold convIdx at h
  rcases lt_trichotomy p.1.2.val p'.1.2.val with hlt | heq | hlt
  · have := tri_add_le hlt
    omega
  · rw [heq] at h
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext heq))
  · have := tri_add_le hlt
    omega

/-! ### Execution -/

section Run

variable (Φ : Fn q N → Prop)

private theorem run_expand (base : ℕ) (as : ℕ → WireId) (s : State q N)
    (A R : (Fin N → ZMod q) → ℕ → ZMod q) (m : ℕ)
    (ha : ∀ l ≤ m, Has s (as l) fun z => A z l)
    (hN : base + s.nextRand + m < N)
    (hr : ∀ l ≤ m, ∀ z, look z (base + s.nextRand + l) = R z l)
    (hdiff : ∀ l ≤ m, Φ fun z => A z l - R z l)
    (hsum : ∀ l ≤ m, Φ fun z => maskSum (R z) l) :
    ∃ bs t, expandM base as m s = (bs, t) ∧ Step Φ s t (2 * m + 1) (m + 1) 0 ∧
      ∀ l ≤ m + 1, Has t (bs l) fun z => masked (A z) (R z) m l := by
  induction m with
  | zero =>
    obtain ⟨u, eu, hu, hr₀⟩ := run_rand Φ s base (by omega)
    have hr' : Has u (base + s.nextRand) fun z => R z 0 := hr₀.congr fun z => hr 0 le_rfl z
    obtain ⟨b, t, et, ht, hb⟩ := run_sub Φ ((ha 0 le_rfl).keep hu) hr' (hdiff 0 le_rfl)
    refine ⟨_, t, by simp only [expandM, BuildM.bind_apply, BuildM.pure_apply, eu, et]; rfl,
      (hu.trans ht).cast rfl rfl rfl, fun l hl => ?_⟩
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    · exact hb.congr fun z => by simp [masked]
    · exact (hr'.keep ht).congr fun z => by simp [masked, maskSum]
  | succ m ih =>
    obtain ⟨bs, s₁, e₁, h₁, hbs⟩ := ih (fun l hl => ha l (by omega)) (by omega)
      (fun l hl => hr l (by omega)) (fun l hl => hdiff l (by omega)) fun l hl => hsum l (by omega)
    have hn := h₁.rand
    have hid : base + s₁.nextRand = base + s.nextRand + (m + 1) := by omega
    obtain ⟨s₂, e₂, h₂, hr₀⟩ := run_rand Φ s₁ base (by omega)
    have hr' : Has s₂ (base + s₁.nextRand) fun z => R z (m + 1) :=
      hr₀.congr fun z => by rw [hid]; exact hr (m + 1) le_rfl z
    obtain ⟨b, s₃, e₃, h₃, hb⟩ := run_sub Φ (((ha (m + 1) le_rfl).keep h₁).keep h₂) hr'
      (hdiff (m + 1) le_rfl)
    have hs (z) : masked (A z) (R z) m (m + 1) + R z (m + 1) = maskSum (R z) (m + 1) := by
      simp [masked, maskSum, Finset.sum_range_succ _ (m + 1)]
    obtain ⟨a, s₄, e₄, h₄, ha'⟩ := run_add Φ (((hbs (m + 1) le_rfl).keep h₂).keep h₃)
      (hr'.keep h₃) (by rw [funext hs]; exact hsum (m + 1) le_rfl)
    refine ⟨_, s₄, by
      simp only [expandM, BuildM.bind_apply, BuildM.pure_apply, e₁, e₂, e₃, e₄]; rfl,
      (((h₁.trans h₂).trans h₃).trans h₄).cast (by omega) (by omega) rfl, fun l hl => ?_⟩
    by_cases hl₂ : l = m + 2
    · subst hl₂
      rw [ite_eq_left rfl]
      exact ha'.congr fun z => (hs z).trans (by simp [masked])
    rw [ite_eq_right hl₂]
    by_cases hl₁ : l = m + 1
    · subst hl₁
      rw [ite_eq_left rfl]
      exact (hb.keep h₄).congr fun z => by simp [masked]
    · rw [ite_eq_right hl₁]
      refine (((hbs l (by omega)).keep h₂).keep h₃).keep h₄ |>.congr fun z => ?_
      simp [masked, show l ≤ m by omega, show l ≤ m + 1 by omega]

private theorem run_twist (bs : ℕ → WireId) (x : WireId) (s : State q N)
    (B : (Fin N → ZMod q) → ℕ → ZMod q) (X : Fn q N) (L : ℕ)
    (hb : ∀ l < L, Has s (bs l) fun z => B z l) (hx : Has s x X)
    (h₁ : ∀ l < L, Φ fun z => B z l * X z)
    (h₂ : ∀ l < L, Φ fun z => B z l * X z + B z l * X z)
    (h₃ : ∀ l < L, Φ fun z => twist (B z l) (X z)) :
    ∃ cs t, twistM bs x L s = (cs, t) ∧ Step Φ s t (3 * L) 0 L ∧
      ∀ l < L, Has t (cs l) fun z => twist (B z l) (X z) := by
  induction L with
  | zero => exact ⟨bs, s, rfl, .refl s, by simp⟩
  | succ L ih =>
    obtain ⟨cs, s₁, e₁, t₁, hcs⟩ := ih (fun l hl => hb l (by omega)) (fun l hl => h₁ l (by omega))
      (fun l hl => h₂ l (by omega)) fun l hl => h₃ l (by omega)
    have hbL := (hb L (by omega)).keep t₁
    obtain ⟨p, s₂, e₂, t₂, hp⟩ := run_mul Φ hbL (hx.keep t₁) (h₁ L (by omega))
    obtain ⟨d, s₃, e₃, t₃, hd⟩ := run_add Φ hp hp (h₂ L (by omega))
    obtain ⟨c, s₄, e₄, t₄, hc⟩ := run_sub Φ ((hbL.keep t₂).keep t₃) hd (h₃ L (by omega))
    refine ⟨_, s₄, by
      simp only [twistM, BuildM.bind_apply, BuildM.pure_apply, e₁, e₂, e₃, e₄]; rfl,
      (((t₁.trans t₂).trans t₃).trans t₄).cast (by omega) rfl rfl, fun l hl => ?_⟩
    by_cases h : l = L
    · subst h
      rw [Function.update_self]
      exact hc
    · rw [Function.update_of_ne h]
      exact (((hcs l (by omega)).keep t₂).keep t₃).keep t₄

/-- The number of gates of the stages `1, …, m`. -/
def convGates : ℕ → ℕ
  | 0 => 0
  | m + 1 => convGates m + (5 * m + 8)

/-- The number of multiplication gates of the stages `1, …, m`. -/
def convMuls : ℕ → ℕ
  | 0 => 0
  | m + 1 => convMuls m + (m + 2)

/-- The program of Algorithm 6 computes the shares `B2ABit.shareOf`. -/
theorem run_conv (base : ℕ) (xs : ℕ → WireId) (s : State q N)
    (X : (Fin N → ZMod q) → ℕ → ZMod q) (R : (Fin N → ZMod q) → ℕ → ℕ → ZMod q)
    (hx : ∀ i < n, Has s (xs i) fun z => X z i)
    (hr : ∀ m l, l < m → m < n → ∀ z, look z (base + s.nextRand + tri m + l) = R z m l)
    (hΦ : ∀ w : B2ABit.Wire, w.Valid n → Φ fun z => w.value (X z) (R z))
    (m : ℕ) (hm : m ≤ n - 1) (hN : base + s.nextRand + tri (m + 1) ≤ N) :
    ∃ as t, convM base xs m s = (as, t) ∧ Step Φ s t (convGates m) (tri (m + 1)) (convMuls m) ∧
      ∀ l ≤ m, l < n → Has t (as l) fun z => shareOf (X z) (R z) m l := by
  induction m with
  | zero =>
    refine ⟨xs, s, rfl, .refl s, fun l hl hn => ?_⟩
    obtain rfl : l = 0 := by omega
    exact hx 0 hn
  | succ m ih =>
    have hmn : m + 1 < n := by omega
    have htri : tri (m + 1 + 1) = tri (m + 1) + (m + 1) := rfl
    obtain ⟨as, s₁, e₁, t₁, has⟩ := ih (by omega) (by omega)
    have hn := t₁.rand
    obtain ⟨bs, s₂, e₂, t₂, hbs⟩ := run_expand Φ base as s₁ (fun z => shareOf (X z) (R z) m)
      (fun z => R z (m + 1)) m (fun l hl => has l hl (by omega)) (by omega)
      (fun l hl z => (congrArg (look z) (show base + s₁.nextRand + l =
        base + s.nextRand + tri (m + 1) + l by omega)).trans (hr (m + 1) l (by omega) hmn z))
      (fun l hl => hΦ (.diff m l) ⟨hl, hmn⟩) fun l hl => hΦ (.sum m l) ⟨hl, hmn⟩
    have hxm := ((hx (m + 1) hmn).keep t₁).keep t₂
    obtain ⟨cs, s₃, e₃, t₃, hcs⟩ := run_twist Φ bs (xs (m + 1)) s₂
      (fun z => masked (shareOf (X z) (R z) m) (R z (m + 1)) m) (fun z => X z (m + 1)) (m + 2)
      (fun l hl => hbs l (by omega)) hxm (fun l hl => hΦ (.prod m l) ⟨by omega, hmn⟩)
      (fun l hl => hΦ (.dbl m l) ⟨by omega, hmn⟩) fun l hl => hΦ (.twist m l) ⟨by omega, hmn⟩
    obtain ⟨c, s₄, e₄, t₄, hc⟩ := run_add Φ (hcs 0 (by omega)) (hxm.keep t₃)
      (hΦ (.out (m + 1) 0) ⟨Nat.zero_le _, hmn⟩)
    refine ⟨_, s₄, by simp only [convM, BuildM.bind_apply, BuildM.pure_apply, e₁, e₂, e₃, e₄]; rfl,
      (((t₁.trans t₂).trans t₃).trans t₄).cast ?_ ?_ ?_, fun l hl _ => ?_⟩
    · rw [convGates]
      omega
    · omega
    · rw [convMuls]
      omega
    · by_cases h : l = 0
      · subst h
        rw [Function.update_self]
        exact hc.congr fun z => by simp [shareOf]
      · rw [Function.update_of_ne h]
        exact ((hcs l (by omega)).keep t₄).congr fun z => by simp [shareOf, h]

/-- The number of gates of the conversion of one bit. -/
def bitGates (n : ℕ) : ℕ := convGates (n - 1) + n * (n - 1)

/-- The program of Algorithm 5 computes the refresh of the shares `B2ABit.shareOf`. -/
theorem run_secB2ABit (base : ℕ) (xs : ℕ → WireId) (s : State q N)
    (X : (Fin N → ZMod q) → ℕ → ZMod q) (R : (Fin N → ZMod q) → ℕ → ℕ → ZMod q)
    (hx : ∀ i < n, Has s (xs i) fun z => X z i)
    (hr : ∀ m l, l < m → m < n → ∀ z, look z (base + s.nextRand + tri m + l) = R z m l)
    (hN : base + s.nextRand + n * (n - 1) ≤ N)
    (hΦ : ∀ w : B2ABit.Wire, w.Valid n → Φ fun z => w.value (X z) (R z))
    (hΦ' : ∀ (i : Fin n) T, Φ fun z => acc (diag fun j : Fin n => shareOf (X z) (R z) (n - 1) j)
      (rnd (base + s.nextRand + tri n) z) i T) :
    ∃ ys t, secB2ABitM n base xs s = (ys, t) ∧
      Step Φ s t (bitGates n) (n * (n - 1)) (convMuls (n - 1)) ∧
      ∀ i, Has t (ys i) fun z => acc (diag fun j : Fin n => shareOf (X z) (R z) (n - 1) j)
        (rnd (base + s.nextRand + tri n) z) i Finset.univ := by
  have h₂ := tri_add_tri n
  have ht := tri_pred n
  obtain ⟨as, u, eu, hu, has⟩ := run_conv Φ base xs s X R hx hr hΦ (n - 1) le_rfl (by omega)
  have hn : base + u.nextRand = base + s.nextRand + tri n := by
    have := hu.rand
    omega
  obtain ⟨ys, t, et, ht', hy⟩ := run_refresh Φ base u (fun i : Fin n => as i)
    (fun z j => shareOf (X z) (R z) (n - 1) j)
    (fun i => has i (by have := i.isLt; omega) i.isLt)
    (by rw [hn, ← tri_eq]; omega) (by rw [hn]; exact hΦ')
  rw [hn] at hy
  refine ⟨ys, t, ?_, (hu.trans ht').cast rfl ?_ rfl, hy⟩
  · simp only [secB2ABitM, BuildM.bind_apply, eu, et]
  · rw [← tri_eq]
    omega

end Run

/-! ### The functions of the input vector -/

/-- The Boolean sharing `u` in the input vector, as a function on the natural numbers. -/
def bitShares (n u : ℕ) (z : Fin N → ZMod q) (i : ℕ) : ZMod q :=
  if i < n then look z (shareId n u i) else 0

/-- The random values of the stages, when the first one is the circuit input `b`. -/
def bitRnd (n b : ℕ) (z : Fin N → ZMod q) (m l : ℕ) : ZMod q :=
  if l < m ∧ m < n then look z (b + tri m + l) else 0

section Inputs

variable {k r : ℕ} (x : Fin k → Fin n → ZMod q) (ρ : Fin r → ZMod q)

theorem bitShares_inputs (u : Fin k) : bitShares n u (inputs x ρ) = extX (x u) := by
  funext i
  unfold bitShares extX
  split
  · rename_i h
    exact look_share x ρ u ⟨i, h⟩
  · rfl

theorem bitRnd_inputs {off : ℕ} (hoff : off + tri n ≤ r) :
    bitRnd n (randId k n off) (inputs x ρ) =
      extR fun p : Pair n => ρ ⟨off + convIdx p, by have := convIdx_lt p; omega⟩ := by
  funext m l
  unfold bitRnd extR
  split
  · rename_i h
    have hlt : tri m + l < tri n :=
      convIdx_lt (⟨(⟨l, h.1.trans h.2⟩, ⟨m, h.2⟩), h.1⟩ : Pair n)
    rw [randId_add, randId_add, Nat.add_assoc]
    exact look_rand x ρ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt off) hoff)
  · rfl

theorem rnd_block {off : ℕ} (hoff : off + n * (n - 1) / 2 ≤ r) {i j : Fin n} (h : i < j) :
    rnd (randId k n off) (inputs x ρ) i j =
      ext (fun p : Pair n => ρ ⟨off + pairIdx p.1.1 p.1.2, by
        have := pairIdx_lt p.2; omega⟩) i j := by
  rw [ext, dite_eq_left h, rnd, randId_add]
  exact look_rand x ρ _

end Inputs

/-! ### The semantic gadgets -/

/-- The bijection of the random values of the conversion without the final refresh. -/
noncomputable def convEquiv (n q : ℕ) :
    (Fin (n * (n - 1) / 2) → ZMod q) ≃ (Pair n → ZMod q) :=
  randEquiv _ convIdx (fun p => by rw [← tri_eq]; exact convIdx_lt p) convIdx_inj (card_pair n)

/-- The semantic gadget of the conversion of one bit: the refresh after the conversion. -/
abbrev secSem (n q : ℕ) := (refreshSem n q).comp (B2ABit.sem n (ZMod q))

theorem secSem_isSNI (n q : ℕ) [NeZero q] : IsSNI (secSem n q) (n - 1) :=
  (refreshSem_isSNI n q).comp_isNI (B2ABit.sem_isNI n (ZMod q) (n - 1))

theorem secSem_implements (n q : ℕ) :
    Implements (secSem n q) (bitEncoding n (ZMod q)) (addEncoding n (ZMod q)) (fun s => s) := by
  intro x r k
  exact (refreshSem_implements n q _ r.2 k).trans (B2ABit.sem_implements n (ZMod q) x r.1 k)

/-- Each random value is the value of a wire. -/
theorem secSem_exists_rand (p : Pair n ⊕ Pair n) :
    ∃ w, ∀ x r, (secSem n q).wire w x r = Sum.elim r.1 r.2 p := by
  rcases p with p | p
  · obtain ⟨w, hw⟩ := exists_rand_wire (V := ZMod q) p
    exact ⟨.inl w, fun x r => hw x r.1⟩
  · exact ⟨.inr (.rand p), fun _ _ => rfl⟩

/-- The position of a random value in a block of the conversion of one bit. -/
def bitIdx : Pair n ⊕ Pair n → ℕ
  | .inl p => convIdx p
  | .inr p => tri n + pairIdx p.1.1 p.1.2

theorem bitIdx_lt (p : Pair n ⊕ Pair n) : bitIdx p < n * (n - 1) := by
  have h := tri_add_tri n
  have h' := tri_eq n
  rcases p with p | p
  · have := convIdx_lt p
    simp only [bitIdx]
    omega
  · have := pairIdx_lt p.2
    simp only [bitIdx]
    omega

theorem bitIdx_inj : Function.Injective (bitIdx (n := n)) := by
  rintro (p | p) (p' | p') h
  · exact congrArg _ (convIdx_inj h)
  · have := convIdx_lt p
    simp only [bitIdx] at h
    omega
  · have := convIdx_lt p'
    simp only [bitIdx] at h
    omega
  · exact congrArg _ (pairIdx_inj (Nat.add_left_cancel h))

theorem card_bitIdx (n : ℕ) : Fintype.card (Pair n ⊕ Pair n) = n * (n - 1) := by
  rw [Fintype.card_sum, card_pair, ← tri_eq, tri_add_tri]

/-- The bijection of the random values of the conversion of one bit. -/
noncomputable def bitEquiv (n q : ℕ) :
    (Fin (n * (n - 1)) → ZMod q) ≃ (Pair n → ZMod q) × (Pair n → ZMod q) :=
  (randEquiv _ bitIdx bitIdx_lt bitIdx_inj (card_bitIdx n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- The sums of the final refresh, for one block of random values. -/
theorem acc_block {k r : ℕ} (x : Fin k → Fin n → ZMod q) (ρ : Fin r → ZMod q) (u : Fin k)
    {off : ℕ} (hoff : off + n * (n - 1) ≤ r) (i : Fin n) (T : Finset (Fin n)) :
    acc (diag fun j : Fin n => shareOf (bitShares n u (inputs x ρ))
        (bitRnd n (randId k n off) (inputs x ρ)) (n - 1) j)
      (rnd (randId k n off + tri n) (inputs x ρ)) i T =
    (secSem n q).wire (.inr (.acc i T)) (fun _ => x u)
      (fun p => ρ ⟨off + bitIdx (.inl p), by have := bitIdx_lt (.inl p); omega⟩,
        fun p => ρ ⟨off + bitIdx (.inr p), by have := bitIdx_lt (.inr p); omega⟩) := by
  have h := tri_add_tri n
  have h' := tri_eq n
  rw [bitShares_inputs, bitRnd_inputs x ρ (by omega), randId_add,
    acc_congr fun i j h => rnd_block x ρ (off := off + tri n) (by omega) h]
  simp only [Nat.add_assoc]
  rfl

end ModQ

/-! ### The conversion without the final refresh -/

section Conv

open ModQ

variable {q n : ℕ}

private theorem run_b2aBit (Φ : Fn q (1 * n + n * (n - 1) / 2) → Prop)
    (hΦ : ∀ w : B2ABit.Wire, w.Valid n → Φ fun z =>
      w.value (bitShares n 0 z) (bitRnd n (randId 1 n 0) z)) :
    ∃ (ys : Fin n → WireId) (t : _), (b2aBitBody n q).run' = ([List.ofFn ys], t) ∧
      Step Φ (BuildState.empty _ _) t (convGates (n - 1)) (n * (n - 1) / 2) (convMuls (n - 1)) ∧
      ∀ i : Fin n, Has t (ys i) fun z =>
        shareOf (bitShares n 0 z) (bitRnd n (randId 1 n 0) z) (n - 1) i := by
  have ht := (tri_pred n).trans (tri_eq n)
  obtain ⟨as, t, et, hs, ha⟩ := run_conv Φ (randId 1 n 0) (shareId n 0) (BuildState.empty _ _)
    (bitShares n 0) (bitRnd n (randId 1 n 0))
    (fun i hi => (has_input _ (shareId_lt _ (0 : Fin 1) ⟨i, hi⟩)).congr fun z => by
      simp [bitShares, hi])
    (fun m l hl hm z => by simp [bitRnd, hl, hm, BuildState.empty]) hΦ (n - 1) le_rfl
    (by rw [ht]; exact le_rfl)
  refine ⟨fun i => as i, t, ?_, hs.cast rfl ht rfl,
    fun i => ha i (by have := i.isLt; omega) i.isLt⟩
  simp only [BuildM.run', b2aBitBody, BuildM.bind_apply, BuildM.pure_apply, et]

private theorem conv_inputs (x : Fin 1 → Fin n → ZMod q) (ρ : Fin (n * (n - 1) / 2) → ZMod q) :
    bitShares n 0 (inputs x ρ) = extX (x 0) ∧
      bitRnd n (randId 1 n 0) (inputs x ρ) = extR (convEquiv n q ρ) := by
  refine ⟨bitShares_inputs x ρ 0, ?_⟩
  rw [bitRnd_inputs x ρ (off := 0) (by rw [tri_eq]; omega)]
  simp only [Nat.zero_add]
  rfl

theorem ModQ.b2aBit_refines (n q : ℕ) :
    ((b2aBit n q).toGadget (modInterp q)).Refines (B2ABit.sem n (ZMod q)) (convEquiv n q) := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_b2aBit (Carried (B2ABit.sem n (ZMod q)) (convEquiv n q))
    fun w hw => ⟨⟨w, hw⟩, fun x ρ => by
      beta_reduce
      rw [(conv_inputs x ρ).1, (conv_inputs x ρ).2]
      rfl⟩
  refine refines_of_run et _ _ ⟨⟨.zero, trivial⟩, fun _ _ => rfl⟩ (ht.cov (covered_inputs
    (fun i j => ⟨⟨.share j, j.isLt⟩, fun x ρ => ?_⟩) fun u => ?_)) fun x ρ j => ?_
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [B2ABit.sem, Wire.value, extX]
  · obtain ⟨p, hp⟩ := exists_randEquiv (convIdx (n := n))
      (fun p => by rw [← tri_eq]; exact convIdx_lt p) convIdx_inj (card_pair n) u
    obtain ⟨w, hw⟩ := exists_rand_wire (V := ZMod q) p
    exact ⟨w, fun x ρ => (hw x _).trans (congrArg ρ (Fin.ext hp))⟩
  · rw [(hy j).val, (conv_inputs x ρ).1, (conv_inputs x ρ).2]
    rfl

end Conv

theorem b2aBit_buildOk (n q : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (n * (n - 1) / 2) (b2aBitBody n q) = true := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_b2aBit (n := n) (q := q) (fun _ => True) fun _ _ => trivial
  exact ModQ.buildOk_ofFn et ht.ok (ht.rand.trans (Nat.zero_add _)) fun j => (hy j).lt

/-- Correctness: the arithmetic shares are a sharing of the XOR of the Boolean shares. -/
theorem b2aBit_implements (n q : ℕ) :
    Implements ((b2aBit n q).toGadget (modInterp q)) (bitEncoding n (ZMod q))
      (addEncoding n (ZMod q)) (fun s => s) :=
  (ModQ.b2aBit_refines n q).implements (B2ABit.sem_implements n (ZMod q))

/-- The conversion without the final refresh is NI for each order (Proposition 3 of the
reference). The input shares are arbitrary elements of `ZMod q`. The statement for the order
`n - 1` is equivalent: for `n` or more probes, a simulation can use all shares. -/
theorem b2aBit_isNI (n q t : ℕ) [NeZero q] :
    IsNI ((b2aBit n q).toGadget (modInterp q)) t :=
  (ModQ.b2aBit_refines n q).isNI (B2ABit.sem_isNI n (ZMod q) t)

/-! ### The conversion with the final refresh -/

section Sec

open ModQ

variable {q n : ℕ}

private theorem run_secBit (Φ : Fn q (1 * n + n * (n - 1)) → Prop)
    (hΦ : ∀ w : B2ABit.Wire, w.Valid n → Φ fun z =>
      w.value (bitShares n 0 z) (bitRnd n (randId 1 n 0) z))
    (hΦ' : ∀ (i : Fin n) T, Φ fun z =>
      acc (diag fun j : Fin n => shareOf (bitShares n 0 z) (bitRnd n (randId 1 n 0) z) (n - 1) j)
        (rnd (randId 1 n 0 + tri n) z) i T) :
    ∃ (ys : Fin n → WireId) (t : _), (secB2ABitBody n q).run' = ([List.ofFn ys], t) ∧
      Step Φ (BuildState.empty _ _) t (bitGates n) (n * (n - 1)) (convMuls (n - 1)) ∧
      ∀ i : Fin n, Has t (ys i) fun z =>
        acc (diag fun j : Fin n => shareOf (bitShares n 0 z) (bitRnd n (randId 1 n 0) z) (n - 1) j)
          (rnd (randId 1 n 0 + tri n) z) i Finset.univ := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_secB2ABit Φ (randId 1 n 0) (shareId n 0)
    (BuildState.empty _ _) (bitShares n 0) (bitRnd n (randId 1 n 0))
    (fun i hi => (has_input _ (shareId_lt _ (0 : Fin 1) ⟨i, hi⟩)).congr fun z => by
      simp [bitShares, hi])
    (fun m l hl hm z => by simp [bitRnd, hl, hm, BuildState.empty]) le_rfl hΦ hΦ'
  refine ⟨ys, t, ?_, ht, hy⟩
  simp only [BuildM.run', secB2ABitBody, BuildM.bind_apply, BuildM.pure_apply, et]

private theorem sec_conv (x : Fin 1 → Fin n → ZMod q) (ρ : Fin (n * (n - 1)) → ZMod q) :
    bitShares n 0 (inputs x ρ) = extX (x 0) ∧
      bitRnd n (randId 1 n 0) (inputs x ρ) = extR (bitEquiv n q ρ).1 := by
  have h := tri_add_tri n
  refine ⟨bitShares_inputs x ρ 0, ?_⟩
  rw [bitRnd_inputs x ρ (off := 0) (by omega)]
  simp only [Nat.zero_add]
  rfl

private theorem sec_acc (x : Fin 1 → Fin n → ZMod q) (ρ : Fin (n * (n - 1)) → ZMod q)
    (i : Fin n) (T : Finset (Fin n)) :
    acc (diag fun j : Fin n => shareOf (bitShares n 0 (inputs x ρ))
        (bitRnd n (randId 1 n 0) (inputs x ρ)) (n - 1) j)
      (rnd (randId 1 n 0 + tri n) (inputs x ρ)) i T =
        (secSem n q).wire (.inr (.acc i T)) x (bitEquiv n q ρ) := by
  refine (acc_block x ρ 0 (off := 0) (by omega) i T).trans ?_
  simp only [Nat.zero_add]
  rfl

theorem ModQ.secB2ABit_refines (n q : ℕ) :
    ((secB2ABit n q).toGadget (modInterp q)).Refines (secSem n q) (bitEquiv n q) := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_secBit (Carried (secSem n q) (bitEquiv n q))
    (fun w hw => ⟨.inl ⟨w, hw⟩, fun x ρ => by
      beta_reduce
      rw [(sec_conv x ρ).1, (sec_conv x ρ).2]
      rfl⟩)
    fun i T => ⟨.inr (.acc i T), fun x ρ => sec_acc x ρ i T⟩
  refine refines_of_run et _ _ ⟨.inr .zero, fun _ _ => rfl⟩ (ht.cov (covered_inputs
    (fun i j => ⟨.inl ⟨.share j, j.isLt⟩, fun x ρ => ?_⟩) fun u => ?_)) fun x ρ j => ?_
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [Gadget.comp, B2ABit.sem, Wire.value, extX]
  · obtain ⟨p, hp⟩ := exists_randEquiv (bitIdx (n := n)) bitIdx_lt bitIdx_inj (card_bitIdx n) u
    obtain ⟨w, hw⟩ := secSem_exists_rand (q := q) p
    exact ⟨w, fun x ρ => (hw x _).trans (by cases p <;> exact congrArg ρ (Fin.ext hp))⟩
  · rw [(hy j).val]
    exact sec_acc x ρ j _

end Sec

theorem secB2ABit_buildOk (n q : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (n * (n - 1)) (secB2ABitBody n q) = true := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_secBit (n := n) (q := q) (fun _ => True)
    (fun _ _ => trivial) fun _ _ => trivial
  exact ModQ.buildOk_ofFn et ht.ok (ht.rand.trans (Nat.zero_add _)) fun j => (hy j).lt

/-- Correctness: the arithmetic shares are a sharing of the XOR of the Boolean shares. -/
theorem secB2ABit_implements (n q : ℕ) :
    Implements ((secB2ABit n q).toGadget (modInterp q)) (bitEncoding n (ZMod q))
      (addEncoding n (ZMod q)) (fun s => s) :=
  (ModQ.secB2ABit_refines n q).implements (ModQ.secSem_implements n q)

/-- Correctness for shares that are bits: the sum of the output shares modulo `q` is the XOR of
the input bits. -/
theorem secB2ABit_bits (n q : ℕ) (b : Fin n → Bool) (r : Fin (n * (n - 1)) → ZMod q) :
    ∑ j, ((secB2ABit n q).toGadget (modInterp q)).output (fun _ j => ringBit (b j)) r 0 j =
      ringBit ((boolEncoding n).decode b) :=
  (secB2ABit_implements n q (fun _ j => ringBit (b j)) r 0).trans (bitEncoding_bits b)

/-- The conversion of one bit is `(n - 1)`-SNI (Proposition 4 of the reference). The input shares
are arbitrary elements of `ZMod q`. -/
theorem secB2ABit_isSNI (n q : ℕ) [NeZero q] :
    IsSNI ((secB2ABit n q).toGadget (modInterp q)) (n - 1) :=
  (ModQ.secB2ABit_refines n q).isSNI (ModQ.secSem_isSNI n q)

/-- Probing security for bits: for uniformly random Boolean sharings of a bit, the values on each
set of at most `n` wires of the conversion with `n + 1` shares have a distribution that does not
depend on the bit. -/
theorem secB2ABit_probing_bits (n q : ℕ) [NeZero q]
    (P : Finset (Option (Wire (secB2ABit (n + 1) q).inputCount (secB2ABit (n + 1) q).size)))
    (hP : P.card ≤ n) (s s' : Fin 1 → Bool) :
    SameDist
      (fun p : ((i : Fin 1) → (boolEncoding (n + 1)).Sharing (s i)) ×
          (Fin (secB2ABit (n + 1) q).randCount → ZMod q) =>
        ((secB2ABit (n + 1) q).toGadget (modInterp q)).obs P
          (fun i j => ringBit ((p.1 i).1 j)) p.2)
      (fun p : ((i : Fin 1) → (boolEncoding (n + 1)).Sharing (s' i)) ×
          (Fin (secB2ABit (n + 1) q).randCount → ZMod q) =>
        ((secB2ABit (n + 1) q).toGadget (modInterp q)).obs P
          (fun i j => ringBit ((p.1 i).1 j)) p.2) :=
  (secB2ABit_isSNI (n + 1) q).isNI.sameDist_embedded (boolEncoding_isPrivate n) ringBit P hP s s'

/-! ### The cost -/

namespace ModQ

theorem two_mul_convGates (m : ℕ) : 2 * convGates m = 5 * (m * m) + 11 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [convGates, succ_sq]
    omega

theorem two_mul_convMuls (m : ℕ) : 2 * convMuls m = m * m + 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [convMuls, succ_sq]
    omega

theorem two_mul_bitGates (n : ℕ) (hn : 1 ≤ n) : 2 * bitGates n + n + 6 = 7 * (n * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := two_mul_convGates m
  have e : (m + 1) * m = m * m + m := by ring
  rw [bitGates, Nat.add_sub_cancel, succ_sq]
  omega

end ModQ

theorem b2aBit_size (n q : ℕ) : (b2aBit n q).size = ModQ.convGates (n - 1) := by
  obtain ⟨ys, t, et, ht, _⟩ := run_b2aBit (n := n) (q := q) (fun _ => True) fun _ _ => trivial
  change (b2aBitBody n q).run'.2.size = _
  rw [et, ht.size]
  exact Nat.zero_add _

theorem secB2ABit_size_eq (n q : ℕ) : (secB2ABit n q).size = ModQ.bitGates n := by
  obtain ⟨ys, t, et, ht, _⟩ := run_secBit (n := n) (q := q) (fun _ => True)
    (fun _ _ => trivial) fun _ _ => trivial
  change (secB2ABitBody n q).run'.2.size = _
  rw [et, ht.size]
  exact Nat.zero_add _

/-- For at least one share, the number of gates is `(7 * n ^ 2 - n - 6) / 2`. -/
theorem secB2ABit_size (n q : ℕ) (hn : 1 ≤ n) :
    2 * (secB2ABit n q).size + n + 6 = 7 * (n * n) := by
  rw [secB2ABit_size_eq]
  exact ModQ.two_mul_bitGates n hn

/-- The number of random values is `n * (n - 1)`. -/
theorem secB2ABit_randCount (n q : ℕ) : (secB2ABit n q).randCount = n * (n - 1) := rfl

/-- The number of multiplication gates is `(n ^ 2 + n - 2) / 2`. -/
theorem secB2ABit_mulCount (n q : ℕ) (hn : 1 ≤ n) :
    2 * (secB2ABit n q).countOps (fun op => !op.IsAddAffine) + 2 = n * n + n := by
  obtain ⟨ys, t, et, ht, _⟩ := run_secBit (n := n) (q := q) (fun _ => True)
    (fun _ _ => trivial) fun _ _ => trivial
  have h := congrArg (fun s : ModQ.State q (1 * n + n * (n - 1)) =>
    countOps s.program (fun op => !op.IsAddAffine)) (congrArg Prod.snd et)
  have h' : (secB2ABit n q).countOps (fun op => !op.IsAddAffine) = ModQ.convMuls (n - 1) :=
    h.trans (ht.cost.trans (Nat.zero_add _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h₂ := ModQ.two_mul_convMuls m
  rw [h', Nat.add_sub_cancel, ModQ.succ_sq]
  omega

/-- The cost in the model of the reference: each gate and each random value has the cost one.
For `n ≥ 1`, the cost is `(9 * n ^ 2 - 3 * n - 6) / 2`. The comparison with the numbers of Table 2
of the reference for `k = 1` is an evaluation: see `MaskingTest.Gadgets.ModQ.Circuits`. -/
theorem secB2ABit_ops (n q : ℕ) (hn : 1 ≤ n) :
    2 * ((secB2ABit n q).size + (secB2ABit n q).randCount) + 3 * n + 6 = 9 * (n * n) := by
  have h := secB2ABit_size n q hn
  have h₁ := ModQ.tri_add_tri n
  have h₂ := ModQ.two_mul_tri n
  rw [secB2ABit_randCount]
  omega

end Masking
