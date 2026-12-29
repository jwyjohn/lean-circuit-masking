/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Counting

/-!
# Necessary conditions on the tape of a Boolean to arithmetic conversion

Correctness only constrains secrets below the modulus. The outputs may
be arbitrary words. A single output probe suffices for the counting
arguments, which sum the natural values in the residue ring.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ PINIConv

variable {n k q t : ℕ} {R W : Type*}

/-- Arithmetic correctness on Boolean sharings of canonical secrets.
This condition allows any word representative in each output position. -/
def CorrectB2AQ (q : ℕ) (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) : Prop :=
  ∀ (x : Fin 1 → Words n k) (ρ : R), (xorSum (x 0)).toNat < q →
    ∑ j, ((G.output x ρ 0 j).toNat : ZMod q) = ((xorSum (x 0)).toNat : ZMod q)

variable [Fintype R]

private theorem sum_of_probe {A : Type*} [Fintype A] {f g : A → BitVec k}
    (h : SameDist f g) (q : ℕ) :
    ∑ r, ((f r).toNat : ZMod q) = ∑ r, ((g r).toNat : ZMod q) := by
  obtain ⟨e, he⟩ := h.exists_equiv
  exact Fintype.sum_equiv e _ _ fun r => by rw [he]

private def twoInputs (n : ℕ) (a b : BitVec k) : Fin 1 → Words (n + 2) k :=
  fun _ => Fin.cons a (Fin.cons b (fun _ => 0))

private theorem twoInputs_val (n : ℕ) (a b : BitVec k) :
    xorSum (twoInputs n a b 0) = a ^^^ b := by
  simp [twoInputs, xorSum, List.ofFn_succ, List.ofFn_const]
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using ih

section NI

variable {G : Gadget (Fin 1) (Fin 1) (n + 2) (n + 2) (BitVec k) R W}

private def moment (q : ℕ) (G : Gadget (Fin 1) (Fin 1) (n + 2) (n + 2) (BitVec k) R W)
    (j : Fin (n + 2)) (a b : BitVec k) : ZMod q :=
  ∑ ρ, ((G.output (twoInputs n a b) ρ 0 j).toNat : ZMod q)

private theorem rectangle (h : IsNI G 1) (q : ℕ) (j : Fin (n + 2)) :
    moment q G j 0 0 + moment q G j 1 1 = moment q G j 0 1 + moment q G j 1 0 := by
  obtain ⟨S, hs, sim⟩ := h {G.out 0 j} (by simp)
  have same (a b c d : BitVec k) (h₀ : 0 ∈ S 0 → a = c) (h₁ : 1 ∈ S 0 → b = d) :
      moment q G j a b = moment q G j c d := by
    apply sum_of_probe
    apply (sim.comp (fun o => o ⟨G.out 0 j, by simp⟩))
    intro i l hl
    rw [Subsingleton.elim i 0] at hl
    revert hl
    refine Fin.cases h₀ (fun l' => ?_) l
    exact Fin.cases h₁ (fun _ _ => rfl) l'
  have le : (S 0).card ≤ 1 := by simpa using hs 0
  by_cases h₀ : 0 ∈ S 0
  · have h₁ : 1 ∉ S 0 := fun e => zero_ne_one (Finset.card_le_one.mp le _ h₀ _ e)
    rw [same 0 0 0 1 (fun _ => rfl) (by simp [h₁]), same 1 1 1 0 (fun _ => rfl) (by simp [h₁])]
  rw [same 0 0 1 0 (by simp [h₀]) (fun _ => rfl), same 1 1 0 1 (by simp [h₀]) (fun _ => rfl),
    add_comm]

/-- At order one, NI forces the modulus to divide twice the number of tapes.
Only the four choices of two low bits and zero remaining shares enter the proof. -/
theorem dvd_twice_card_of_isNI_b2aQ (hq : 1 < q) (hk : 1 ≤ k)
    (hc : CorrectB2AQ q G) (h : IsNI G t) (ht : 1 ≤ t) :
    q ∣ 2 * Fintype.card R := by
  have sum (a b : BitVec k) (m : ℕ) (e : (a ^^^ b).toNat = m) (hm : m < q) :
      ∑ j, moment q G j a b = Fintype.card R • (m : ZMod q) := by
    have v := (congrArg BitVec.toNat (twoInputs_val n a b)).trans e
    unfold moment
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun ρ _ =>
      hc (twoInputs n a b) ρ (v.trans_lt hm)), v, Finset.sum_const, Finset.card_univ]
  have one : (1 : BitVec k).toNat = 1 := by
    simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : k ≠ 0))]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => rectangle (h.mono ht) q j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum 0 0 0 (by simp) (by omega), sum 1 1 0 (by simp) (by omega),
    sum 0 1 1 (by simpa using one) hq, sum 1 0 1 (by simpa using one) hq] at e
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [two_mul, nsmul_eq_mul] using e.symm

/-- Single-probe NI on a word circuit forces a power of two modulus. -/
theorem dvd_word_of_isNI_b2aQ (hq : 1 < q) (hk : q ≤ 2 ^ k)
    (c : Rec.Circuit (n + 2) k) (hc : CorrectB2AQ q (c.toGadget (wordInterp k)))
    (h : IsNI (c.toGadget (wordInterp k)) t) (ht : 1 ≤ t) : q ∣ 2 ^ k := by
  have pos : 1 ≤ k := by
    by_contra! he
    rw [show k = 0 by omega, pow_zero] at hk
    omega
  have hd := dvd_twice_card_of_isNI_b2aQ hq pos hc h ht
  rw [tape_card, ← pow_succ'] at hd
  exact dvd_word_of_dvd_pow hk hd

end NI

/-- With uniform Boolean input sharings even a single probing observation
forces divisibility by the modulus after counting the input randomness. -/
theorem dvd_of_probing_b2aQ {G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec k) R W}
    (hq : 1 < q) (hk : 1 ≤ k) (hc : CorrectB2AQ q G)
    (h : IsProbingSecure G (xorEncoding (n + 1) k) t) (ht : 1 ≤ t) :
    q ∣ 2 ^ (k * n) * Fintype.card R := by
  let A := (Fin 1 → Words n k) × R
  let e (s : BitVec k) : A ≃ (Fin 1 → (xorEncoding (n + 1) k).Sharing s) × R :=
    (Equiv.piCongrRight fun _ => (xorSharingEquiv n k s).symm).prodCongr (Equiv.refl R)
  let input (s : BitVec k) (a : A) (i : Fin 1) := ((e s a).1 i).val
  let out (s : BitVec k) (a : A) (j : Fin (n + 1)) :=
    G.output (input s a) (e s a).2 0 j
  have eq (j : Fin (n + 1)) : SameDist (fun a => out 0 a j) (fun a => out 1 a j) := by
    have hh := (h {G.out 0 j} (by simpa using ht) (fun _ => 0) (fun _ => 1)).comp
      (fun o => o ⟨G.out 0 j, by simp⟩)
    intro v
    specialize hh v
    rw [← count_comp_equiv (e 0), ← count_comp_equiv (e 1),
      ← Fintype.card_congr (e 0), ← Fintype.card_congr (e 1)] at hh
    exact hh
  have total (s : BitVec k) (hs : s.toNat < q) :
      ∑ j, ∑ a : A, ((out s a j).toNat : ZMod q) = Fintype.card A • (s.toNat : ZMod q) := by
    have each (a : A) : ∑ j, ((out s a j).toNat : ZMod q) = (s.toNat : ZMod q) := by
      have val : xorSum (input s a 0) = s := ((e s a).1 0).property
      exact (hc _ _ (by rw [val]; exact hs)).trans (by rw [val])
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun a _ => each a), Finset.sum_const,
      Finset.card_univ]
  have one : (1 : BitVec k).toNat = 1 := by
    simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : k ≠ 0))]
  have z := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => sum_of_probe (eq j) q)
  rw [total 0 (by simp; omega), total 1 (by rwa [one]), one] at z
  have card : Fintype.card A = 2 ^ (k * n) * Fintype.card R := by
    unfold A
    rw [Fintype.card_prod, Fintype.card_fun, tape_card, Fintype.card_fin, pow_one]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [card, nsmul_eq_mul] using z.symm

/-- A single probe already rules out any non-power-of-two modulus on uniform word tapes. -/
theorem dvd_word_of_probing_b2aQ (hq : 1 < q) (hk : q ≤ 2 ^ k)
    (c : Rec.Circuit (n + 1) k) (hc : CorrectB2AQ q (c.toGadget (wordInterp k)))
    (h : IsProbingSecure (c.toGadget (wordInterp k)) (xorEncoding (n + 1) k) t)
    (ht : 1 ≤ t) : q ∣ 2 ^ k := by
  have pos : 1 ≤ k := by
    by_contra! he
    rw [show k = 0 by omega, pow_zero] at hk
    omega
  have hd := dvd_of_probing_b2aQ hq pos hc h ht
  rw [tape_card, ← pow_add] at hd
  exact dvd_word_of_dvd_pow hk hd

end Masking.PINIModQ
