/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Condition

/-!
# Four outputs at order two

At the zero input every individual output count satisfies a divisibility
condition. Each pair of indices and its complement can be observed at order
two. A rectangle of input changes therefore preserves the distribution of
the sum of the pair up to translation by the decoder difference.
-/

@[expose] public section

namespace Masking.PINILimits.PairLaw

open Condition

variable {R W : Type*} [Fintype R] [DecidableEq W]

section Group

variable {V : Type*} [AddCommGroup V] [DecidableEq V]
  {G : Gadget (Fin 1) (Fin 1) 4 4 V R W} {D : Encoding 4 V}

private def atTwo (i l : Fin 4) (a b : V) : Fin 4 → V :=
  Function.update (Function.update (fun _ => 0) i a) l b

private theorem fibre_law (hc : Implements G D (addEncoding 4 V) fun s => s) (h : IsPINI G 2)
    (j : Fin 4) (v u : V) :
    ∃ i l, i ≠ l ∧
      let N := count (fun r => G.output (fun _ _ => 0) r 0 j) v
      N • (D.decode (atTwo i l 0 0) + D.decode (atTwo i l u u)) =
      N • (D.decode (atTwo i l u 0) + D.decode (atTwo i l 0 u)) := by
  obtain ⟨i,l,hil,hi,hl⟩ : ∃ i l : Fin 4, i ≠ l ∧ i ≠ j ∧ l ≠ j := by
    revert j
    decide
  obtain ⟨K,hK,hp⟩ := restrict hc h j v
  have e := card_nsmul_second_difference hK hp le_rfl hil (fun _ => 0) 0 u 0 u
  have clear (a b : V) : Function.update (atTwo i l a b) j 0 = atTwo i l a b := by
    have ez : atTwo i l a b j = 0 := by simp [atTwo, Ne.symm hi, Ne.symm hl]
    exact ez ▸ Function.update_eq_self j (atTwo i l a b)
  refine ⟨i,l,hil,?_⟩
  unfold atTwo at clear ⊢
  rw [Fintype.card_coe] at e
  simp only [fixInput, clear] at e
  exact e

private theorem pair_law (hc : Implements G D (addEncoding 4 V) fun s => s) (h : IsPINI G 2)
    {i j : Fin 4} (hij : i ≠ j) (v u : V) :
    ∃ l, i ≠ l ∧
      let f := fun r => G.output (fun _ _ => 0) r 0 i + G.output (fun _ _ => 0) r 0 j
      count f v = count f (v + (D.decode (atTwo i l u 0) - D.decode (atTwo i l 0 0)) +
        (D.decode (atTwo i l 0 u) - D.decode (atTwo i l u u))) := by
  let S : Finset (Fin 4) := {i,j}
  have hs : S.card = 2 := by simp [S, hij]
  have ht : Sᶜ.card = 2 := by rw [Finset.card_compl, hs, Fintype.card_fin]
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by omega)
  have hi : i ∈ S := by simp [S]
  have hn : l ∉ S := Finset.mem_compl.mp hl
  let X := atTwo (V := V) i l
  let Y (a b : V) (r : R) := G.output (fun _ => X a b) r 0
  let F (a b : V) (r : R) := ∑ p ∈ S, Y a b r p
  have sum (a b : V) (r : R) : F a b r + ∑ p ∈ Sᶜ, Y a b r p = D.decode (X a b) :=
    (Finset.sum_add_sum_compl S _).trans (hc (fun _ => X a b) r 0)
  have left (a a' b : V) : ∃ e : R ≃ R, ∀ r, F a' b (e r) =
      F a b r + (D.decode (X a' b) - D.decode (X a b)) := by
    obtain ⟨e,he⟩ := (simulatable_outputs_of_isPINI h Sᶜ ht.le (fun _ => X a b)
      (fun _ => X a' b) (by
        intro _ p hp
        have ne : p ≠ i := fun hh => Finset.mem_compl.mp hp (hh ▸ hi)
        by_cases he : p = l <;> simp [X, atTwo, he, ne])).exists_equiv
    refine ⟨e, fun r => ?_⟩
    have hh : ∑ p ∈ Sᶜ, Y a' b (e r) p = ∑ p ∈ Sᶜ, Y a b r p :=
      Finset.sum_congr rfl fun p hp => congrFun (he r) (0,⟨p,hp⟩)
    rw [← sum a' b (e r), ← sum a b r, hh]
    abel
  have right (a b b' : V) : ∃ e : R ≃ R, ∀ r, F a b' (e r) = F a b r := by
    obtain ⟨e,he⟩ := (simulatable_outputs_of_isPINI h S hs.le (fun _ => X a b)
      (fun _ => X a b') (by
        intro _ p hp
        have ne : p ≠ l := fun hh => hn (hh ▸ hp)
        simp [X, atTwo, ne])).exists_equiv
    exact ⟨e, fun r => Finset.sum_congr rfl fun p hp => congrFun (he r) (0,⟨p,hp⟩)⟩
  obtain ⟨a,ha⟩ := left 0 u 0
  obtain ⟨b,hb⟩ := right u 0 u
  obtain ⟨c,hc'⟩ := left u 0 u
  obtain ⟨d,hd⟩ := right 0 u 0
  have hz : F 0 0 = fun r => G.output (fun _ _ => 0) r 0 i + G.output (fun _ _ => 0) r 0 j := by
    have hx : X 0 0 = fun _ => 0 := by
      funext p
      simp [X, atTwo, Function.update_apply]
    funext r
    simp [F, S, Y, hx, hij]
  refine ⟨l, fun e => hn (e ▸ hi), ?_⟩
  dsimp only
  rw [← hz]
  apply Finset.card_equiv (((a.trans b).trans c).trans d)
  intro r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, hd, hc', hb, ha]
  simp [X]

end Group

/-- Each count is constant on words with the same lowest bit. -/
def UniformParity {k : ℕ} (f : R → BitVec k) : Prop :=
  ∀ v w, par v = par w → count f v = count f w

variable {k : ℕ}

private theorem values (i l : Fin 4) (h : i ≠ l) (a b : BitVec k) :
    (xorEncoding 4 k).decode (atTwo i l a b) = a ^^^ b ∧
    (addEncoding 4 (BitVec k)).decode (atTwo i l a b) = a + b := by
  constructor
  · change xorSum (atTwo i l a b) = _
    rw [atTwo, xorSum_update, xorSum_update_zero, Function.update_of_ne h.symm, zero_xor_word]
  · simp [atTwo, addEncoding, sum_update_eq, Function.update_of_ne h.symm]

/-- For B2A the even-word count divides every marginal count, and every pair sum
is uniform within each parity class. -/
theorem b2a_width {G : Gadget (Fin 1) (Fin 1) 4 4 (BitVec k) R W}
    (hc : Implements G (xorEncoding 4 k) (addEncoding 4 (BitVec k)) fun s => s)
    (h : IsPINI G 2) :
    let Y := fun i r => G.output (fun _ _ => 0) r 0 i
    (∀ i v, 2 ^ (k-1) ∣ count (Y i) v) ∧
      ∀ i j, i ≠ j → UniformParity (fun r => Y i r + Y j r) := by
  constructor
  · intro j v
    obtain ⟨i,l,hil,eq⟩ := fibre_law hc h j v 1
    simp only [(values i l hil _ _).1] at eq
    apply two_pow_pred_dvd_of_nsmul (k := k)
    simpa using eq.symm
  · intro i j hij v w hv
    obtain ⟨u,hu⟩ := exists_add_double_of_par_eq hv
    obtain ⟨l,hil,eq⟩ := pair_law hc h hij v u
    simp only [(values i l hil _ _).1] at eq
    simpa [hu, add_assoc] using eq

variable {G : Gadget (Fin 1) (Fin 1) 4 4 (BitVec 3) R W}

/-- At three bits every marginal B2A count is divisible by four. -/
theorem b2a (hc : Implements G (xorEncoding 4 3) (addEncoding 4 (BitVec 3)) fun s => s)
    (h : IsPINI G 2) :
    let Y := fun i r => G.output (fun _ _ => 0) r 0 i
    (∀ i v, 4 ∣ count (Y i) v) ∧
      ∀ i j, i ≠ j → UniformParity (fun r => Y i r + Y j r) :=
  b2a_width hc h

/-- For A2B every marginal count is even, and every pair XOR
is uniform within each parity class. -/
theorem a2b (hc : Implements G (addEncoding 4 (BitVec 3)) (xorEncoding 4 3) fun s => s)
    (h : IsPINI G 2) :
    let Y := fun i r => G.output (fun _ _ => 0) r 0 i
    (∀ i v, 2 ∣ count (Y i) v) ∧
      ∀ i j, i ≠ j → UniformParity (fun r => Y i r ^^^ Y j r) := by
  rw [xorEncoding_eq_addEncoding] at hc
  let _ : DecidableEq (XorWord 3) := inferInstanceAs (DecidableEq (BitVec 3))
  constructor
  · intro j v
    obtain ⟨i,l,hil,eq⟩ := fibre_law (V := XorWord 3) (G := G) hc h j v (1 : BitVec 3)
    by_contra hn
    change ¬ 2 ∣ count (fun r => G.output (fun _ _ => 0) r 0 j) v at hn
    have ho : count (fun r => G.output (fun _ _ => 0) r 0 j) v % 2 = 1 := by omega
    dsimp only at eq
    rw [xorWord_nsmul, xorWord_nsmul] at eq
    split at eq
    case isFalse he => exact he ho
    rw [xorWord_add, xorWord_add] at eq
    have hu : ((0 : BitVec 3) + 0) ^^^ (1+1) = (1+0) ^^^ (0+1) := by
      rw [← (values (k := 3) i l hil 0 0).2, ← (values (k := 3) i l hil 1 1).2,
        ← (values (k := 3) i l hil 1 0).2, ← (values (k := 3) i l hil 0 1).2]
      exact eq
    exact absurd hu (by decide)
  · intro i j hij v w hv
    obtain ⟨u,hu⟩ := exists_xor_double_of_par_eq hv
    obtain ⟨l,hil,eq⟩ := pair_law (V := XorWord 3) (G := G) hc h hij v u
    let f (r : R) := G.output (fun _ _ => 0) r 0 i ^^^ G.output (fun _ _ => 0) r 0 j
    have he : count f v = count f (v ^^^ ((u+0) ^^^ (0+0)) ^^^ ((0+u) ^^^ (u+u))) := by
      rw [← (values i l hil u 0).2, ← (values (k := 3) i l hil 0 0).2,
        ← (values i l hil 0 u).2, ← (values i l hil u u).2]
      exact eq
    have cancel : ∀ a b : BitVec 3, a ^^^ (a ^^^ b) = b := by decide
    simpa [hu, BitVec.xor_assoc, cancel, f] using he

end Masking.PINILimits.PairLaw
