/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Folklore.Order
public import Mathlib.Data.Finset.Option
public import Mathlib.Algebra.Group.End

/-!
# Two separations between the security notions

* Non-interference does not give probe-isolating non-interference. The witness is the gadget that
  permutes the shares.
* Probing security does not give non-interference. The witness is a gadget with a wire
  `a 0 ⊕ b 0 ⊕ b 1`.

## Main definitions

* `Masking.permGadget ι e V`: the gadget that applies the permutation `e` to the shares of each
  input. It has no gates.
* `Masking.crossXor n k`: a gadget with two input sharings `a` and `b` with `n + 2` shares, a wire
  for each input share, and the wire `a 0 ⊕ b 0 ⊕ b 1`.

## Main statements

* `Masking.permGadget_isNI`: the permutation gadget is NI for each order.
* `Masking.permGadget_isPINI_iff`: it is `t`-PINI only for `t = 0` or for the identity. The number
  of inputs is finite and not zero, and the value type has two different values.
* `Masking.isProbingSecure_of_shift`: a sufficient condition for probing security with Boolean
  masking.
* `Masking.crossXor_isProbingSecure`: the gadget `crossXor n k` is probing secure for the order
  `n + 1`, for each word size `k`.
* `Masking.crossXor_isProbingSecure_iff`: for `k ≥ 1`, this is the largest order. The input shares
  of `crossXor n k` are wires. Thus no order from `n + 2` on is possible with `n + 2` shares.
* `Masking.crossXor_not_isNI`: for `k ≥ 1`, it is not NI for any order that is at least one.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {n nI nO k : ℕ} {V R W : Type*}

/-! ### The gadget that permutes the shares -/

/-- The gadget that applies the permutation `e` to the shares of each input: output share `j` is
input share `e j`. The gadget has only its input wires. -/
def permGadget (ι : Type*) (e : Equiv.Perm (Fin n)) (V : Type*) :
    Gadget ι ι n n V Unit (ι × Fin n) where
  wire w x _ := x w.1 w.2
  out i j := (i, e j)

@[simp]
theorem output_permGadget (e : Equiv.Perm (Fin n)) (x : ι → Fin n → V) (r : Unit) (i : ι) :
    (permGadget ι e V).output x r i = x i ∘ e := rfl

/-- The permutation gadget keeps the secret of a Boolean sharing. -/
theorem permGadget_implements (e : Equiv.Perm (Fin n)) (k : ℕ) :
    Implements (permGadget ι e (BitVec k)) (xorEncoding n k) (xorEncoding n k) (fun s => s) :=
  fun x _ i => xorSum_comp_equiv (x i) e

/-- The permutation gadget keeps the secret of an arithmetic sharing. -/
theorem permGadget_implements_add [AddCommMonoid V] (e : Equiv.Perm (Fin n)) :
    Implements (permGadget ι e V) (addEncoding n V) (addEncoding n V) (fun s => s) :=
  fun x _ i => Equiv.sum_comp e (x i)

section

variable [DecidableEq V]

/-- The permutation gadget is non-interfering for each order. -/
theorem permGadget_isNI [DecidableEq ι] (e : Equiv.Perm (Fin n)) (t : ℕ) :
    IsNI (permGadget ι e V) t :=
  fun P hP => isNI_wiring (ι := ι) (n := n) (V := V) t P hP

/-- Each gadget is probe-isolating non-interfering for the order zero. -/
theorem isPINI_zero [Fintype R] [DecidableEq W] [Fintype κ] (G : Gadget ι κ n n V R W) :
    IsPINI G 0 := by
  intro P A h
  have hA : A.card = 0 := by omega
  have hu : (P ∪ G.outWiresAt A).card ≤ 0 := by
    refine (Finset.card_union_le _ _).trans ?_
    have := G.card_outWiresAt_le A
    rw [hA] at this
    omega
  obtain ⟨S, hS, hs⟩ := isNI_zero G _ hu
  refine ⟨∅, Nat.zero_le _, hs.mono fun i => ?_⟩
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp ((hS i).trans hu))]
  exact Finset.empty_subset _

/-- The permutation gadget is `t`-PINI only when `t = 0` or when the permutation is the identity.
The number of inputs is finite and not zero, and the value type has two different values.
The reason: the output share `j` is the input share `e j`, and the simulator has only the input
shares with the index `j`. -/
theorem permGadget_isPINI_iff [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nontrivial V]
    (e : Equiv.Perm (Fin n)) (t : ℕ) : IsPINI (permGadget ι e V) t ↔ t = 0 ∨ e = 1 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ : ∃ j, e j ≠ j := by
      by_contra hall
      push Not at hall
      exact hne.2 (Equiv.ext hall)
    obtain ⟨B, hB, hs⟩ := h ∅ {j} (by simp; omega)
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hB)] at hs
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    let i := Classical.arbitrary ι
    let x' : ι → Fin n → V := fun _ l => if l = j then a else b
    have hx : AgreeOn (fun _ => {j} ∪ ∅) (fun _ _ => a) x' := by
      intro _ l hl
      have hl : l = j := by simpa using hl
      exact (ite_eq_left hl).symm
    obtain ⟨σ, hσ⟩ := (hs _ _ hx).exists_equiv
    have hw : (i, e j) ∈ ∅ ∪ (permGadget ι e V).outWiresAt {j} :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩)
    have hv : (if e j = j then a else b) = a := congrFun (hσ ()) ⟨(i, e j), hw⟩
    rw [ite_eq_right hj] at hv
    exact hab hv.symm
  · rintro (rfl | rfl)
    · exact isPINI_zero _
    · exact fun P A hP => isPINI_wiring (ι := ι) (n := n) (V := V) t P A hP

/-- **NI does not give PINI.** The gadget with `n + 2` shares that exchanges the shares `0` and `1`
is NI for each order, and it is not 1-PINI. The number of inputs is finite and not zero, and the
value type has two different values. -/
theorem swapShares_isNI_not_isPINI [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nontrivial V]
    (n : ℕ) : (∀ t, IsNI (permGadget ι (Equiv.swap (0 : Fin (n + 2)) 1) V) t) ∧
      ¬ IsPINI (permGadget ι (Equiv.swap (0 : Fin (n + 2)) 1) V) 1 := by
  refine ⟨permGadget_isNI _, fun h => ?_⟩
  rcases (permGadget_isPINI_iff _ _).mp h with h | h
  · exact absurd h (by decide)
  · have h := congrArg (fun e : Equiv.Perm (Fin (n + 2)) => e 0) h
    simp at h

/-- The permutation gadget is not `t`-SNI for `t ≥ 1`: an output share is an input share. The gadget
has at least one input and at least one share, and the value type has two different values. -/
theorem permGadget_not_isSNI [DecidableEq ι] [Nonempty ι] [Nontrivial V]
    (e : Equiv.Perm (Fin (n + 1))) {t : ℕ} (ht : 1 ≤ t) : ¬ IsSNI (permGadget ι e V) t := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let i := Classical.arbitrary ι
  have hs := h.simulatable_outputs {(i, 0)} (by simpa using ht)
  obtain ⟨σ, hσ⟩ := (hs (fun _ _ => a) (fun _ _ => b) fun _ _ hj => by simp at hj).exists_equiv
  have hw : (i, e 0) ∈ (permGadget ι e V).outWires {(i, 0)} :=
    Finset.mem_image.mpr ⟨(i, 0), by simp, rfl⟩
  exact hab (congrFun (hσ ()) ⟨(i, e 0), hw⟩).symm

end

/-! ### Probing security from a shift of the shares -/

/-- A sufficient condition for probing security with Boolean masking. For each probe set `P` and
for each change `d` of the secrets, a shift `δ` of the shares exists that changes the secrets by
`d` and that does not change the wires in `P`. -/
theorem isProbingSecure_of_shift [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq W]
    {G : Gadget ι κ nI nO (BitVec k) R W} {t : ℕ}
    (h : ∀ P : Finset W, P.card ≤ t → ∀ d : ι → BitVec k, ∃ δ : ι → Fin nI → BitVec k,
      (∀ i, xorSum (δ i) = d i) ∧
        ∀ w ∈ P, ∀ x r, G.wire w (fun i j => x i j ^^^ δ i j) r = G.wire w x r) :
    IsProbingSecure G (xorEncoding nI k) t := by
  intro P hP s s'
  obtain ⟨δ, hδ, hw⟩ := h P hP fun i => s i ^^^ s' i
  let enc := xorEncoding nI k
  have cancel (a b : BitVec k) : a ^^^ b ^^^ b = a := by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hto (x : ∀ i, enc.Sharing (s i)) (i : ι) :
      enc.decode (fun j => (x i).1 j ^^^ δ i j) = s' i := by
    change xorSum _ = _
    rw [xorSum_xor, hδ, show xorSum (x i).1 = s i from (x i).2, ← BitVec.xor_assoc,
      BitVec.xor_self, BitVec.zero_xor]
  have hinv (x : ∀ i, enc.Sharing (s' i)) (i : ι) :
      enc.decode (fun j => (x i).1 j ^^^ δ i j) = s i := by
    change xorSum _ = _
    rw [xorSum_xor, hδ, show xorSum (x i).1 = s' i from (x i).2, BitVec.xor_comm (s i),
      ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  let e : (∀ i, enc.Sharing (s i)) ≃ ∀ i, enc.Sharing (s' i) :=
    { toFun := fun x i => ⟨_, hto x i⟩
      invFun := fun x i => ⟨_, hinv x i⟩
      left_inv := fun x => funext fun i => Subtype.ext (funext fun j => cancel _ _)
      right_inv := fun x => funext fun i => Subtype.ext (funext fun j => cancel _ _) }
  refine sameDist_of_equiv (e.prodCongr (Equiv.refl R)) fun r => funext fun w => ?_
  exact hw w.1 w.2 (fun i => (r.1 i).1) r.2

/-! ### Probing security does not give non-interference -/

/-- A gadget with two input sharings `a` and `b` with `n + 2` shares. Each input share is a wire.
One more wire has the value `a 0 ⊕ b 0 ⊕ b 1`. The output sharing is the sharing `a`. -/
def crossXor (n k : ℕ) :
    Gadget (Fin 2) Unit (n + 2) (n + 2) (BitVec k) Unit (Option (Fin 2 × Fin (n + 2))) where
  wire
    | none, x, _ => x 0 0 ^^^ (x 1 0 ^^^ x 1 1)
    | some p, x, _ => x p.1 p.2
  out _ j := some (0, j)

theorem crossXor_implements (n k : ℕ) :
    Implements (crossXor n k) (xorEncoding (n + 2) k) (xorEncoding (n + 2) k) (fun s _ => s 0) :=
  fun _ _ _ => rfl

theorem crossXor_inputsProbeable (n k : ℕ) : (crossXor n k).InputsProbeable :=
  fun i j => ⟨some (i, j), fun _ _ => rfl⟩

/-- A shift of one share does not change the other shares. -/
private theorem update_zero_of_notMem {A : Finset (Fin n)} {i j : Fin n} (hi : i ∉ A) (hj : j ∈ A)
    (v : BitVec k) : Function.update (fun _ => (0 : BitVec k)) i v j = 0 :=
  Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _

/-- The gadget `crossXor n k` with `n + 2` shares is `(n + 1)`-probing secure, for each word size
`k`. The adversary can also probe the input shares. For `k ≥ 1`, the order `n + 1` is the largest
order (`crossXor_isProbingSecure_iff`). For `k = 0`, all values are equal, and each order is
possible. -/
theorem crossXor_isProbingSecure (n k : ℕ) :
    IsProbingSecure (crossXor n k) (xorEncoding (n + 2) k) (n + 1) := by
  apply isProbingSecure_of_shift
  intro P hP d
  -- `A` and `B` are the indices of the probed shares of `a` and of `b`.
  let P' := Finset.eraseNone P
  let A := (P'.filter fun p => p.1 = 0).image Prod.snd
  let B := (P'.filter fun p => ¬ p.1 = 0).image Prod.snd
  have hAB : A.card + B.card ≤ P'.card :=
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq
      (Finset.card_filter_add_card_filter_not _)
  have hA (j) (hj : some ((0 : Fin 2), j) ∈ P) : j ∈ A :=
    Finset.mem_image.mpr ⟨(0, j), by simp [P', hj], rfl⟩
  have hB (j) (hj : some ((1 : Fin 2), j) ∈ P) : j ∈ B :=
    Finset.mem_image.mpr ⟨(1, j), by simp [P', hj], rfl⟩
  have free (F : Finset (Fin (n + 2))) (hF : F.card < n + 2) : ∃ j, j ∉ F := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show F.card < (Finset.univ : Finset (Fin (n + 2))).card by simpa using hF)
    exact ⟨j, hj⟩
  -- It is sufficient to find two shifts that do not change the probed wires.
  suffices ∃ α β : Fin (n + 2) → BitVec k, xorSum α = d 0 ∧ xorSum β = d 1 ∧
      (∀ j ∈ A, α j = 0) ∧ (∀ j ∈ B, β j = 0) ∧ (none ∈ P → α 0 = β 0 ^^^ β 1) by
    obtain ⟨α, β, hα, hβ, hαA, hβB, hw⟩ := this
    refine ⟨![α, β], fun i => ?_, ?_⟩
    · fin_cases i
      · exact hα
      · exact hβ
    · rintro (_ | ⟨i, j⟩) hp x r
      · change (x 0 0 ^^^ α 0) ^^^ ((x 1 0 ^^^ β 0) ^^^ (x 1 1 ^^^ β 1)) =
          x 0 0 ^^^ (x 1 0 ^^^ x 1 1)
        rw [hw hp]
        apply BitVec.eq_of_getLsbD_eq
        intro l _
        simp only [BitVec.getLsbD_xor]
        cases (x 0 0).getLsbD l <;> cases (x 1 0).getLsbD l <;> cases (x 1 1).getLsbD l <;>
          cases (β 0).getLsbD l <;> cases (β 1).getLsbD l <;> rfl
      · fin_cases i
        · change x 0 j ^^^ α j = x 0 j
          rw [hαA j (hA j hp), xor_zero_word]
        · change x 1 j ^^^ β j = x 1 j
          rw [hβB j (hB j hp), xor_zero_word]
  by_cases hnone : none ∈ P
  · have hP' : P'.card + 1 ≤ n + 1 := by
      have := Finset.card_eraseNone_of_mem hnone
      have := Finset.card_pos.mpr ⟨_, hnone⟩
      change (Finset.eraseNone P).card + 1 ≤ n + 1
      omega
    by_cases h₀ : (0 : Fin (n + 2)) ∈ A
    · -- Share 0 of `a` has a probe. Shift `b` at an index that is not 0 and not 1.
      have : 0 < A.card := Finset.card_pos.mpr ⟨_, h₀⟩
      obtain ⟨i, hi⟩ := free A (by omega)
      obtain ⟨j, hj⟩ := free (B ∪ {0, 1}) (by
        refine (Finset.card_union_le _ _).trans_lt ?_
        have : ({0, 1} : Finset (Fin (n + 2))).card ≤ 2 := Finset.card_le_two
        omega)
      have hjB : j ∉ B := fun h => hj (Finset.mem_union_left _ h)
      refine ⟨Function.update (fun _ => 0) i (d 0), Function.update (fun _ => 0) j (d 1),
        xorSum_update_zero _ _, xorSum_update_zero _ _,
        fun l hl => update_zero_of_notMem hi hl _, fun l hl => update_zero_of_notMem hjB hl _,
        fun _ => ?_⟩
      rw [update_zero_of_notMem hi h₀, update_zero_of_notMem hj (by simp),
        update_zero_of_notMem hj (by simp), xor_zero_word]
    · -- Share 0 of `a` has no probe. It corrects the value of the special wire.
      obtain ⟨j, hj⟩ := free B (by omega)
      obtain ⟨i, hi⟩ := free (A ∪ {0}) (by
        refine (Finset.card_union_le _ _).trans_lt ?_
        rw [Finset.card_singleton]
        omega)
      have hiA : i ∉ A := fun h => hi (Finset.mem_union_left _ h)
      let β := Function.update (fun _ => (0 : BitVec k)) j (d 1)
      let c := β 0 ^^^ β 1
      refine ⟨Function.update (Function.update (fun _ => 0) i (d 0 ^^^ c)) 0 c, β,
        ?_, xorSum_update_zero _ _, fun l hl => ?_, fun l hl => update_zero_of_notMem hj hl _,
        fun _ => Function.update_self _ _ _⟩
      · rw [xorSum_update, xorSum_update_zero, update_zero_of_notMem hi (by simp),
          zero_xor_word, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      · have hl₀ : l ≠ 0 := fun e => h₀ (e ▸ hl)
        rw [Function.update_of_ne hl₀, update_zero_of_notMem hiA hl]
  · -- The special wire has no probe. Shift one free share of each input.
    have hP' : P'.card ≤ n + 1 := by
      have := Finset.card_eraseNone_le (s := P)
      exact this.trans hP
    obtain ⟨i, hi⟩ := free A (by omega)
    obtain ⟨j, hj⟩ := free B (by omega)
    exact ⟨Function.update (fun _ => 0) i (d 0), Function.update (fun _ => 0) j (d 1),
      xorSum_update_zero _ _, xorSum_update_zero _ _,
      fun l hl => update_zero_of_notMem hi hl _, fun l hl => update_zero_of_notMem hj hl _,
      fun h => absurd h hnone⟩

/-- For words of at least one bit, the gadget `crossXor n k` is `t`-probing secure exactly for
`t ≤ n + 1`. -/
theorem crossXor_isProbingSecure_iff (n k : ℕ) (hk : 1 ≤ k) {t : ℕ} :
    IsProbingSecure (crossXor n k) (xorEncoding (n + 2) k) t ↔ t ≤ n + 1 := by
  refine ⟨fun h => ?_, fun h => (crossXor_isProbingSecure n k).mono h⟩
  have : Nontrivial (BitVec k) := ⟨1, 0, one_ne_zero_bitVec hk⟩
  exact Nat.le_of_lt_succ (h.lt_of_inputsProbeable (crossXor_inputsProbeable n k)
    (xorEncoding_isSurjective (n + 1) k))

/-- For words of at least one bit and for `t ≥ 1`, the gadget `crossXor n k` is not
`t`-non-interfering: the wire `a 0 ⊕ b 0 ⊕ b 1` needs two shares of `b`. -/
theorem crossXor_not_isNI (n k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht : 1 ≤ t) :
    ¬ IsNI (crossXor n k) t := by
  intro h
  obtain ⟨S, hS, hs⟩ := h {none} (by simpa using ht)
  -- The share `m` of `b` is one of the shares 0 and 1. The simulator does not have it.
  have key (m : Fin (n + 2)) (hm : m ∉ S 1)
      (hv : Function.update (fun _ => (0 : BitVec k)) m 1 0 ^^^
        Function.update (fun _ => (0 : BitVec k)) m 1 1 = 1) : False := by
    let y : Fin 2 → Fin (n + 2) → BitVec k := ![fun _ => 0, Function.update (fun _ => 0) m 1]
    have hy : AgreeOn S (fun _ _ => 0) y := by
      intro i l hl
      fin_cases i
      · rfl
      · have hne : l ≠ m := fun e => hm (e ▸ hl)
        simp [y, hne]
    obtain ⟨σ, hσ⟩ := (hs _ _ hy).exists_equiv
    have e : (0 : BitVec k) ^^^ (Function.update (fun _ => (0 : BitVec k)) m 1 0 ^^^
        Function.update (fun _ => (0 : BitVec k)) m 1 1) = 0 ^^^ (0 ^^^ 0) :=
      congrFun (hσ ()) ⟨none, by simp⟩
    rw [hv] at e
    exact one_ne_zero_bitVec hk (by simpa using e)
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  by_cases h₀ : (0 : Fin (n + 2)) ∈ S 1
  · refine key 1 (fun h₁ => h01 ?_) ?_
    · exact Finset.card_le_one.mp (by simpa using hS 1) 0 h₀ 1 h₁
    · rw [Function.update_of_ne h01, Function.update_self, zero_xor_word]
  · refine key 0 h₀ ?_
    rw [Function.update_of_ne h01.symm, Function.update_self, xor_zero_word]

/-- For words of at least one bit, the gadget `crossXor n k` is also not non-interfering in the
loose form, for each order from one to `n + 1`. From the order `n + 2` on, `isLooseNI_of_le`
applies. -/
theorem crossXor_not_isLooseNI (n k : ℕ) (hk : 1 ≤ k) {t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n + 1) :
    ¬ IsLooseNI (crossXor n k) t := fun h =>
  crossXor_not_isNI n k hk ht (h.isNI (by omega) (crossXor_inputsProbeable n k))

end Masking
