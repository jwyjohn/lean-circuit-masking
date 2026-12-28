/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.RandomProbing.Composability
public import Masking.Gadgets.Goubin
public import Masking.Gadgets.HighOrderB2A
public import Masking.Gadgets.Linear
public import Masking.Gadgets.Mult

/-!
# Known gadgets in the random probing model

This file applies the general theory to the gadgets of the library.

## Main statements

The amplification order for the secrets. Each gadget with `n ≥ 1` input shares has the order `n`,
for each word size `k ≥ 1`. The wires that give the secret are the input wires of the shares.
This is not an order for composability: `goubinB2A k` with `k ≥ 2` has the order two for the
secret, but the simulation of one output share with `t = 1` fails without a leaking wire.

* `Masking.goubinB2A_hasAmplificationOrder`, `Masking.goubinA2B_hasAmplificationOrder`,
  `Masking.goubinSNI_hasAmplificationOrder`: the order two for the conversions of Goubin.
* `Masking.bczB2A_hasAmplificationOrder`: the order `n` for the high-order conversion.
* `Masking.refreshMasks_hasAmplificationOrder`, `Masking.fullRefresh_hasAmplificationOrder`,
  `Masking.iswMul_hasAmplificationOrder`, `Masking.domAnd_hasAmplificationOrder`.

Random probing composability:

* `Masking.bczB2A_isRPC`, `Masking.fullRefresh_isRPC`, `Masking.iswMul_isRPC`: the gadgets are
  `(t, p, ε)`-RPC for `2 * t ≤ n - 1` with an explicit `ε`. The theorem for `bczB2A` has the
  additional condition `1 ≤ n`.
* `Masking.goubinB2A_isRPC_one_le`: the conversion of Goubin with two or more bits is
  `(1, p, ε)`-RPC only for `ε ≥ 1`. Thus the composition theorem with `t = 1` gives nothing for it.
-/

@[expose] public section

namespace Masking

open Finset Cslib.Circuits

variable {k : ℕ}

private theorem nontrivial_word (hk : 1 ≤ k) : Nontrivial (BitVec k) := by
  refine ⟨0, 1, fun h => ?_⟩
  have h := congrArg BitVec.toNat h
  have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  simp [Nat.mod_eq_of_lt hp] at h

/-! ### The number of wires -/

/-- Goubin's Boolean to arithmetic conversion has ten wires. -/
theorem goubinB2A_card_wires (k : ℕ) : (goubinB2A k).wires.card = 10 :=
  MaskedCircuit.card_wires _

/-- The strongly non-interfering variant of Goubin's conversion has 13 wires. -/
theorem goubinSNI_card_wires (k : ℕ) : (goubinSNI k).wires.card = 13 :=
  MaskedCircuit.card_wires _

/-- Goubin's arithmetic to Boolean conversion for `k` bits has `5 * k + 8` wires. -/
theorem goubinA2B_card_wires (k : ℕ) (hk : 1 ≤ k) : (goubinA2B k).wires.card = 5 * k + 8 := by
  rw [MaskedCircuit.card_wires, goubinA2B_size k hk]
  change 3 + (5 * k + 5) = _
  omega

/-- The number of wires of the high-order conversion: the shares, the random values, and the
gates. -/
theorem bczB2A_card_wires (n k : ℕ) :
    (bczB2A n k).wires.card = n + bczRand n + (bczGates n + 1) := by
  rw [MaskedCircuit.card_wires, bczB2A_size]
  change 1 * n + bczRand n + (bczGates n + 1) = _
  rw [Nat.one_mul]

/-! ### Amplification orders -/

/-- Goubin's Boolean to arithmetic conversion has the amplification order two. The two input
shares give the secret. -/
theorem goubinB2A_hasAmplificationOrder (hk : 1 ≤ k) :
    HasAmplificationOrder (IsFailureSet ((goubinB2A k).toGadget (wordInterp k))
      (xorEncoding 2 k)) (goubinB2A k).wires 2 := by
  have := nontrivial_word hk
  exact MaskedCircuit.hasAmplificationOrder (MaskedCircuit.complete_build _ _ _ _ _ _)
    (xorEncoding_isSurjective 1 k) (goubinB2A_isProbingSecure k)

/-- Goubin's arithmetic to Boolean conversion has the amplification order two. -/
theorem goubinA2B_hasAmplificationOrder (hk : 1 ≤ k) :
    HasAmplificationOrder (IsFailureSet ((goubinA2B k).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k))) (goubinA2B k).wires 2 := by
  have := nontrivial_word hk
  exact MaskedCircuit.hasAmplificationOrder (MaskedCircuit.complete_build _ _ _ _ _ _)
    (addEncoding_isSurjective 1 (BitVec k)) (goubinA2B_isProbingSecure k)

/-- The strongly non-interfering variant of Goubin's conversion has the amplification order two:
the stronger notion does not give a larger order. -/
theorem goubinSNI_hasAmplificationOrder (hk : 1 ≤ k) :
    HasAmplificationOrder (IsFailureSet ((goubinSNI k).toGadget (wordInterp k))
      (xorEncoding 2 k)) (goubinSNI k).wires 2 := by
  have := nontrivial_word hk
  exact MaskedCircuit.hasAmplificationOrder (MaskedCircuit.complete_build _ _ _ _ _ _)
    (xorEncoding_isSurjective 1 k)
    ((goubinSNI_isSNI k).isProbingSecure (xorEncoding_isPrivate 1 k))

/-- The high-order conversion of Bettale, Coron and Zeitoun with `n + 1` shares has the
amplification order `n + 1`. -/
theorem bczB2A_hasAmplificationOrder (n : ℕ) (hk : 1 ≤ k) :
    HasAmplificationOrder (IsFailureSet ((bczB2A (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k)) (bczB2A (n + 1) k).wires (n + 1) := by
  have := nontrivial_word hk
  exact MaskedCircuit.hasAmplificationOrder (MaskedCircuit.complete_build _ _ _ _ _ _)
    (xorEncoding_isSurjective n k)
    ((bczB2A_isSNI (n + 1) k (by omega)).isProbingSecure (xorEncoding_isPrivate n k))

/-- `RefreshMasks` with `n + 1` shares has the amplification order `n + 1`. -/
theorem refreshMasks_hasAmplificationOrder (n : ℕ) (hk : 1 ≤ k) :
    HasAmplificationOrder (IsFailureSet ((refreshMasks (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k)) (refreshMasks (n + 1) k).wires (n + 1) := by
  have := nontrivial_word hk
  exact MaskedCircuit.hasAmplificationOrder (MaskedCircuit.complete_build _ _ _ _ _ _)
    (xorEncoding_isSurjective n k)
    ((refreshMasks_isNI (n + 1) k n).isProbingSecure (xorEncoding_isPrivate n k))

/-- The full refresh with `n + 1` shares has the amplification order `n + 1`. -/
theorem fullRefresh_hasAmplificationOrder (n : ℕ) (hk : 1 ≤ k) :
    HasAmplificationOrder (IsFailureSet ((fullRefresh (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k)) (fullRefresh (n + 1) k).wires (n + 1) := by
  have := nontrivial_word hk
  exact MaskedCircuit.hasAmplificationOrder (MaskedCircuit.complete_build _ _ _ _ _ _)
    (xorEncoding_isSurjective n k)
    ((fullRefresh_isSNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k))

/-- The ISW multiplication with `n + 1` shares has the amplification order `n + 1`. -/
theorem iswMul_hasAmplificationOrder (n : ℕ) (hk : 1 ≤ k) :
    HasAmplificationOrder (IsFailureSet ((iswMul (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k)) (iswMul (n + 1) k).wires (n + 1) := by
  have := nontrivial_word hk
  exact MaskedCircuit.hasAmplificationOrder (MaskedCircuit.complete_build _ _ _ _ _ _)
    (xorEncoding_isSurjective n k)
    ((iswMul_isSNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k))

/-- The first-order AND gadget with domain-oriented masking has the amplification order two. -/
theorem domAnd_hasAmplificationOrder :
    HasAmplificationOrder (IsFailureSet (domAnd.toGadget boolInterp) (boolEncoding 2))
      domAnd.wires 2 :=
  MaskedCircuit.hasAmplificationOrder (MaskedCircuit.complete_build _ _ _ _ _ _)
    (by unfold Encoding.IsSurjective; decide) domAnd_isProbingSecure

/-! ### Random probing composability -/

section RPC

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : K}

/-- The high-order conversion with `n` shares is `(t, p, ε)`-RPC for `2 * t ≤ n - 1`. The value
`ε` is the probability that more than `t` wires leak. -/
theorem bczB2A_isRPC (n k t : ℕ) (hn : 1 ≤ n) (ht : 2 * t ≤ n - 1)
    (L : Finset (Option (Wire (bczB2A n k).inputCount (bczB2A n k).size))) (h₀ : 0 ≤ p)
    (h₁ : p ≤ 1) :
    IsRPC ((bczB2A n k).toGadget (wordInterp k)) L t p
      (∑ i ∈ Ioc t L.card, (L.card.choose i : K) * p ^ i * (1 - p) ^ (L.card - i)) :=
  (bczB2A_isSNI n k hn).isRPC (by simp only [Fintype.card_fin]; omega) L h₀ h₁

/-- The full refresh with `n` shares is `(t, p, ε)`-RPC for `2 * t ≤ n - 1`. -/
theorem fullRefresh_isRPC (n k t : ℕ) (ht : 2 * t ≤ n - 1)
    (L : Finset (Option (Wire (fullRefresh n k).inputCount (fullRefresh n k).size)))
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    IsRPC ((fullRefresh n k).toGadget (wordInterp k)) L t p
      (∑ i ∈ Ioc t L.card, (L.card.choose i : K) * p ^ i * (1 - p) ^ (L.card - i)) :=
  (fullRefresh_isSNI n k).isRPC (by simp only [Fintype.card_fin]; omega) L h₀ h₁

/-- The ISW multiplication with `n` shares is `(t, p, ε)`-RPC for `2 * t ≤ n - 1`. -/
theorem iswMul_isRPC (n k t : ℕ) (ht : 2 * t ≤ n - 1)
    (L : Finset (Option (Wire (iswMul n k).inputCount (iswMul n k).size)))
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    IsRPC ((iswMul n k).toGadget (wordInterp k)) L t p
      (∑ i ∈ Ioc t L.card, (L.card.choose i : K) * p ^ i * (1 - p) ^ (L.card - i)) :=
  (iswMul_isSNI n k).isRPC (by simp only [Fintype.card_fin]; omega) L h₀ h₁

/-- An example of the composition theorem with a conversion: a full refresh and then the
high-order conversion. The two upper bounds add. -/
theorem bczB2A_comp_fullRefresh_isRandomProbingSecure (n k t : ℕ) (hn : 1 ≤ n)
    (ht : 2 * t ≤ n - 1)
    (L₁ : Finset (Option (Wire (fullRefresh n k).inputCount (fullRefresh n k).size)))
    (L₂ : Finset (Option (Wire (bczB2A n k).inputCount (bczB2A n k).size)))
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    IsRandomProbingSecure (((bczB2A n k).toGadget (wordInterp k)).comp
        ((fullRefresh n k).toGadget (wordInterp k))) (xorEncoding n k) (L₁.disjSum L₂) p
      ((∑ i ∈ Ioc t L₁.card, (L₁.card.choose i : K) * p ^ i * (1 - p) ^ (L₁.card - i)) +
        ∑ i ∈ Ioc t L₂.card, (L₂.card.choose i : K) * p ^ i * (1 - p) ^ (L₂.card - i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ((bczB2A_isRPC (m + 1) k t hn ht L₂ h₀ h₁).comp
    (fullRefresh_isRPC (m + 1) k t ht L₁ h₀ h₁) h₀ h₁).isRandomProbingSecure h₀ h₁
    ((xorEncoding_isPrivate m k).mono (by omega))

/-- For two or more bits, one output share of Goubin's conversion needs the two input shares. The
simulation fails although no wire leaks. -/
theorem goubinB2A_isRPCFailure (hk : 2 ≤ k) :
    IsRPCFailure ((goubinB2A k).toGadget (wordInterp k)) 1 (fun _ => {0}) ∅ := by
  intro S hS hsim
  let G := (goubinB2A k).toGadget (wordInterp k)
  have out (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
      G.wire (G.out 0 0) x γ = (x 0 0 ^^^ x 0 1) - x 0 1 :=
    congrFun (goubinB2A_output k x γ) 0
  have hm : G.out 0 0 ∈ (∅ : Finset _) ∪ G.outWires (outPairs fun _ => {0}) :=
    mem_union_right _ (mem_image.mpr ⟨(0, 0), mem_outPairs.mpr (mem_singleton_self 0), rfl⟩)
  have eq (x x' : Fin 1 → Fin 2 → BitVec k) (hx : AgreeOn S x x') :
      (x' 0 0 ^^^ x' 0 1) - x' 0 1 = (x 0 0 ^^^ x 0 1) - x 0 1 := by
    obtain ⟨e, he⟩ := (hsim x x' hx).exists_equiv
    exact (out x' _).symm.trans ((congrFun (he fun _ => 0) ⟨_, hm⟩).trans (out x _))
  have hp : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have agree (a b a' b' : BitVec k) (h₀ : 0 ∈ S 0 → a = a') (h₁ : 1 ∈ S 0 → b = b') :
      AgreeOn S (fun _ => ![a, b]) (fun _ => ![a', b']) := by
    intro i j hj
    rw [Subsingleton.elim i 0] at hj
    match j with
    | 0 => exact h₀ hj
    | 1 => exact h₁ hj
  by_cases hm₀ : 0 ∈ S 0
  · have hm₁ : 1 ∉ S 0 := fun h => absurd (card_le_one.mp (hS 0) 0 hm₀ 1 h) (by decide)
    have e := eq _ _ (agree 1 0 1 1 (fun _ => rfl) (fun h => absurd h hm₁))
    have e : (0 : BitVec k) - 1 = 1 := by simpa using e
    have e := congrArg (fun z => BitVec.toNat (z + 1)) e
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega),
      Nat.mod_eq_of_lt (show 2 < 2 ^ k by omega)] at e
  · have e := eq _ _ (agree 0 0 1 0 (fun h => absurd h hm₀) (fun _ => rfl))
    have e := congrArg BitVec.toNat (show (1 : BitVec k) = 0 by simpa using e)
    simp [Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega)] at e

omit [IsStrictOrderedRing K] in
/-- For two or more bits, Goubin's conversion is `(1, p, ε)`-RPC only for `ε ≥ 1`, for each set
of leaking wires and for each leakage probability. The threshold is `t = 1`. The theorem says
nothing about `t = 0`. -/
theorem goubinB2A_isRPC_one_le (hk : 2 ≤ k) {ε : K}
    {L : Finset (Option (Wire (goubinB2A k).inputCount (goubinB2A k).size))}
    (h : IsRPC ((goubinB2A k).toGadget (wordInterp k)) L 1 p ε) : 1 ≤ ε :=
  h.one_le_of_failure (by simp) (goubinB2A_isRPCFailure hk)

end RPC

end Masking
