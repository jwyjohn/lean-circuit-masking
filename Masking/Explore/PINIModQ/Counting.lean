/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Privacy
public import Masking.Explore.PINILimits.Parity
public import Masking.LowerBounds.Refresh.Uniformity
public import Masking.Explore.PINIConv.RecProgram

/-!
# Uniform sampling from a finite tape of words

The counting criterion applies to every function of the tape at a fixed
input. Its converse gives a finite sampler without a gate count.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ PINIConv

variable {n k w q : ℕ}

/-- A tape has one outcome for each assignment of its bits. -/
theorem tape_card (k w : ℕ) : Fintype.card (Words w k) = 2 ^ (k * w) := by
  rw [Fintype.card_fun, PINILimits.card_word, Fintype.card_fin, pow_mul]

/-- A finite sampler for a whole block of independent residues exists exactly under divisibility. -/
theorem residue_sampler_iff (k w q m : ℕ) [NeZero q] :
    (∃ f : Words w k → Fin m → ZMod q, IsUniform f) ↔ q ^ m ∣ 2 ^ (k * w) := by
  have eq : Fintype.card (Fin m → ZMod q) = q ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  constructor
  · rintro ⟨_, hf⟩
    rw [← eq, ← tape_card]
    exact hf.card_dvd
  rintro ⟨d, hd⟩
  let e : Words w k ≃ (Fin m → ZMod q) × Fin d :=
    Fintype.equivOfCardEq (by rw [tape_card, Fintype.card_prod, eq, Fintype.card_fin, hd])
  exact ⟨_, (isUniform_of_bijective e.bijective).comp_isUniform
    (isUniform_of_bijective (R := Fin m → ZMod q) Function.bijective_id).fst⟩

/-- Uniformity of any one residue read from a circuit output forces divisibility. -/
theorem dvd_of_uniform_readout {ι κ : Type} {a : ℕ} [NeZero q]
    (c : MaskedCircuit (wordSignature k) ι κ a n) (x : ι → Words a k)
    (read : (κ → Words n k) → ZMod q)
    (h : IsUniform fun ρ => read ((c.toGadget (wordInterp k)).output x ρ)) :
    q ∣ 2 ^ (k * c.randCount) := by
  have hd := h.card_dvd
  rw [ZMod.card, tape_card] at hd
  exact hd

/-- The output law on canonical word tuples at a fixed input. -/
def CanonicalOutput {R W : Type*} [Fintype R] [NeZero q]
    (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) (x : Fin 1 → Words n k) (s : ZMod q) :
    Prop :=
  SameDist (fun ρ => G.output x ρ 0) (fun y : CanonicalSharing n k s => y.val)

/-- A sampler with the uniform law of a nonempty subtype has a multiple of its size. -/
theorem card_dvd_of_subtype {A R : Type*} [Fintype R] [DecidableEq A]
    {p : A → Prop} [Fintype (Subtype p)] [Nonempty (Subtype p)] {f : R → A}
    (h : SameDist f (fun y : Subtype p => y.val)) :
    Fintype.card (Subtype p) ∣ Fintype.card R := by
  obtain ⟨x⟩ := ‹Nonempty (Subtype p)›
  have hc : count (fun y : Subtype p => y.val) x.val = 1 := by
    unfold count
    rw [Finset.card_eq_one]
    exact ⟨x, by ext y; simp [Subtype.ext_iff]⟩
  exact ⟨count f x.val, by rw [Nat.mul_comm, h, hc, Nat.one_mul]⟩

/-- A library uniform output law on any nonempty decoder fibre imposes its cardinality. -/
theorem dvd_of_hasUniformOutput (c : Rec.Circuit n k) (x : Fin 1 → Words n k)
    (E : Encoding n (BitVec k)) (s : BitVec k) [Nonempty (E.Sharing s)]
    (h : HasUniformOutput (c.toGadget (wordInterp k)) x 0 E s) :
    Fintype.card (E.Sharing s) ∣ 2 ^ (k * c.randCount) := by
  rw [← tape_card]
  exact card_dvd_of_subtype h

/-- There are exactly `q ^ n` canonical sharings with `n + 1` words. -/
theorem canonical_card [NeZero q] (hk : q ≤ 2 ^ k) (n : ℕ) (s : ZMod q) :
    Fintype.card (CanonicalSharing (n + 1) k s) = q ^ n := by
  rw [← Fintype.card_congr (canonicalEquiv _ hk s),
    (addEncoding_isShareBijective _ _).card_sharing (by omega), ZMod.card, Nat.add_sub_cancel]

/-- Uniform canonical output forces the full sharing count to divide the tape size. -/
theorem dvd_of_canonicalOutput [NeZero q] (hk : q ≤ 2 ^ k) (c : Rec.Circuit (n + 1) k)
    (x : Fin 1 → Words (n + 1) k) (s : ZMod q)
    (h : CanonicalOutput (c.toGadget (wordInterp k)) x s) :
    q ^ n ∣ 2 ^ (k * c.randCount) := by
  have := canonical_nonempty n hk s
  rw [← canonical_card hk n s, ← tape_card]
  exact card_dvd_of_subtype h

/-- A modulus that fits one word and divides any power of two divides the number
`2^k` of possible word values. -/
theorem dvd_word_of_dvd_pow {b : ℕ} (hk : q ≤ 2 ^ k) (h : q ∣ 2 ^ b) : q ∣ 2 ^ k := by
  obtain ⟨m, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hk)

end Masking.PINIModQ
