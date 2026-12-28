/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.MultRandomness.Linear
public import Masking.LowerBounds.MultRandomness.SecondOrder
public import Masking.Complexity.LowerBound
public import Masking.Gadgets.Mult

/-!
# The randomness bound for the multiplication gadgets of the library

This file applies the lower bound `d ≤ m` to circuits and compares it with the known gadgets.

## Main statements

* `Masking.MultRandomness.le_niComplexity_mul`: the bound for circuits over a nontrivial finite
  commutative ring, for each gate basis.
* `Masking.MultRandomness.le_niComplexity_word`: the bound for the bitwise AND on `k`-bit words with
  Boolean masking, for `k > 0` and for each gate basis.
* `Masking.MultRandomness.le_niComplexity_bool`: the bound for the AND on bits, for each gate basis.
* `Masking.MultRandomness.le_sniComplexity_mul`: the bound for the smallest number of random elements
  of an SNI circuit, over a nontrivial finite commutative ring.
* `Masking.MultRandomness.le_randomness_of_isPINI`: the bound for one PINI gadget, over a nontrivial
  finite commutative ring. This is not a statement about a minimum.
* `Masking.MultRandomness.niComplexity_word_le`: the upper bound `(d + 1) d / 2` of the ISW
  multiplication, for each `k`.
* The case `d = 1`. The bound is 1, and the gadgets `Masking.domAnd` and `Masking.iswMul` with two
  shares use one random value. Thus the smallest number of random values is exactly 1: for bits
  (`Masking.MultRandomness.niComplexity_bool_one`) and for `k`-bit words with `k > 0`
  (`Masking.MultRandomness.niComplexity_word_one`).
* The case `d = 2` on bits. The bound is 2, and the gadget `Masking.MultRandomness.and32` uses two
  random bits. Thus the smallest number of random bits is exactly 2
  (`Masking.MultRandomness.niComplexity_bool_two`).

The file `Masking.LowerBounds.MultRandomness.FirstOrder` has the result for `d = 1` modulo `q` for
`q > 1`.

## Implementation notes

The type `BitVec 0` has one element. A gadget for this type needs no randomness. Thus the lower bound
for words has the hypothesis `k > 0`.

The value of `Masking.niComplexity` and of `Masking.sniComplexity` is `⊤` if no circuit on the gate
basis has the property (`Masking.minCost_eq_top_iff`). A lower bound for an arbitrary gate basis does
not say that such a circuit exists.

## References

* Y. Ishai, A. Sahai, D. Wagner, *Private Circuits: Securing Hardware against Probing Attacks*,
  CRYPTO 2003. The multiplication `Masking.iswMul`.
* G. Barthe et al., *Strong Non-Interference and Type-Directed Higher-Order Masking*, CCS 2016.
  The notion SNI and the result that the ISW multiplication is SNI.
* H. Groß, S. Mangard, T. Korak, *Domain-Oriented Masking*, TIS 2016. The gadget `Masking.domAnd`.
* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets With Probe
  Isolating Non-Interference*, IEEE TIFS 2020. The notion PINI.
-/

@[expose] public section

namespace Masking

namespace MultRandomness

open Cslib.Circuits

/-! ### Boolean masking as additive masking -/

/-- The group of the `k`-bit words with XOR. This is not an instance, because `BitVec k` has the
addition modulo `2 ^ k`. -/
@[reducible]
def xorGroup (k : ℕ) : AddCommGroup (BitVec k) where
  add := (· ^^^ ·)
  zero := 0#k
  neg := id
  sub := (· ^^^ ·)
  sub_eq_add_neg _ _ := rfl
  add_assoc := BitVec.xor_assoc
  add_comm := BitVec.xor_comm
  zero_add _ := BitVec.zero_xor
  add_zero _ := BitVec.xor_zero
  neg_add_cancel _ := BitVec.xor_self
  nsmul := @nsmulRec _ ⟨0#k⟩ ⟨(· ^^^ ·)⟩
  zsmul := @zsmulRec _ ⟨0#k⟩ ⟨(· ^^^ ·)⟩ ⟨id⟩ (@nsmulRec _ ⟨0#k⟩ ⟨(· ^^^ ·)⟩)

/-- The group of the bits with XOR. -/
@[reducible]
def boolXorGroup : AddCommGroup Bool where
  add := xor
  zero := false
  neg := id
  sub := xor
  sub_eq_add_neg _ _ := rfl
  add_assoc := Bool.xor_assoc
  add_comm := Bool.xor_comm
  zero_add := Bool.false_xor
  add_zero := Bool.xor_false
  neg_add_cancel := Bool.xor_self
  nsmul := @nsmulRec _ ⟨false⟩ ⟨xor⟩
  zsmul := @zsmulRec _ ⟨false⟩ ⟨xor⟩ ⟨id⟩ (@nsmulRec _ ⟨false⟩ ⟨xor⟩)

/-- The sum of the shares in the group with XOR is the secret of a Boolean sharing on words. -/
theorem sum_eq_xorSum {n k : ℕ} (x : Fin n → BitVec k) :
    @Finset.sum (Fin n) (BitVec k) (xorGroup k).toAddCommMonoid Finset.univ x = xorSum x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorSum_succ, ← ih fun j => x j.succ]
    exact @Fin.sum_univ_succ (BitVec k) (xorGroup k).toAddCommMonoid n x

/-- The sum of the shares in the group with XOR is the secret of a Boolean sharing on bits. -/
theorem sum_eq_boolEncoding_decode {n : ℕ} (x : Fin n → Bool) :
    @Finset.sum (Fin n) Bool boolXorGroup.toAddCommMonoid Finset.univ x =
      (boolEncoding n).decode x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (boolEncoding (n + 1)).decode x =
        (x 0 ^^ (boolEncoding n).decode fun j => x j.succ) := by
      simp [boolEncoding, List.ofFn_succ]
    rw [h, ← ih fun j => x j.succ]
    exact @Fin.sum_univ_succ Bool boolXorGroup.toAddCommMonoid n x

/-! ### The bound for gadgets with Boolean masking -/

section Gadgets

variable {W : Type*} {d m : ℕ}

/-- Let `k > 0`. A `d`-non-interfering gadget for the bitwise AND on `k`-bit words with `d + 1`
Boolean shares uses at least `d` random words. -/
theorem le_randomness_of_isNI_word {k : ℕ} (hk : 0 < k)
    {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) (BitVec k) (Fin m → BitVec k) W}
    (hand : Implements G (xorEncoding (d + 1) k) (xorEncoding (d + 1) k) (fun s _ => s 0 &&& s 1))
    (hni : IsNI G d) : d ≤ m := by
  have : Nontrivial (BitVec k) := ⟨0, BitVec.allOnes k, fun h => by
    have h := congrArg BitVec.toNat h
    have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    simp at h
    omega⟩
  refine @le_randomness_of_isLooseNI (BitVec k) W (xorGroup k) _ _ (Fin 1) d (d + 1)
    (· &&& ·) _ m G 0 (Nat.lt_succ_self d) (fun _ => BitVec.zero_and) (fun _ => BitVec.and_zero)
    (fun γ => ⟨γ, BitVec.allOnes k, BitVec.and_allOnes⟩) (fun x r => ?_) (isLooseNI_of_isNI hni)
  rw [sum_eq_xorSum, sum_eq_xorSum, sum_eq_xorSum]
  exact hand x r 0

/-- A `d`-non-interfering AND gadget on bits with `d + 1` Boolean shares uses at least `d` random
bits. -/
theorem le_randomness_of_isNI_bool
    {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) Bool (Fin m → Bool) W}
    (hand : Implements G (boolEncoding (d + 1)) (boolEncoding (d + 1)) (fun s _ => s 0 && s 1))
    (hni : IsNI G d) : d ≤ m := by
  refine @le_randomness_of_isLooseNI Bool W boolXorGroup _ _ (Fin 1) d (d + 1)
    and _ m G 0 (Nat.lt_succ_self d) Bool.false_and Bool.and_false
    (fun γ => ⟨γ, true, Bool.and_true γ⟩) (fun x r => ?_) (isLooseNI_of_isNI hni)
  rw [sum_eq_boolEncoding_decode, sum_eq_boolEncoding_decode, sum_eq_boolEncoding_decode]
  exact hand x r 0

end Gadgets

/-! ### The bound for circuits -/

section Circuits

variable {σ : Signature.{0}} {d : ℕ}

/-- A `t`-NI circuit gives an upper bound for the NI complexity. -/
theorem niComplexity_le {ι κ V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Inhabited V] {nI nO t : ℕ} {I : Interpretation σ V} {encIn : Encoding nI V}
    {encOut : Encoding nO V} {f : (ι → V) → κ → V} {cost : MaskedCircuit σ ι κ nI nO → ℕ}
    (c : MaskedCircuit σ ι κ nI nO) (h : IsNIImpl I encIn encOut f t c) :
    niComplexity I encIn encOut f t cost ≤ cost c :=
  minCost_le h

/-- Each `d`-non-interfering multiplication circuit over a nontrivial finite commutative ring with
`d + 1` shares uses at least `d` random elements. The gate basis `σ` is arbitrary. The value is `⊤`
if no such circuit exists on the basis. -/
theorem le_niComplexity_mul {F : Type*} [CommRing F] [Nontrivial F] [Fintype F] [DecidableEq F]
    [Inhabited F] (I : Interpretation σ F) :
    (d : ℕ∞) ≤ niComplexity (ι := Fin 2) (κ := Fin 1) I (addEncoding (d + 1) F) (addEncoding (d + 1) F)
      (fun s _ => s 0 * s 1) d MaskedCircuit.randCount :=
  le_minCost_iff.mpr fun c h =>
    Nat.cast_le.mpr (le_randomness_of_isNI (G := c.toGadget I) h.2.1 h.2.2)

/-- Let `k > 0`. Each `d`-non-interfering circuit for the bitwise AND on `k`-bit words with `d + 1`
Boolean shares uses at least `d` random words. The gate basis `σ` is arbitrary. The value is `⊤` if
no such circuit exists on the basis. -/
theorem le_niComplexity_word {k : ℕ} (hk : 0 < k) (I : Interpretation σ (BitVec k)) :
    (d : ℕ∞) ≤ niComplexity (ι := Fin 2) (κ := Fin 1) I (xorEncoding (d + 1) k) (xorEncoding (d + 1) k)
      (fun s _ => s 0 &&& s 1) d MaskedCircuit.randCount :=
  le_minCost_iff.mpr fun c h =>
    Nat.cast_le.mpr (le_randomness_of_isNI_word hk (G := c.toGadget I) h.2.1 h.2.2)

/-- Each `d`-non-interfering AND circuit on bits with `d + 1` Boolean shares uses at least `d`
random bits. The gate basis `σ` is arbitrary. The value is `⊤` if no such circuit exists on the
basis. -/
theorem le_niComplexity_bool (I : Interpretation σ Bool) :
    (d : ℕ∞) ≤ niComplexity (ι := Fin 2) (κ := Fin 1) I (boolEncoding (d + 1)) (boolEncoding (d + 1))
      (fun s _ => s 0 && s 1) d MaskedCircuit.randCount :=
  le_minCost_iff.mpr fun c h =>
    Nat.cast_le.mpr (le_randomness_of_isNI_bool (G := c.toGadget I) h.2.1 h.2.2)

/-- The lower bound for strong non-interference: the smallest number of random elements of a `d`-SNI
multiplication circuit over a nontrivial finite commutative ring is at least `d`. The notion SNI
gives the notion NI. -/
theorem le_sniComplexity_mul {F : Type*} [CommRing F] [Nontrivial F] [Fintype F] [DecidableEq F]
    [Inhabited F] (I : Interpretation σ F) :
    (d : ℕ∞) ≤ sniComplexity (ι := Fin 2) (κ := Fin 1) I (addEncoding (d + 1) F)
      (addEncoding (d + 1) F) (fun s _ => s 0 * s 1) d MaskedCircuit.randCount :=
  (le_niComplexity_mul I).trans (niComplexity_le_sniComplexity I _ _ _ _ d)

/-- The lower bound for one `d`-PINI multiplication gadget over a nontrivial finite commutative ring.
The notion PINI gives the notion NI. -/
theorem le_randomness_of_isPINI {F W : Type*} [CommRing F] [Nontrivial F] [Fintype F]
    [DecidableEq F] [DecidableEq W] {m : ℕ}
    {G : Gadget (Fin 2) (Fin 1) (d + 1) (d + 1) F (Fin m → F) W}
    (hmul : Implements G (addEncoding (d + 1) F) (addEncoding (d + 1) F) (fun s _ => s 0 * s 1))
    (h : IsPINI G d) : d ≤ m :=
  le_randomness_of_isNI hmul h.isNI

/-- The ISW multiplication gives an upper bound. Thus the hypotheses of the lower bound hold for a
concrete circuit for each order `d`. -/
theorem niComplexity_word_le (d k : ℕ) :
    niComplexity (ι := Fin 2) (κ := Fin 1) (wordInterp k) (xorEncoding (d + 1) k) (xorEncoding (d + 1) k)
      (fun s _ => s 0 &&& s 1) d MaskedCircuit.randCount ≤ ((d + 1) * d / 2 : ℕ) :=
  niComplexity_le (iswMul (d + 1) k)
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (iswMul_buildOk (d + 1) k),
      iswMul_implements (d + 1) k, (iswMul_isSNI (d + 1) k).isNI⟩

/-! ### The case `d = 1` -/

/-- Let `k > 0`. A first-order non-interfering AND circuit on `k`-bit words with two Boolean shares
needs one random word, and one random word is sufficient (`Masking.iswMul` with two shares). -/
theorem niComplexity_word_one {k : ℕ} (hk : 0 < k) :
    niComplexity (ι := Fin 2) (κ := Fin 1) (wordInterp k) (xorEncoding 2 k) (xorEncoding 2 k)
      (fun s _ => s 0 &&& s 1) 1 MaskedCircuit.randCount = 1 :=
  le_antisymm (niComplexity_word_le 1 k) (le_niComplexity_word (d := 1) hk (wordInterp k))

/-- A first-order non-interfering AND circuit on bits with two Boolean shares needs one random bit,
and one random bit is sufficient (`Masking.domAnd`). -/
theorem niComplexity_bool_one :
    niComplexity (ι := Fin 2) (κ := Fin 1) boolInterp (boolEncoding 2) (boolEncoding 2)
      (fun s _ => s 0 && s 1) 1 MaskedCircuit.randCount = 1 :=
  le_antisymm
    (niComplexity_le domAnd ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ domAnd_buildOk,
      domAnd_implements, domAnd_isSNI.isNI⟩)
    (le_niComplexity_bool (d := 1) boolInterp)

/-! ### The case `d = 2` on bits -/

/-- A second-order non-interfering AND circuit on bits with three Boolean shares needs two random
bits, and two random bits are sufficient (`Masking.MultRandomness.and32`). -/
theorem niComplexity_bool_two :
    niComplexity (ι := Fin 2) (κ := Fin 1) boolInterp (boolEncoding 3) (boolEncoding 3)
      (fun s _ => s 0 && s 1) 2 MaskedCircuit.randCount = 2 :=
  le_antisymm
    (niComplexity_le and32 ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ and32_buildOk,
      and32_implements, and32_isNI⟩)
    (le_niComplexity_bool (d := 2) boolInterp)

end Circuits

end MultRandomness

end Masking
