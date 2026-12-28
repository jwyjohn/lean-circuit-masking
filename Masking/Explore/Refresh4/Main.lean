/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.LowerBound
public import Masking.Explore.Refresh4.Affine
public import Masking.Explore.Refresh4.Impossible
public import Masking.Explore.Refresh4.MulX
public import Masking.Explore.Refresh4.Ring
public import Masking.Explore.Refresh4.Four
public import Masking.Explore.Refresh4.Wide

/-!
# How many random elements does a 3-SNI refresh of four shares need?

This file collects the answer for circuits over `wordSignature k` and for Boolean masking. Let `k ≥ 1`.
A correct 3-SNI refresh of 4 shares with 3 random words exists if and only if `k ≥ 2`
(`exists_refresh_four_three_random_iff`).

| Word size | Permitted gates of `wordSignature k` | Smallest number of random words | Statement |
| --- | --- | --- | --- |
| `k = 1` | all | 4 | `isLeast_randCount_four_one` |
| `k ≥ 1` | all but `.shr s` with `s > 0` | 4 | `isLeast_randCount_four` |
| `k ≥ 2` | all | at most 3 | `exists_refresh_four_three_random` |

For 5 shares, `k ≥ 1`, and circuits without a gate `.shr s` with `s > 0`, the smallest number is 5
(`isLeast_randCount_five`).

The condition `k ≥ 1` is necessary. For `k = 0` there is only one word, and each circuit of the
correct type satisfies the predicate `IsStrongRefresh` (`isStrongRefresh_zero`).

## Masks that the circuit computes before it reads the shares

Let the circuit compute the four masks before it reads the shares (`Masking.PrecomputesMasks`). Then
the condition on the word size is different: for `k ≥ 1`, such a refresh with 3 random words exists if
and only if `k ≥ 3` (`exists_precomputed_refresh_iff`). For `k = 2`, a refresh with 3 random words
exists, but at least one of its masks is not on a wire that is independent of the input shares by the
connections of the gates.

## The number of inputs of a gate

The result for bits holds for each signature in which every operation has at most `n - 2` inputs
(`Masking.not_isSNI_of_arity_le`). This condition is sharp for `n = 4`: with one XOR gate that has
three inputs, 3 random bits are sufficient (`Masking.xorThreeRefresh_isSNI`). This example uses the
signature `Masking.xorSignature`, not `wordSignature k`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- The circuit `c` is a correct `(n - 1)`-SNI refresh of `n` Boolean shares of `k`-bit words. The
predicate does not contain `MaskedCircuit.WellFormed`. See `isSNIImpl_iff` for the relation to the
predicate `IsSNIImpl` of the library. -/
def IsStrongRefresh {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) : Prop :=
  Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0) ∧
    IsSNI (c.toGadget (wordInterp k)) (n - 1)

/-- For words of zero bits the predicate has no content: each circuit satisfies it. Thus the statements
of this file have the condition `k ≥ 1`. -/
theorem isStrongRefresh_zero {n : ℕ} (c : MaskedCircuit (wordSignature 0) (Fin 1) (Fin 1) n n) :
    IsStrongRefresh c := by
  refine ⟨fun x r l => Subsingleton.elim _ _, fun P O _ => ⟨fun _ => ∅, fun _ => ?_, ?_⟩⟩
  · simp
  · intro x x' _
    obtain rfl := Subsingleton.elim x x'
    exact SameDist.refl _

/-- The predicate `IsSNIImpl` of the library, for the identity function, Boolean masking, and the order
`n - 1`, is the predicate `IsStrongRefresh` for well-formed circuits. -/
theorem isSNIImpl_iff {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) :
    IsSNIImpl (wordInterp k) (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0) (n - 1) c ↔
      c.WellFormed ∧ IsStrongRefresh c :=
  Iff.rfl

/-- The refresh gadget with 18 gates satisfies the predicate `IsSNIImpl` of the library for each word
size `k ≥ 2`. -/
theorem fourRefresh_isSNIImpl (k : ℕ) (hk : 2 ≤ k) :
    IsSNIImpl (wordInterp k) (xorEncoding 4 k) (xorEncoding 4 k) (fun s _ => s 0) 3
      (fourRefresh k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fourRefresh_buildOk k),
    fourRefresh_implements k, fourRefresh_isSNI k hk⟩

/-- The refresh gadget with 43 gates satisfies the predicate `IsSNIImpl` of the library for each word
size `k ≥ 3`. -/
theorem wideRefresh_isSNIImpl (k : ℕ) (hk : 3 ≤ k) :
    IsSNIImpl (wordInterp k) (xorEncoding 4 k) (xorEncoding 4 k) (fun s _ => s 0) 3
      (wideRefresh k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (wideRefresh_buildOk k),
    wideRefresh_implements k, wideRefresh_isSNI k hk⟩

/-- The ring gadget with 4 shares and 4 random words satisfies the predicate `IsSNIImpl` of the
library for each word size. -/
theorem ringRefresh_four_isSNIImpl (k : ℕ) :
    IsSNIImpl (wordInterp k) (xorEncoding 4 k) (xorEncoding 4 k) (fun s _ => s 0) 3
      (ringRefresh 4 k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (ringRefresh_four_buildOk k),
    ringRefresh_four_implements k, ringRefresh_four_isSNI k⟩

/-- The ring gadget with 5 shares and 5 random words satisfies the predicate `IsSNIImpl` of the
library for each word size. -/
theorem ringRefresh_five_isSNIImpl (k : ℕ) :
    IsSNIImpl (wordInterp k) (xorEncoding 5 k) (xorEncoding 5 k) (fun s _ => s 0) 4
      (ringRefresh 5 k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (ringRefresh_five_buildOk k),
    ringRefresh_five_implements k, ringRefresh_five_isSNI k⟩

/-- **Four shares, three random words.** For each word size `k ≥ 2`, a 3-SNI refresh of 4 shares
with 3 random words and 18 gates exists. -/
theorem exists_refresh_four_three_random (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = 3 ∧ c.size = 18 ∧ IsStrongRefresh c :=
  ⟨fourRefresh k, rfl, fourRefresh_size k, fourRefresh_implements k, fourRefresh_isSNI k hk⟩

/-- **The exact condition on the word size.** Let `k ≥ 1`. A correct 3-SNI refresh of 4 shares with 3
random words exists if and only if `k ≥ 2`. The circuit can use each gate of `wordSignature k`. -/
theorem exists_refresh_four_three_random_iff (k : ℕ) (hk : 0 < k) :
    (∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = 3 ∧ IsStrongRefresh c) ↔ 2 ≤ k := by
  constructor
  · rintro ⟨c, hr, hI, hS⟩
    by_contra h
    obtain rfl : k = 1 := by omega
    exact word_one_refresh_not_isSNI (by decide) c (by omega) hI hS
  · intro h
    obtain ⟨c, hr, -, hc⟩ := exists_refresh_four_three_random k h
    exact ⟨c, hr, hc⟩

/-- **The exact condition on the word size for masks that are computed before the shares.** Let
`k ≥ 1`. A correct 3-SNI refresh of 4 shares with 3 random words that computes its masks before it
reads the shares exists if and only if `k ≥ 3`. The circuit can use each gate of `wordSignature k`. -/
theorem exists_precomputed_refresh_iff (k : ℕ) (hk : 0 < k) :
    (∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = 3 ∧ PrecomputesMasks c (wordInterp k) ∧ IsStrongRefresh c) ↔ 3 ≤ k := by
  constructor
  · rintro ⟨c, hr, hP, hI, hS⟩
    by_contra h
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exact word_one_refresh_not_isSNI (by decide) c (by omega) hI hS
    · exact not_isSNI_of_precomputesMasks (wordInterp 2) (fun op => by cases op <;> simp) c
        (by omega) hP hI hS
  · intro h
    exact ⟨wideRefresh k, rfl, wideRefresh_precomputesMasks k, wideRefresh_implements k,
      wideRefresh_isSNI k h⟩

private theorem countOps_ring (n k : ℕ) : (ringRefresh n k).countOps WordOp.isShr = 0 := by
  refine Netlist.countOps_eq_zero _ fun g hg => ?_
  simp only [ringRefreshGates, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- **Four shares on bits.** The smallest number of random bits of a 3-SNI refresh of 4 shares is
4. The circuit can use each gate of `wordSignature 1`. -/
theorem isLeast_randCount_four_one :
    IsLeast {r | ∃ c : MaskedCircuit (wordSignature 1) (Fin 1) (Fin 1) 4 4,
      c.randCount = r ∧ IsStrongRefresh c} 4 := by
  refine ⟨⟨ringRefresh 4 1, rfl, ringRefresh_four_implements 1, ringRefresh_four_isSNI 1⟩, ?_⟩
  rintro r ⟨c, rfl, hI, hS⟩
  by_contra h
  exact word_one_refresh_not_isSNI (by decide) c (by omega) hI hS

/-- **Four shares without a right shift.** For each word size `k ≥ 1`, the smallest number of random
words of a 3-SNI refresh of 4 shares is 4 if the circuit has no right shift. -/
theorem isLeast_randCount_four (k : ℕ) (hk : 0 < k) :
    IsLeast {r | ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4,
      c.randCount = r ∧ c.countOps WordOp.isShr = 0 ∧ IsStrongRefresh c} 4 := by
  refine ⟨⟨ringRefresh 4 k, rfl, countOps_ring 4 k, ringRefresh_four_implements k,
    ringRefresh_four_isSNI k⟩, ?_⟩
  rintro r ⟨c, rfl, hs, hI, hS⟩
  by_contra h
  exact word_refresh_not_isSNI (by decide) hk c (by omega) hs hI hS

/-- **Five shares without a right shift.** For each word size `k ≥ 1`, the smallest number of random
words of a 4-SNI refresh of 5 shares is 5 if the circuit has no right shift. -/
theorem isLeast_randCount_five (k : ℕ) (hk : 0 < k) :
    IsLeast {r | ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 5 5,
      c.randCount = r ∧ c.countOps WordOp.isShr = 0 ∧ IsStrongRefresh c} 5 := by
  refine ⟨⟨ringRefresh 5 k, rfl, countOps_ring 5 k, ringRefresh_five_implements k,
    ringRefresh_five_isSNI k⟩, ?_⟩
  rintro r ⟨c, rfl, hs, hI, hS⟩
  by_contra h
  exact word_refresh_not_isSNI (by decide) hk c (by omega) hs hI hS

/-! ### A gate with three inputs -/

/-- XOR gates with two inputs and with three inputs. -/
inductive XorOp where
  /-- The XOR of two values. -/
  | two
  /-- The XOR of three values. -/
  | three

/-- The signature of the XOR gates with two inputs and with three inputs. -/
abbrev xorSignature : Signature where
  Op := XorOp
  Arity
    | .two => 2
    | .three => 3

/-- The XOR gates on words. -/
def xorWordInterp (k : ℕ) : Interpretation xorSignature (BitVec k)
  | .two, x => x 0 ^^^ x 1
  | .three, x => x 0 ^^^ x 1 ^^^ x 2

/-- The XOR gates on bits. -/
def xorBoolInterp : Interpretation xorSignature Bool
  | .two, x => x 0 ^^ x 1
  | .three, x => x 0 ^^ x 1 ^^ x 2

/-- The program of the refresh with one XOR gate that has three inputs:
`y i = x i ⊕ r i` for `i < 3`, `t = r 0 ⊕ r 1 ⊕ r 2`, and `y 3 = x 3 ⊕ t`. The program has four gates
with two inputs and one gate with three inputs. -/
def xorThreeRefreshBody : BuildM xorSignature (1 * 4 + 3) (List (List WireId)) := do
  let _ ← freshRands (randId 1 4 0) 3
  let y0 ← emitL .two [0, 4]
  let y1 ← emitL .two [1, 5]
  let y2 ← emitL .two [2, 6]
  let t ← emitL .three [4, 5, 6]
  let y3 ← emitL .two [3, t]
  pure [[y0, y1, y2, y3]]

/-- The refresh with one XOR gate that has three inputs. -/
def xorThreeRefresh : MaskedCircuit xorSignature (Fin 1) (Fin 1) 4 4 :=
  MaskedCircuit.build 1 4 4 1 3 xorThreeRefreshBody

/-- The program passes the check of the library: the gates are well-formed, and the program allocates
exactly three random values. -/
theorem xorThreeRefresh_buildOk :
    MaskedCircuit.buildOk 1 4 4 1 3 xorThreeRefreshBody = true := rfl

section XorThree

variable {k : ℕ}

-- The masks are the masks of `fourRefresh`: `r 0`, `r 1`, `r 2`, and `r 0 ⊕ r 1 ⊕ r 2`.
private theorem xorThree_form : IsMaskRefresh (n := 4) (m := 3)
    (xorThreeRefresh.toGadget (xorWordInterp k)) fourMask fourMask where
  output i x r := by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  wire w := by
    rcases w with _ | (i | i)
    · exact .inl ⟨0, fun _ => 0, fun _ _ => rfl⟩
    · change Fin 7 at i
      match i with
      | 0 => exact .inl ⟨0, id, fun _ _ => rfl⟩
      | 1 => exact .inl ⟨1, id, fun _ _ => rfl⟩
      | 2 => exact .inl ⟨2, id, fun _ _ => rfl⟩
      | 3 => exact .inl ⟨3, id, fun _ _ => rfl⟩
      | 4 => exact .inr (.inr ⟨0, id, fun _ _ => rfl⟩)
      | 5 => exact .inr (.inr ⟨1, id, fun _ _ => rfl⟩)
      | 6 => exact .inr (.inr ⟨2, id, fun _ _ => rfl⟩)
    · change Fin 5 at i
      match i with
      | 0 => exact .inr (.inl ⟨0, id, fun _ _ => rfl⟩)
      | 1 => exact .inr (.inl ⟨1, id, fun _ _ => rfl⟩)
      | 2 => exact .inr (.inl ⟨2, id, fun _ _ => rfl⟩)
      | 3 => exact .inr (.inr ⟨3, id, fun _ _ => rfl⟩)
      | 4 => exact .inr (.inl ⟨3, id, fun _ _ => rfl⟩)
  mask_xor := fourMask_xor
  rand_xor := fourMask_xor

private theorem xorThree_isSNI_word (k : ℕ) :
    IsSNI (xorThreeRefresh.toGadget (xorWordInterp k)) 3 := by
  refine xorThree_form.isSNI (masksIndependent_four fourMask_xor fourMask_xor
    (fun d hd => ?_) fun i => .inl ⟨i, fun _ h => h⟩)
  refine ⟨![d 0, d 1, d 2], fun i => ?_⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 =>
    change d 0 ^^^ d 1 ^^^ d 2 = d 3
    rw [xorSum_four, ← BitVec.xor_assoc, ← BitVec.xor_assoc] at hd
    exact BitVec.xor_eq_zero_iff.mp hd

end XorThree

/-- The refresh with one XOR gate that has three inputs keeps the secret. -/
theorem xorThreeRefresh_implements :
    Implements (xorThreeRefresh.toGadget xorBoolInterp) (boolEncoding 4) (boolEncoding 4)
      (fun s _ => s 0) := by
  intro x (r : Fin 3 → Bool) l
  obtain rfl : l = 0 := Subsingleton.elim _ _
  change ((x 0 0 ^^ r 0) ^^ ((x 0 1 ^^ r 1) ^^ ((x 0 2 ^^ r 2) ^^
    ((x 0 3 ^^ (r 0 ^^ r 1 ^^ r 2)) ^^ false)))) = (x 0 0 ^^ (x 0 1 ^^ (x 0 2 ^^ (x 0 3 ^^ false))))
  cases x 0 0 <;> cases x 0 1 <;> cases x 0 2 <;> cases x 0 3 <;> cases r 0 <;> cases r 1 <;>
    cases r 2 <;> rfl

/-- **The condition on the number of inputs is sharp for four shares.**
With one XOR gate that has three inputs, 3 random bits are sufficient for a 3-SNI refresh of
4 shares. The circuit is over `xorSignature`. Compare with `Masking.not_isSNI_of_arity_le`: for 4 shares
this theorem permits only signatures in which each operation has at most two inputs. -/
theorem xorThreeRefresh_isSNI : IsSNI (xorThreeRefresh.toGadget xorBoolInterp) 3 := by
  refine (xorThree_isSNI_word 1).map_value xorBoolInterp lsb (fun _ => false) (fun op _ a => ?_) ?_
    rfl (isUniform_lsb Nat.one_pos) (ofLsb 1) (lsb_ofLsb Nat.one_pos)
  · cases op with
    | two => exact lsb_xor _ _
    | three => exact (lsb_xor _ _).trans (congrArg (· ^^ lsb (a 2)) (lsb_xor _ _))
  · change (BitVec.getLsbD (0 : BitVec 1) 0) = false
    rfl

end Masking
