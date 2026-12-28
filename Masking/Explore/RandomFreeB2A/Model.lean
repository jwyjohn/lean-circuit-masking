/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.LowerBound
public import Batteries.Data.BitVec

/-!
# Two models of a Boolean to arithmetic conversion without randomness

The question: does a conversion from Boolean masking to arithmetic masking modulo `2 ^ k` with
two shares exist that is first-order probing secure and that uses no random value?
The input sharing is uniform. The word "uniform" is a part of the notion `IsProbingSecure`.

## The word model

Each wire is a `k`-bit word. A probe reads a full word. The gates are the gates of
`wordSignature k`. The library has all notions for this model.
`Masking.RandomFreeB2A.IsRandomFreeB2A c` says that `c` has no random value and that `c` is a first-order
probing-secure implementation of the identity from `xorEncoding 2 k` to `addEncoding 2`.

## The bit model

Each wire is one bit. A probe reads one bit. The gates are the gates of `boolSignature`.

* **Input.** A Boolean sharing of a `k`-bit word is the same as `k` independent Boolean sharings
  of one bit. Thus the circuit has the input sharings `Fin k`, each with the encoding
  `boolEncoding 2`. The existing notion `IsProbingSecure` applies without a change.
* **Output.** For `k ≥ 2` the arithmetic encoding is not a bitwise encoding, because a carry connects
  the bit positions. Thus no family of independent encodings `Encoding 2 Bool`, one for each output
  index, describes it. (For `k = 1` the sum is the XOR, and `boolEncoding 2` describes it.) The
  circuit has the output indices `Fin k`: the wire `out i j` is bit `i` of the arithmetic share `j`.
  The predicate `Masking.RandomFreeB2A.ImplementsB2ABits` packs the bits of each share into a word and uses the
  existing encoding `addEncoding 2 (BitVec k)`.

The declarations `Masking.RandomFreeB2A.packShares_decode` and
`Masking.RandomFreeB2A.packSharingEquiv` show that this input model is exact: the packing is a bijection from the bitwise sharings of the bits of `s` to the
sharings of `s` for `xorEncoding`.

## Main definitions

These names are in the namespace `Masking.RandomFreeB2A`.

* `packBits`, `unpackBits`: the conversion between `k` bits and a `k`-bit word.
* `IsRandomFreeB2A`: the property in the word model.
* `ImplementsB2ABits`: correctness in the bit model.
* `IsRandomFreeB2ABits`: the property in the bit model.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

open Cslib.Circuits

variable {k : ℕ}

/-! ### Bits and words -/

/-- Pack `k` bits into a word. The bit with the index 0 is the least significant bit. -/
def packBits (b : Fin k → Bool) : BitVec k := BitVec.ofFnLE b

/-- The bits of a word. -/
def unpackBits (x : BitVec k) (i : Fin k) : Bool := x.getLsbD i

theorem getLsbD_packBits (b : Fin k → Bool) (i : ℕ) (hi : i < k) :
    (packBits b).getLsbD i = b ⟨i, hi⟩ := by
  simp [packBits, hi]

@[simp]
theorem unpackBits_packBits (b : Fin k → Bool) : unpackBits (packBits b) = b :=
  funext fun i => getLsbD_packBits b i i.isLt

@[simp]
theorem packBits_unpackBits (x : BitVec k) : packBits (unpackBits x) = x :=
  BitVec.eq_of_getLsbD_eq fun i hi => getLsbD_packBits _ i hi

/-- Pack each share: the share `j` of the result has the bits `x i j`. -/
def packShares {n : ℕ} (x : Fin k → Fin n → Bool) (j : Fin n) : BitVec k :=
  packBits fun i => x i j

/-- The bitwise Boolean encoding and the Boolean encoding of words agree. -/
theorem packShares_decode {n : ℕ} (x : Fin k → Fin n → Bool) :
    (xorEncoding n k).decode (packShares x) =
      packBits fun i => (boolEncoding n).decode (x i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_packBits _ i hi]
  simp only [xorEncoding, boolEncoding, xorSum]
  have h (l : List (Fin n)) :
      ((l.map (packShares x)).foldr (· ^^^ ·) 0).getLsbD i =
        (l.map (x ⟨i, hi⟩)).foldr xor false := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, BitVec.getLsbD_xor, ih, packShares,
        getLsbD_packBits _ i hi]
  simpa [List.ofFn_eq_map] using h (List.finRange n)

/-- The packing is a bijection between the bitwise sharings of the bits `s` and the word
sharings of the packed secret. Thus a uniform sharing in the bit model is a uniform sharing in
the word model. -/
def packSharingEquiv {n : ℕ} (s : Fin k → Bool) :
    ((i : Fin k) → (boolEncoding n).Sharing (s i)) ≃ (xorEncoding n k).Sharing (packBits s) where
  toFun x := ⟨packShares fun i => (x i).1, by
    rw [packShares_decode]
    exact congrArg packBits (funext fun i => (x i).2)⟩
  invFun y := fun i => ⟨fun j => unpackBits (y.1 j) i, by
    have h := y.2
    have e : y.1 = packShares fun i j => unpackBits (y.1 j) i :=
      funext fun j => (packBits_unpackBits (y.1 j)).symm
    rw [e, packShares_decode] at h
    have h := congrFun (congrArg unpackBits h) i
    simpa using h⟩
  left_inv x := by
    funext i
    apply Subtype.ext
    funext j
    exact congrFun (unpackBits_packBits fun i => (x i).1 j) i
  right_inv y := by
    apply Subtype.ext
    funext j
    exact packBits_unpackBits (y.1 j)

/-! ### The word model -/

/-- The circuit `c` is a conversion from Boolean masking to arithmetic masking modulo `2 ^ k`
with two shares. It is first-order probing secure, and it uses no random value. -/
def IsRandomFreeB2A (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2) : Prop :=
  c.randCount = 0 ∧
    IsProbingSecureImpl (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) 1 c

/-! ### The bit model -/

/-- Correctness in the bit model. The input sharing `i` is a Boolean sharing of bit `i` of the
secret. The output wire `(i, j)` is bit `i` of the arithmetic share `j`. -/
def ImplementsB2ABits {R W : Type*} (G : Gadget (Fin k) (Fin k) 2 2 Bool R W) : Prop :=
  ∀ x r, (addEncoding 2 (BitVec k)).decode (packShares (G.output x r)) =
    packBits fun i => (boolEncoding 2).decode (x i)

/-- Correctness in the bit model, in the words of the word model: the packed output shares are an
arithmetic sharing of the secret of the packed input shares. -/
theorem implementsB2ABits_iff {R W : Type*} (G : Gadget (Fin k) (Fin k) 2 2 Bool R W) :
    ImplementsB2ABits G ↔ ∀ x r, (addEncoding 2 (BitVec k)).decode (packShares (G.output x r)) =
      (xorEncoding 2 k).decode (packShares x) := by
  simp only [ImplementsB2ABits, packShares_decode]

/-- The circuit `c` is a bit-level conversion from Boolean masking to arithmetic masking modulo
`2 ^ k` with two shares. It is first-order probing secure, and it uses no random bit. -/
def IsRandomFreeB2ABits (c : MaskedCircuit boolSignature (Fin k) (Fin k) 2 2) : Prop :=
  c.randCount = 0 ∧ c.WellFormed ∧ ImplementsB2ABits (c.toGadget boolInterp) ∧
    IsProbingSecure (c.toGadget boolInterp) (boolEncoding 2) 1

/-! ### Decidability -/

instance _root_.Masking.MaskedCircuit.WellFormed.decidable {σ : Signature.{0}} {ι κ : Type*}
    {nI nO : ℕ} [Fintype κ] (c : MaskedCircuit σ ι κ nI nO) : Decidable c.WellFormed := by
  unfold MaskedCircuit.WellFormed
  infer_instance

instance IsRandomFreeB2A.decidable (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2) :
    Decidable (IsRandomFreeB2A c) := by
  unfold IsRandomFreeB2A IsProbingSecureImpl
  infer_instance

instance ImplementsB2ABits.decidable {R W : Type*} [Fintype R]
    (G : Gadget (Fin k) (Fin k) 2 2 Bool R W) : Decidable (ImplementsB2ABits G) := by
  unfold ImplementsB2ABits
  infer_instance

instance IsRandomFreeB2ABits.decidable (c : MaskedCircuit boolSignature (Fin k) (Fin k) 2 2) :
    Decidable (IsRandomFreeB2ABits c) := by
  unfold IsRandomFreeB2ABits
  infer_instance

end Masking.RandomFreeB2A
