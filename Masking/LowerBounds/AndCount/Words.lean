/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.AndCount.Transfer

/-!
# Bit-level gadgets on words

A bit-level circuit for a function on `k`-bit words has one input sharing for each bit.
The definition `Masking.Gadget.packWords` collects the bits into words. Then the notion
`Masking.Implements` applies with the word encodings `xorEncoding` and `addEncoding`.

## Main statements

* `Masking.implements_packWords_xor_iff`: for Boolean masking, the notion on words and the notion
  on bits agree.
* `Masking.exists_circuit_of_implements_packWords`: the specialisation of a masked circuit on words
  with an arbitrary input encoding and a Boolean-masked output, for one output word.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {ι κ R W : Type*} {n k nI nO : ℕ}

/-- The bits of word shares: one sharing for each bit. -/
def bitShares (x : ι → Fin nI → BitVec k) : ι × Fin k → Fin nI → Bool :=
  fun p l => (x p.1 l)[p.2]

/-- The words of bit shares. Bit zero is the least significant bit. -/
def wordShares (x : ι × Fin k → Fin nI → Bool) : ι → Fin nI → BitVec k :=
  fun i l => BitVec.ofFnLE fun b => x (i, b) l

/-- Bit `b` of a word share is the bit share of input `(i, b)`. -/
@[simp]
theorem getElem_wordShares (x : ι × Fin k → Fin nI → Bool) (i : ι) (l : Fin nI) (b : ℕ)
    (hb : b < k) : (wordShares x i l)[b] = x (i, ⟨b, hb⟩) l :=
  BitVec.getElem_ofFnLE _ b hb

/-- The map from bits to words and back is the identity. -/
@[simp]
theorem bitShares_wordShares (x : ι × Fin k → Fin nI → Bool) : bitShares (wordShares x) = x := by
  funext p l
  exact getElem_wordShares x p.1 l p.2.val p.2.isLt

/-- The map from words to bits and back is the identity. -/
@[simp]
theorem wordShares_bitShares (x : ι → Fin nI → BitVec k) : wordShares (bitShares x) = x := by
  funext i l
  ext b hb
  exact getElem_wordShares _ i l b hb

/-- A bit-level gadget as a gadget on `k`-bit words. A wire of the new gadget is a tuple of `k`
wires. Use this definition for the correctness of a gadget only. A probe on a wire of the new
gadget gives `k` bits. Thus the security notions of the new gadget are not the notions of the
bit-level gadget. -/
def Gadget.packWords (G : Gadget (ι × Fin k) (κ × Fin k) nI nO Bool R W) :
    Gadget ι κ nI nO (BitVec k) R (Fin k → W) where
  wire w x r := BitVec.ofFnLE fun b => G.wire (w b) (bitShares x) r
  out q j b := G.out (q, b) j

/-- The output shares of the word gadget are the words of the output bits. -/
theorem Gadget.output_packWords (G : Gadget (ι × Fin k) (κ × Fin k) nI nO Bool R W)
    (x : ι → Fin nI → BitVec k) (r : R) :
    G.packWords.output x r = wordShares (G.output (bitShares x) r) := rfl

/-- The value of a sum of words is the sum of the values modulo `2 ^ k`. -/
theorem toNat_sum_words (x : Fin n → BitVec k) :
    (∑ l, x l).toNat = (∑ l, (x l).toNat) % 2 ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, BitVec.toNat_add, ih, Nat.add_mod_mod]

/-- Each bit of a XOR of words is the XOR of the bits. -/
theorem getElem_xorSum (x : Fin n → BitVec k) (b : ℕ) (hb : b < k) :
    (xorSum x)[b] = (boolEncoding n).decode fun l => (x l)[b] := by
  change _ = (List.ofFn fun l => (x l)[b]).foldr Bool.xor false
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ← ih fun l => x l.succ, ← BitVec.getElem_xor hb]
    congr 1
    exact xorSum_succ x

/-- Each bit of the XOR of the words is the XOR of the bit shares. -/
theorem getElem_xorSum_wordShares (y : κ × Fin k → Fin nO → Bool) (q : κ) (b : ℕ) (hb : b < k) :
    (xorSum (wordShares y q))[b] = (boolEncoding nO).decode (y (q, ⟨b, hb⟩)) := by
  rw [getElem_xorSum]
  congr 1
  funext l
  exact getElem_wordShares y q l b hb

/-- For Boolean masking, a bit-level gadget implements a function on words exactly when it
implements the function on bits. -/
theorem implements_packWords_xor_iff (G : Gadget (ι × Fin k) (κ × Fin k) nI nO Bool R W)
    (f : (ι → BitVec k) → κ → BitVec k) :
    Implements G.packWords (xorEncoding nI k) (xorEncoding nO k) f ↔
      Implements G (boolEncoding nI) (boolEncoding nO)
        fun s p => (f (fun i => BitVec.ofFnLE fun b => s (i, b)) p.1)[p.2] := by
  have input (x : ι × Fin k → Fin nI → Bool) (i : ι) :
      (BitVec.ofFnLE fun b => (boolEncoding nI).decode (x (i, b))) =
        xorSum (wordShares x i) := by
    ext b hb
    rw [BitVec.getElem_ofFnLE, getElem_xorSum_wordShares]
  constructor
  · intro h x r p
    have h := congrArg (fun w : BitVec k => w[p.2]) (h (wordShares x) r p.1)
    change (xorSum (wordShares (G.output (bitShares (wordShares x)) r) p.1))[p.2.val] =
      (f (fun i => xorSum (wordShares x i)) p.1)[p.2.val] at h
    rw [getElem_xorSum_wordShares, bitShares_wordShares] at h
    simp only [input]
    exact h
  · intro h x r q
    change xorSum (wordShares (G.output (bitShares x) r) q) = f (fun i => xorSum (x i)) q
    ext b hb
    have h := h (bitShares x) r (q, ⟨b, hb⟩)
    simp only [input, wordShares_bitShares] at h
    exact (getElem_xorSum_wordShares _ q b hb).trans h

/-- The specialisation for a circuit on words with a Boolean-masked output. The input encoding is
arbitrary. Set each bit of the input shares to a bit of `z` or to zero, as `s` says. The result is a
circuit without masking with the same number of AND gates. It computes the bits of one output word
`q` of `f`, applied to the decoded input words. -/
theorem exists_circuit_of_implements_packWords
    (c : MaskedCircuit boolSignature (ι × Fin k) (κ × Fin k) nI nO)
    {encIn : Encoding nI (BitVec k)} {f : (ι → BitVec k) → κ → BitVec k}
    (h : Implements (c.toGadget boolInterp).packWords encIn (xorEncoding nO k) f)
    (s : ι × Fin k → Fin nI → Option (Fin n)) (q : κ) :
    ∃ C : Circuit boolSignature n k, andGates C.program = c.andCount ∧
      C.Computes boolInterp fun z j =>
        (f (fun i => encIn.decode (wordShares (fun p l => (s p l).elim false z) i)) q)[j] := by
  obtain ⟨C, hC, hv⟩ := exists_circuit_specialize c s fun j => (q, j)
  refine ⟨C, hC, fun z => funext fun j => (hv z j).trans ?_⟩
  have h := congrArg (fun w : BitVec k => w[j])
    (h (wordShares fun p l => (s p l).elim false z) (fun _ => false) q)
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (getElem_xorSum_wordShares ((c.toGadget boolInterp).output
    (bitShares (wordShares fun p l => (s p l).elim false z)) fun _ => false) q j.val j.isLt).symm
  rw [bitShares_wordShares]

end Masking
