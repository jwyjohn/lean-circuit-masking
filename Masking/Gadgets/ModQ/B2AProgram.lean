/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.Linear
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# The programs of the conversion from Boolean to arithmetic masking modulo `q`

This file has the encoding of bits in `ZMod q` and the programs of the conversion of Schneider,
Paglialonga, Oder and Güneysu (Section 4 of the reference). The proofs are in
`Masking.Gadgets.ModQ.Conversion`, `Masking.Gadgets.ModQ.B2ABit`, and `Masking.Gadgets.ModQ.B2A`.

## Main definitions

* `Masking.bitEncoding n V`: the Boolean encoding of one bit, in a commutative ring `V`.
* `Masking.b2aBit n q`: the conversion `B2A_{q-Bit}` (Algorithms 6 and 7) of one bit, without the
  final refresh.
* `Masking.secB2ABit n q`: the conversion `SecB2A_{q-Bit}` (Algorithm 5) of one bit.
* `Masking.secB2A n k q`: the conversion `SecB2A_q` (Algorithm 9) of `k` bits.

## The embedding of bits

A `Gadget` has one value type for all wires. The input shares are bits, and the output shares are
elements of `ZMod q`. This file represents the bit `b` by the element `0` or `1` of `ZMod q`.
There are three reasons:

* The algorithm of the reference computes with the bits as elements of `ZMod q`. Thus the program
  needs no gate for a change of the type.
* The operation `a + b - 2 * a * b` is associative on each commutative ring, and it is the XOR on
  the elements `0` and `1`. Thus `bitEncoding` is defined for all tuples, and the correctness
  statement needs no condition on the inputs. `bitEncoding_bits` gives the connection with
  `boolEncoding`.
* The security notions quantify over all inputs. For `q > 2`, a proof for all elements of `ZMod q`
  covers more inputs than a proof for bits.

For `q ≥ 2`, the elements `0` and `1` are different, and the map `ringBit` is an embedding of the
bits. For `q = 1`, the two bits have the same image, and the statements for bits have no content.
For `q = 2`, the bits are all elements of the ring.

For an odd `q ≥ 3` and `n ≥ 1`, a share that is equal to the inverse of `2` forces the decoded
secret to this same value. Thus the encoding `bitEncoding n (ZMod q)` on the full ring is not
private for the order 1. For this reason, the statements on probing security use random sharings
in `Bool`. See `Masking.IsNI.sameDist_embedded`.

## References

* T. Schneider, C. Paglialonga, T. Oder, T. Güneysu, *Efficiently Masking Binomial Sampling at
  Arbitrary Orders for Lattice-Based Crypto*, PKC 2019.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### The Boolean encoding in a ring -/

section Encoding

variable {V : Type*} [CommRing V] {n : ℕ}

/-- The arithmetic form of the XOR. On the elements `0` and `1`, this is the XOR. -/
def ringXor (a b : V) : V := a + b - 2 * (a * b)

/-- The element `0` or `1` of a ring for a bit. -/
def ringBit (b : Bool) : V := if b then 1 else 0

theorem ringXor_assoc (a b c : V) : ringXor (ringXor a b) c = ringXor a (ringXor b c) := by
  unfold ringXor
  ring

@[simp]
theorem ringXor_zero (a : V) : ringXor a 0 = a := by simp [ringXor]

@[simp]
theorem zero_ringXor (a : V) : ringXor 0 a = a := by simp [ringXor]

theorem ringXor_bits (a b : Bool) :
    ringXor (ringBit a) (ringBit b) = (ringBit (a ^^ b) : V) := by
  cases a <;> cases b <;> simp [ringXor, ringBit]
  norm_num

/-- The Boolean encoding in a commutative ring. The secret is the XOR of the shares, in its
arithmetic form. -/
def bitEncoding (n : ℕ) (V : Type*) [CommRing V] : Encoding n V where
  decode x := (List.ofFn x).foldr ringXor 0

/-- For shares that are bits, the secret is the XOR of the bits. -/
theorem bitEncoding_bits (b : Fin n → Bool) :
    (bitEncoding n V).decode (fun j => ringBit (b j)) = ringBit ((boolEncoding n).decode b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih fun j => b j.succ
    simp only [bitEncoding, boolEncoding] at h ⊢
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons, h, ringXor_bits]

end Encoding

/-! ### The programs -/

namespace ModQ

variable {q N : ℕ}

/-- The refresh from `m + 1` shares to `m + 2` shares (lines 1 to 7 of Algorithm 7).
The last new share is the sum of the random values. -/
def expandM (base : ℕ) (as : ℕ → WireId) : ℕ → BuildM (modSignature q) N (ℕ → WireId)
  | 0 => do
      let r ← freshRand base
      let b ← sub (as 0) r
      pure fun l => if l = 0 then b else r
  | m + 1 => do
      let bs ← expandM base as m
      let r ← freshRand base
      let b ← sub (as (m + 1)) r
      let a ← add (bs (m + 1)) r
      pure fun l => if l = m + 2 then a else if l = m + 1 then b else bs l

/-- The values `b - 2 * (b * x)` for the first `l` shares `b` (lines 8 to 10 of Algorithm 7).
The gate for the product with two is the addition `p + p`. -/
def twistM (bs : ℕ → WireId) (x : WireId) : ℕ → BuildM (modSignature q) N (ℕ → WireId)
  | 0 => pure bs
  | l + 1 => do
      let cs ← twistM bs x l
      let p ← mul (bs l) x
      let d ← add p p
      let c ← sub (bs l) d
      pure (Function.update cs l c)

/-- The conversion of the first `m + 1` Boolean shares to `m + 1` arithmetic shares
(Algorithm 6). -/
def convM (base : ℕ) (xs : ℕ → WireId) : ℕ → BuildM (modSignature q) N (ℕ → WireId)
  | 0 => pure xs
  | m + 1 => do
      let as ← convM base xs m
      let bs ← expandM base as m
      let cs ← twistM bs (xs (m + 1)) (m + 2)
      let c ← add (cs 0) (xs (m + 1))
      pure (Function.update cs 0 c)

/-- The conversion of one bit with the final refresh (Algorithm 5). -/
def secB2ABitM (n base : ℕ) (xs : ℕ → WireId) :
    BuildM (modSignature q) N (Fin n → WireId) := do
  let as ← convM base xs (n - 1)
  refreshM base fun i : Fin n => as i

/-- One step of the conversion of `k` bits: `A ← 2 * A + B`, where `B` is the conversion of the
next bit (lines 3 and 4 of Algorithm 9). -/
def hornerStepM (n base : ℕ) (as : Fin n → WireId) (u : ℕ) :
    BuildM (modSignature q) N (Fin n → WireId) := do
  let bs ← secB2ABitM n base (shareId n u)
  tabulateM (fun j => do
    let d ← add (as j) (as j)
    add d (bs j)) (List.finRange n)

/-- The conversion of `m + 1` bits. The bit `m` is the most significant bit, and the program
converts it first. -/
def secB2AM (n base m : ℕ) : BuildM (modSignature q) N (Fin n → WireId) := do
  let as ← secB2ABitM n base (shareId n m)
  (List.range m).reverse.foldlM (hornerStepM n base) as

end ModQ

/-- The program of the conversion of one bit without the final refresh. -/
def b2aBitBody (n q : ℕ) :
    BuildM (modSignature q) (1 * n + n * (n - 1) / 2) (List (List WireId)) := do
  let as ← ModQ.convM (randId 1 n 0) (shareId n 0) (n - 1)
  pure [List.ofFn fun i : Fin n => as i]

/-- The conversion `B2A_{q-Bit}` (Algorithm 6 of the reference) of one bit, without the final
refresh. -/
def b2aBit (n q : ℕ) : MaskedCircuit (modSignature q) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (n * (n - 1) / 2) (b2aBitBody n q)

/-- The program of the conversion of one bit. -/
def secB2ABitBody (n q : ℕ) :
    BuildM (modSignature q) (1 * n + n * (n - 1)) (List (List WireId)) := do
  let ys ← ModQ.secB2ABitM n (randId 1 n 0) (shareId n 0)
  pure [List.ofFn ys]

/-- The conversion `SecB2A_{q-Bit}` (Algorithm 5 of the reference) of one bit: `n` Boolean shares
of a bit give `n` arithmetic shares modulo `q`. -/
def secB2ABit (n q : ℕ) : MaskedCircuit (modSignature q) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (n * (n - 1)) (secB2ABitBody n q)

/-- The program of the conversion of `k` bits. For `k = 0` the program has no output. -/
def secB2ABody (n q : ℕ) :
    (k : ℕ) → BuildM (modSignature q) (k * n + k * (n * (n - 1))) (List (List WireId))
  | 0 => pure []
  | m + 1 => do
      let ys ← ModQ.secB2AM n (randId (m + 1) n 0) m
      pure [List.ofFn ys]

/-- The conversion `SecB2A_q` (Algorithm 9 of the reference) of `k` bits. The input `i` is the
Boolean sharing of the bit `i`. The bit `0` is the least significant bit. -/
def secB2A (n k q : ℕ) : MaskedCircuit (modSignature q) (Fin k) (Fin 1) n n :=
  MaskedCircuit.build k n n 1 (k * (n * (n - 1))) (secB2ABody n q k)

end Masking
