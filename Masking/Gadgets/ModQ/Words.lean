/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.B2AProgram
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-!
# Boolean sharings of words and the extraction of the bits

The input of Algorithm 9 of the reference is one Boolean sharing of a `k`-bit word. The input of
the circuit `Masking.secB2A n k q` is one Boolean sharing for each bit. This file connects the two
formats.

## Main definitions

* `Masking.bitColumn x u`: the bits `u` of the shares of a word.
* `Masking.bitColumnEquiv s`: the bijection between the Boolean sharings of the word `s` and the
  families of Boolean sharings of its bits.
* `Masking.ExtractWire n k`: the wires of the extraction: the shares of the word, the values
  `x >> u`, and the values `(x >> u) ∧ 1`.
* `Masking.secB2AWord n k q`: the conversion with the word as input. The gadget has the wires of
  the extraction and the wires of the circuit `secB2A n k q`.

## Main statements

* `Masking.decode_bitColumn`: the bit columns keep the secret.
* `Masking.sum_ringBit_getLsbD`: the sum of `2 ^ u * b u` for the bits `b u` of a word is the
  unsigned value of the word.
* `Masking.ExtractWire.toNat_value_bit`: the extraction gives the bit columns.
* `Masking.card_extractWire`: the extraction has the `n` shares and `2 * k * n` results of
  operations.

## Implementation notes

The basis `modSignature q` has no shift and no bitwise operation. Thus the extraction is not a
part of the circuit. The gadget `secB2AWord` is a semantic model: its values are words or residues,
and an adversary can probe the wires of the extraction also. The number of wires is a count in this
model, not a count of gates of a circuit.

## References

* T. Schneider, C. Paglialonga, T. Oder, T. Güneysu, *Efficiently Masking Binomial Sampling at
  Arbitrary Orders for Lattice-Based Crypto*, PKC 2019.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {n k : ℕ}

/-! ### The bit columns -/

/-- The bits `u` of the shares of a word. -/
def bitColumn (x : Fin n → BitVec k) (u : ℕ) (j : Fin n) : Bool := (x j).getLsbD u

/-- The bit column `u` is a Boolean sharing of the bit `u` of the secret word. -/
theorem decode_bitColumn (x : Fin n → BitVec k) (u : ℕ) :
    (boolEncoding n).decode (bitColumn x u) = ((xorEncoding n k).decode x).getLsbD u := by
  induction n with
  | zero => simp [boolEncoding, xorEncoding]
  | succ n ih =>
    have h := ih fun j => x j.succ
    simp only [boolEncoding, xorEncoding] at h ⊢
    rw [xorSum_succ, BitVec.getLsbD_xor, ← h, List.ofFn_succ, List.foldr_cons]
    rfl

private theorem exists_word (b : ℕ → Bool) (k : ℕ) :
    ∃ w : BitVec k, ∀ u < k, w.getLsbD u = b u := by
  induction k with
  | zero => exact ⟨0, fun u hu => absurd hu (Nat.not_lt_zero u)⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨BitVec.cons (b k) w, fun u hu => ?_⟩
    rw [BitVec.getLsbD_cons]
    by_cases h : u = k
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
      exact hw u (by omega)

/-- A Boolean sharing of a word is one Boolean sharing for each bit of the word. -/
noncomputable def bitColumnEquiv (s : BitVec k) :
    (xorEncoding n k).Sharing s ≃ ((u : Fin k) → (boolEncoding n).Sharing (s.getLsbD u)) :=
  Equiv.ofBijective
    (fun x u => ⟨bitColumn x.1 u, (decode_bitColumn x.1 u).trans (by rw [x.2])⟩) (by
      constructor
      · intro x y h
        refine Subtype.ext (funext fun j => BitVec.eq_of_getLsbD_eq fun u hu => ?_)
        exact congrFun (congrArg Subtype.val (congrFun h ⟨u, hu⟩)) j
      · intro b
        choose x hx using fun j =>
          exists_word (fun u => if h : u < k then (b ⟨u, h⟩).1 j else false) k
        have hx' (u : Fin k) : bitColumn x u = (b u).1 := funext fun j =>
          (hx j u u.isLt).trans (dite_eq_left u.isLt)
        refine ⟨⟨x, BitVec.eq_of_getLsbD_eq fun u hu => ?_⟩, funext fun u => Subtype.ext (hx' u)⟩
        rw [← decode_bitColumn, hx' ⟨u, hu⟩]
        exact (b ⟨u, hu⟩).2)

theorem bitColumnEquiv_apply (s : BitVec k) (x : (xorEncoding n k).Sharing s) (u : Fin k) :
    (bitColumnEquiv s x u).1 = bitColumn x.1 u := rfl

/-! ### The value of a word -/

private theorem sum_testBit {V : Type*} [CommRing V] (m k : ℕ) :
    ∑ u ∈ Finset.range k, (2 : V) ^ u * ringBit (m.testBit u) = (m % 2 ^ k : ℕ) := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hb : (ringBit (m.testBit k) : V) = (m / 2 ^ k % 2 : ℕ) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ringBit]
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]
    rw [Finset.sum_range_succ, ih, hb, pow_succ, Nat.mod_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]

/-- The bits of a word give its unsigned value, in each commutative ring. -/
theorem sum_ringBit_getLsbD {V : Type*} [CommRing V] (w : BitVec k) :
    ∑ u : Fin k, (2 : V) ^ (u : ℕ) * ringBit (w.getLsbD u) = (w.toNat : V) := by
  rw [Fin.sum_univ_eq_sum_range (fun u => (2 : V) ^ u * ringBit (w.getLsbD u)) k]
  simp only [← BitVec.testBit_toNat]
  rw [sum_testBit, Nat.mod_eq_of_lt w.isLt]

/-! ### The extraction -/

/-- The wires of the extraction of the bits of the shares. -/
inductive ExtractWire (n k : ℕ)
  /-- A share of the word. -/
  | share (j : Fin n)
  /-- The value `x j >> u`. -/
  | shift (u : Fin k) (j : Fin n)
  /-- The value `(x j >> u) ∧ 1`. -/
  | bit (u : Fin k) (j : Fin n)
  deriving DecidableEq, Fintype

namespace ExtractWire

/-- The value of a wire. -/
def value (x : Fin n → BitVec k) : ExtractWire n k → BitVec k
  | .share j => x j
  | .shift u j => x j >>> (u : ℕ)
  | .bit u j => (x j >>> (u : ℕ)) &&& 1

/-- The index of the share that a wire reads. -/
def idx : ExtractWire n k → Fin n
  | .share j | .shift _ j | .bit _ j => j

theorem value_congr {x y : Fin n → BitVec k} (w : ExtractWire n k) (h : x w.idx = y w.idx) :
    w.value x = w.value y := by
  cases w <;> simp only [value, idx] at h ⊢ <;> rw [h]

/-- The extraction gives the bit columns. -/
theorem toNat_value_bit {V : Type*} [CommRing V] (x : Fin n → BitVec k) (u : Fin k) (j : Fin n) :
    (((ExtractWire.bit u j).value x).toNat : V) = ringBit (bitColumn x u j) := by
  have hk : 1 < 2 ^ k := Nat.one_lt_two_pow (by have := u.isLt; omega)
  have h₁ : (1 : BitVec k).toNat = 1 := by simp [Nat.mod_eq_of_lt hk]
  rw [value, BitVec.toNat_and, h₁, Nat.and_one_is_mod, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, bitColumn, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq,
    ringBit]
  rcases Nat.mod_two_eq_zero_or_one ((x j).toNat / 2 ^ (u : ℕ)) with h | h <;> simp [h]

end ExtractWire

/-- The extraction has the `n` shares of the word and `2 * k * n` results of operations: one shift
and one conjunction for each bit of each share. -/
theorem card_extractWire (n k : ℕ) : Fintype.card (ExtractWire n k) = n + 2 * k * n := by
  let e : ExtractWire n k ≃ Fin n ⊕ (Fin k × Fin n) ⊕ (Fin k × Fin n) :=
    { toFun := fun
        | .share j => .inl j
        | .shift u j => .inr (.inl (u, j))
        | .bit u j => .inr (.inr (u, j))
      invFun := fun
        | .inl j => .share j
        | .inr (.inl p) => .shift p.1 p.2
        | .inr (.inr p) => .bit p.1 p.2
      left_inv := fun w => by cases w <;> rfl
      right_inv := fun w => by rcases w with _ | _ | _ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### The conversion of a word -/

/-- The word of a value. An input share is always a word. The word of a residue is zero. -/
def toWord {q : ℕ} : BitVec k ⊕ ZMod q → BitVec k := Sum.elim id fun _ => 0

/-- The residue of a value. A wire of the circuit always has a residue. The residue of a word is
zero. -/
def toResidue {q : ℕ} : BitVec k ⊕ ZMod q → ZMod q := Sum.elim (fun _ => 0) id

/-- The conversion of a word: the extraction of the bits of each share, and then the circuit
`secB2A n k q`. The input `u` of the circuit is the bit column `u`, which the wires
`ExtractWire.bit u j` give. -/
def secB2AWord (n k q : ℕ) : Gadget (Fin 1) (Fin 1) n n (BitVec k ⊕ ZMod q)
    (Fin (secB2A n k q).randCount → ZMod q)
    (ExtractWire n k ⊕ Option (Wire (secB2A n k q).inputCount (secB2A n k q).size)) where
  wire
    | .inl w, x, _ => .inl (w.value fun j => toWord (x 0 j))
    | .inr w, x, r => .inr (((secB2A n k q).toGadget (modInterp q)).wire w
        (fun u j => (((ExtractWire.bit u j).value fun j => toWord (x 0 j)).toNat : ZMod q)) r)
  out i j := .inr (((secB2A n k q).toGadget (modInterp q)).out i j)

end Masking
