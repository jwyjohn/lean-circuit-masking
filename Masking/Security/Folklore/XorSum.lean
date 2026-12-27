/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Encoding
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The XOR of a tuple as a finite sum

The definition of `Masking.xorSum` uses a list.
This file gives the same value as a sum over `Fin n` in a group whose addition is the XOR.
Then the lemmas of Mathlib about finite sums apply to `xorSum`.

## Main definitions

* `Masking.XorWord k`: the `k`-bit words with the XOR as the addition.
* `Masking.Encoding.IsSolvable enc`: each share can set the secret to each value.

## Main statements

* `Masking.xorSum_eq_sum`: `xorSum` is a finite sum in `XorWord k`.
* `Masking.xorSum_update`: the effect of a change of one share.
* `Masking.xorSum_eq_zero_of_rev`: a tuple that is symmetric for the reversal of the shares, with
  the value zero in the middle, has the XOR zero.
* `Masking.xorEncoding_isSolvable`, `Masking.addEncoding_isSolvable`: the standard encodings are
  solvable.
-/

@[expose] public section

namespace Masking

variable {n k : ℕ}

/-- The `k`-bit words with the XOR as the addition. -/
def XorWord (k : ℕ) : Type := BitVec k

/-- The addition of the group `XorWord k` is the XOR. -/
instance XorWord.add (k : ℕ) : Add (XorWord k) := ⟨fun a b => BitVec.xor a b⟩

/-- The zero of the group `XorWord k` is the zero word. -/
instance XorWord.zero (k : ℕ) : Zero (XorWord k) := ⟨(0 : BitVec k)⟩

/-- Each element of the group `XorWord k` is its own inverse. -/
instance XorWord.neg (k : ℕ) : Neg (XorWord k) := ⟨fun a => a⟩

/-- The group of the `k`-bit words for the XOR. -/
instance XorWord.addCommGroup (k : ℕ) : AddCommGroup (XorWord k) :=
  { AddGroup.ofLeftAxioms (G := XorWord k) (fun a b c => BitVec.xor_assoc a b c)
      (fun a => BitVec.zero_xor (x := a)) (fun a => BitVec.xor_self (x := a)) with
    add_comm := fun a b => BitVec.xor_comm a b }

/-- The XOR of a tuple is a finite sum in the group `XorWord k`. -/
theorem xorSum_eq_sum (x : Fin n → BitVec k) :
    xorSum x = Finset.sum (M := XorWord k) Finset.univ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorSum_succ, ih]
    exact (Fin.sum_univ_succ (M := XorWord k) x).symm

/-- The XOR of the zero tuple is zero. -/
theorem xorSum_const_zero : xorSum (fun _ : Fin n => (0 : BitVec k)) = 0 := by
  rw [xorSum_eq_sum]
  exact Finset.sum_const_zero (M := XorWord k)

/-- A change of share `j` from `x j` to `v` adds `x j ⊕ v` to the secret. -/
theorem xorSum_update (x : Fin n → BitVec k) (j : Fin n) (v : BitVec k) :
    xorSum (Function.update x j v) = xorSum x ^^^ (x j ^^^ v) := by
  have h : xorSum (fun l => x l ^^^ Function.update x j v l) = x j ^^^ v := by
    rw [xorSum_eq_sum]
    refine (Finset.sum_eq_single (M := XorWord k) j (fun l _ hl => ?_) (by simp)).trans ?_
    · change x l ^^^ Function.update x j v l = 0
      rw [Function.update_of_ne hl, BitVec.xor_self]
      rfl
    · change x j ^^^ Function.update x j v j = _
      rw [Function.update_self]
  rw [xorSum_xor] at h
  rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The XOR of a tuple that is zero at each share but one. -/
theorem xorSum_update_zero (j : Fin n) (v : BitVec k) :
    xorSum (Function.update (fun _ => 0) j v) = v := by
  rw [xorSum_update, xorSum_const_zero]
  simp

/-- A tuple that is symmetric for the reversal of the shares has the XOR zero, when the share in
the middle is zero. The share in the middle exists when the number of shares is odd. -/
theorem xorSum_eq_zero_of_rev (x : Fin n → BitVec k) (h : ∀ j, x j.rev = x j)
    (hmid : ∀ j : Fin n, j.rev = j → x j = 0) : xorSum x = 0 := by
  rw [xorSum_eq_sum]
  refine Finset.sum_involution (M := XorWord k) (fun j _ => j.rev) ?_ ?_ ?_ ?_
  · intro j _
    change x j ^^^ x j.rev = 0
    rw [h, BitVec.xor_self]
    rfl
  · exact fun j _ hj hrev => hj (hmid j hrev)
  · exact fun j _ => Finset.mem_univ _
  · exact fun j _ => Fin.rev_rev j

/-- The XOR with the word `0` on the right. The lemma `BitVec.xor_zero` uses the literal `0#k`. -/
theorem xor_zero_word (a : BitVec k) : a ^^^ (0 : BitVec k) = a := BitVec.xor_zero

/-- The XOR with the word `0` on the left. The lemma `BitVec.zero_xor` uses the literal `0#k`. -/
theorem zero_xor_word (a : BitVec k) : (0 : BitVec k) ^^^ a = a := BitVec.zero_xor

/-- The word with the value one is not zero, when the word has one or more bits. -/
theorem one_ne_zero_bitVec (hk : 1 ≤ k) : (1 : BitVec k) ≠ 0 := by
  intro h
  have h := congrArg BitVec.toNat h
  have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  simp [Nat.mod_eq_of_lt hp] at h

/-! ### Solvable encodings -/

namespace Encoding

variable {V : Type*}

/-- Each share can set the secret: for each tuple, each share index `j`, and each secret `s`, a
new value of share `j` exists that gives the secret `s`. -/
def IsSolvable (enc : Encoding n V) : Prop :=
  ∀ (x : Fin n → V) (j : Fin n) (s : V), ∃ v, enc.decode (Function.update x j v) = s

instance IsSolvable.decidable [Fintype V] [DecidableEq V] (enc : Encoding n V) :
    Decidable enc.IsSolvable := by
  unfold IsSolvable
  infer_instance

end Encoding

/-- Boolean masking is solvable. -/
theorem xorEncoding_isSolvable (n k : ℕ) : (xorEncoding n k).IsSolvable := by
  intro x j s
  refine ⟨x j ^^^ (xorSum x ^^^ s), ?_⟩
  change xorSum _ = s
  rw [xorSum_update, ← BitVec.xor_assoc (x j), BitVec.xor_self, BitVec.zero_xor,
    ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Arithmetic masking in an additive commutative group is solvable. The library defines
`addEncoding` for each additive commutative monoid. This proof uses the subtraction of the group. -/
theorem addEncoding_isSolvable (n : ℕ) (V : Type*) [AddCommGroup V] :
    (addEncoding n V).IsSolvable := by
  intro x j s
  refine ⟨s - ∑ l ∈ Finset.univ \ {j}, x l, ?_⟩
  change ∑ l, Function.update x j _ l = s
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), sub_add_cancel]

end Masking
