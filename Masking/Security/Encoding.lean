/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Foundations.Count
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

/-!
# Encodings (sharings)

An encoding gives the secret value of a tuple of `n` shares.

## Main definitions

* `Masking.Encoding n V`: an encoding with `n` shares in `V`.
* `Masking.xorEncoding n k`: Boolean masking on `k`-bit words. The secret is the XOR of the
  shares.
* `Masking.addEncoding n V`: arithmetic masking. The secret is the sum of the shares.
  For `V = BitVec k` this is the sum modulo `2 ^ k`. For `V = ZMod q` this is the sum modulo `q`.
* `Masking.Encoding.Sharing enc s`: the type of the valid sharings of the secret `s`.
* `Masking.Encoding.IsPrivate enc t`: each set of at most `t` shares of a uniformly random
  sharing has a distribution that does not depend on the secret.
-/

@[expose] public section

namespace Masking

/-- An encoding with `n` shares in `V`. -/
structure Encoding (n : ℕ) (V : Type*) where
  /-- The secret value of a tuple of shares. -/
  decode : (Fin n → V) → V

/-- The XOR of a tuple of words. -/
def xorSum {n k : ℕ} (x : Fin n → BitVec k) : BitVec k :=
  (List.ofFn x).foldr (· ^^^ ·) 0

/-- Boolean masking: the secret is the XOR of the shares. -/
def xorEncoding (n k : ℕ) : Encoding n (BitVec k) where
  decode := xorSum

/-- Arithmetic masking: the secret is the sum of the shares. -/
def addEncoding (n : ℕ) (V : Type*) [AddCommMonoid V] : Encoding n V where
  decode x := ∑ j, x j

/-- Boolean masking on bits: the secret is the XOR of the shares. -/
def boolEncoding (n : ℕ) : Encoding n Bool where
  decode x := (List.ofFn x).foldr xor false

namespace Encoding

variable {n : ℕ} {V : Type*}

/-- The valid sharings of the secret `s`. -/
abbrev Sharing (enc : Encoding n V) (s : V) : Type _ :=
  {x : Fin n → V // enc.decode x = s}

/-- Each secret has a sharing. -/
def IsSurjective (enc : Encoding n V) : Prop :=
  ∀ s, ∃ x, enc.decode x = s

/-- `enc.IsPrivate t`: each set of at most `t` shares of a uniformly random sharing has a
distribution that does not depend on the secret. -/
def IsPrivate [Fintype V] [DecidableEq V] (enc : Encoding n V) (t : ℕ) : Prop :=
  ∀ T : Finset (Fin n), T.card ≤ t → ∀ s s' : V,
    SameDist (fun x : enc.Sharing s => T.restrict x.1) (fun x : enc.Sharing s' => T.restrict x.1)

/-- Each secret has the same number of sharings. -/
def IsBalanced [Fintype V] [DecidableEq V] (enc : Encoding n V) : Prop :=
  ∀ s s' : V, Fintype.card (enc.Sharing s) = Fintype.card (enc.Sharing s')

instance IsPrivate.decidable [Fintype V] [DecidableEq V] (enc : Encoding n V) (t : ℕ) :
    Decidable (enc.IsPrivate t) := by
  unfold IsPrivate
  infer_instance

theorem IsPrivate.mono [Fintype V] [DecidableEq V] {enc : Encoding n V} {t t' : ℕ}
    (h : enc.IsPrivate t) (ht : t' ≤ t) : enc.IsPrivate t' := by
  sorry

end Encoding

/-! ### The XOR of a tuple -/

@[simp]
theorem xorSum_zero {k : ℕ} (x : Fin 0 → BitVec k) : xorSum x = 0 := by
  sorry

theorem xorSum_succ {n k : ℕ} (x : Fin (n + 1) → BitVec k) :
    xorSum x = x 0 ^^^ xorSum (fun j : Fin n => x j.succ) := by
  sorry

theorem xorSum_castSucc {n k : ℕ} (x : Fin (n + 1) → BitVec k) :
    xorSum x = xorSum (fun j : Fin n => x j.castSucc) ^^^ x (Fin.last n) := by
  sorry

/-- The XOR of a share-wise XOR is the XOR of the two XOR sums. -/
theorem xorSum_xor {n k : ℕ} (x y : Fin n → BitVec k) :
    xorSum (fun j => x j ^^^ y j) = xorSum x ^^^ xorSum y := by
  sorry

/-- The XOR sum does not depend on the sequence of the shares. -/
theorem xorSum_comp_equiv {n k : ℕ} (x : Fin n → BitVec k) (e : Fin n ≃ Fin n) :
    xorSum (x ∘ e) = xorSum x := by
  sorry

theorem xorSum_two {k : ℕ} (x : Fin 2 → BitVec k) : xorSum x = x 0 ^^^ x 1 := by
  sorry

/-! ### Privacy of the standard encodings -/

/-- The number of Boolean sharings of each secret is `(2 ^ k) ^ n`. -/
theorem card_sharing_xorEncoding (n k : ℕ) (s : BitVec k) :
    Fintype.card ((xorEncoding (n + 1) k).Sharing s) = (2 ^ k) ^ n := by
  sorry

theorem xorEncoding_isSurjective (n k : ℕ) : (xorEncoding (n + 1) k).IsSurjective := by
  sorry

/-- Boolean masking with `n + 1` shares is private against `n` probes. -/
theorem xorEncoding_isPrivate (n k : ℕ) : (xorEncoding (n + 1) k).IsPrivate n := by
  sorry

/-- Boolean masking is not private against a probe on each share. -/
theorem xorEncoding_not_isPrivate (n k : ℕ) (hk : 0 < k) :
    ¬ (xorEncoding (n + 1) k).IsPrivate (n + 1) := by
  sorry

/-- Arithmetic masking in a finite additive group with `n + 1` shares is private against `n`
probes. -/
theorem addEncoding_isPrivate (n : ℕ) (V : Type*) [AddCommGroup V] [Fintype V] [DecidableEq V] :
    (addEncoding (n + 1) V).IsPrivate n := by
  sorry

theorem addEncoding_isSurjective (n : ℕ) (V : Type*) [AddCommGroup V] :
    (addEncoding (n + 1) V).IsSurjective := by
  sorry

/-- Boolean masking on bits with `n + 1` shares is private against `n` probes. -/
theorem boolEncoding_isPrivate (n : ℕ) : (boolEncoding (n + 1)).IsPrivate n := by
  sorry

end Masking
