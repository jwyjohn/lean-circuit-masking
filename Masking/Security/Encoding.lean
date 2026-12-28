/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Foundations.Count
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.ZMod.Basic

/-!
# Encodings (sharings)

An encoding gives the secret value of a tuple of `n` shares.
At zero shares only the value of the empty tuple is reachable. For XOR and addition
this value is the neutral element. The sum decoder accepts a commutative monoid.
Its privacy theorem uses a finite additive commutative group.

## Main definitions

* `Masking.Encoding n V`: an encoding with `n` shares in `V`.
* `Masking.xorEncoding n k`: Boolean masking on `k`-bit words. The secret is the XOR of the
  shares.
* `Masking.addEncoding n V`: arithmetic masking. The secret is the sum of the shares.
  For `V = BitVec k` this is the sum modulo `2 ^ k`. For `V = ZMod q` with positive `q`
  it is the sum modulo `q`. The type `ZMod 0` models the integers.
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

/-- The fibre of the decoder at `s`. Every finite nonempty fibre admits uniform sampling
without a group operation. Uniformity of individual shares is a separate property. -/
abbrev Sharing (enc : Encoding n V) (s : V) : Type _ :=
  {x : Fin n → V // enc.decode x = s}

/-- Each secret has a sharing. -/
def IsSurjective (enc : Encoding n V) : Prop :=
  ∀ s, ∃ x, enc.decode x = s

/-- Compare the projections onto at most `t` shares across decoder fibres.
For a surjective decoder this says their joint law under uniform sampling is independent
of the secret. Comparisons involving an empty fibre hold automatically.
Surjectivity and equal fibre sizes are separate conditions. -/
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
  exact fun T hT => h T (hT.trans ht)

/-- Change one unobserved share to obtain a bijection between the two sharing spaces. -/
theorem isPrivate_of_shift [Fintype V] [DecidableEq V] (enc : Encoding (n + 1) V)
    (shift : V → V → V → V)
    (cancel : ∀ s s' a, shift s' s (shift s s' a) = a)
    (decode : ∀ s s' (x : enc.Sharing s) (i : Fin (n + 1)),
      enc.decode (fun j => if j = i then shift s s' (x.1 j) else x.1 j) = s') :
    enc.IsPrivate n := by
  intro T hT s s'
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show T.card < (Finset.univ : Finset (Fin (n + 1))).card by simpa using hT)
  let f (a b : V) (x : enc.Sharing a) : enc.Sharing b :=
    ⟨fun j => if j = i then shift a b (x.1 j) else x.1 j, decode a b x i⟩
  have inv (a b : V) (x : enc.Sharing a) : f b a (f a b x) = x := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i <;> simp [f, hj, cancel]
  let e : enc.Sharing s ≃ enc.Sharing s' := ⟨f s s', f s' s, inv s s', inv s' s⟩
  have he : (fun x : enc.Sharing s' => T.restrict x.1) ∘ e =
      (fun x : enc.Sharing s => T.restrict x.1) := by
    funext x j
    exact ite_eq_right (show j.val ≠ i from fun h => hi (h ▸ j.property))
  rw [← he]
  exact sameDist_comp_equiv e _

end Encoding

/-! ### The XOR of a tuple -/

@[simp]
theorem xorSum_zero {k : ℕ} (x : Fin 0 → BitVec k) : xorSum x = 0 := by
  rfl

theorem xorSum_succ {n k : ℕ} (x : Fin (n + 1) → BitVec k) :
    xorSum x = x 0 ^^^ xorSum (fun j : Fin n => x j.succ) := by
  simp [xorSum, List.ofFn_succ]

theorem xorSum_castSucc {n k : ℕ} (x : Fin (n + 1) → BitVec k) :
    xorSum x = xorSum (fun j : Fin n => x j.castSucc) ^^^ x (Fin.last n) := by
  unfold xorSum
  rw [List.ofFn_succ', List.concat_eq_append, List.foldr_append]
  induction List.ofFn (fun j : Fin n => x j.castSucc) with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, ih, List.foldr_cons, BitVec.xor_assoc]

/-- The XOR of a share-wise XOR is the XOR of the two XOR sums. -/
theorem xorSum_xor {n k : ℕ} (x y : Fin n → BitVec k) :
    xorSum (fun j => x j ^^^ y j) = xorSum x ^^^ xorSum y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [xorSum_succ, xorSum_succ x, xorSum_succ y, ih (fun j => x j.succ) (fun j => y j.succ)]
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc (y 0), BitVec.xor_comm (y 0),
      BitVec.xor_assoc, BitVec.xor_assoc]

/-- The XOR sum does not depend on the sequence of the shares. -/
theorem xorSum_comp_equiv {n k : ℕ} (x : Fin n → BitVec k) (e : Fin n ≃ Fin n) :
    xorSum (x ∘ e) = xorSum x := by
  let : LeftCommutative (α := BitVec k) (· ^^^ ·) :=
    ⟨fun a b c => by rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]⟩
  exact (Equiv.Perm.ofFn_comp_perm e x).foldr_eq 0

theorem xorSum_two {k : ℕ} (x : Fin 2 → BitVec k) : xorSum x = x 0 ^^^ x 1 := by
  rw [xorSum_succ, xorSum_succ, xorSum_zero]
  simp

/-! ### Privacy of the standard encodings -/

/-- The last shares determine the first share once the secret is fixed. -/
def xorSharingEquiv (n k : ℕ) (s : BitVec k) :
    (xorEncoding (n + 1) k).Sharing s ≃ (Fin n → BitVec k) where
  toFun x := fun j => x.val j.succ
  invFun y :=
    ⟨Fin.cons (s ^^^ xorSum y) y, by
      change xorSum _ = s
      rw [xorSum_succ]
      simp [BitVec.xor_assoc]⟩
  left_inv x := by
    apply Subtype.ext
    have h : xorSum x.val = s := x.property
    rw [xorSum_succ] at h
    have hx : s ^^^ xorSum (fun j : Fin n => x.val j.succ) = x.val 0 := by
      simpa [BitVec.xor_assoc] using
        congrArg (· ^^^ xorSum (fun j : Fin n => x.val j.succ)) h.symm
    exact (congrArg (fun a => Fin.cons a (Fin.tail x.val)) hx).trans (Fin.cons_self_tail _)
  right_inv y := by funext j; simp

/-- The number of Boolean sharings of each secret is `(2 ^ k) ^ n`. -/
theorem card_sharing_xorEncoding (n k : ℕ) (s : BitVec k) :
    Fintype.card ((xorEncoding (n + 1) k).Sharing s) = (2 ^ k) ^ n := by
  rw [Fintype.card_congr (xorSharingEquiv n k s), Fintype.card_fun,
    Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin, Fintype.card_fin]

theorem xorEncoding_isSurjective (n k : ℕ) : (xorEncoding (n + 1) k).IsSurjective := by
  intro s
  let x := (xorSharingEquiv n k s).symm (fun _ => 0)
  exact ⟨x.val, x.property⟩

private theorem foldr_shift {V : Type*} (op : V → V → V) (z : V)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (comm : ∀ a b, op a b = op b a)
    {n : ℕ} (x : Fin n → V) (i : Fin n) (d : V) :
    (List.ofFn (fun j => if j = i then op (x j) d else x j)).foldr op z =
      op ((List.ofFn x).foldr op z) d := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons]
    cases i using Fin.cases with
    | zero => simp [assoc, comm d]
    | succ i => simp [(Fin.succ_ne_zero i).symm, ih (fun j => x j.succ) i, assoc]

/-- Boolean masking with `n + 1` shares is private against `n` probes. -/
theorem xorEncoding_isPrivate (n k : ℕ) : (xorEncoding (n + 1) k).IsPrivate n := by
  apply Encoding.isPrivate_of_shift _ (fun s s' a => a ^^^ (s ^^^ s'))
  · intro s s' a
    rw [BitVec.xor_comm s' s, BitVec.xor_assoc]
    simp
  · intro s s' x i
    have hx : xorSum x.1 = s := x.2
    change xorSum _ = s'
    unfold xorSum at hx ⊢
    rw [foldr_shift _ _ BitVec.xor_assoc BitVec.xor_comm, hx, ← BitVec.xor_assoc]
    simp

/-- At positive width, observing all `n + 1` shares violates Boolean masking privacy. -/
theorem xorEncoding_not_isPrivate (n k : ℕ) (hk : 0 < k) :
    ¬ (xorEncoding (n + 1) k).IsPrivate (n + 1) := by
  intro hp
  have h := (hp Finset.univ (by simp) 0 1).comp
    (fun f => xorSum (fun j => f ⟨j, Finset.mem_univ _⟩))
  let enc := xorEncoding (n + 1) k
  have he (s : BitVec k) : (fun x : enc.Sharing s => xorSum x.1) = fun _ => s :=
    funext fun x => x.2
  change SameDist (fun x : enc.Sharing 0 => xorSum x.1) (fun x : enc.Sharing 1 => xorSum x.1) at h
  rw [he, he] at h
  specialize h 0
  simp [count_const, enc, card_sharing_xorEncoding, hk.ne'] at h

/-- Arithmetic masking in a finite additive commutative group with `n + 1` shares is private against `n`
probes. -/
theorem addEncoding_isPrivate (n : ℕ) (V : Type*) [AddCommGroup V] [Fintype V] [DecidableEq V] :
    (addEncoding (n + 1) V).IsPrivate n := by
  apply Encoding.isPrivate_of_shift _ (fun s s' a => a + (s' - s))
  · intro s s' a
    rw [add_assoc, sub_add_sub_cancel]
    simp
  · intro s s' x i
    have hx : ∑ j, x.1 j = s := x.2
    change (∑ j, if j = i then x.1 j + (s' - s) else x.1 j) = s'
    simp_rw [show ∀ j, (if j = i then x.1 j + (s' - s) else x.1 j) =
      x.1 j + if j = i then s' - s else 0 from fun j => by split <;> simp]
    simp [Finset.sum_add_distrib, hx, add_comm s]

theorem addEncoding_isSurjective (n : ℕ) (V : Type*) [AddCommGroup V] :
    (addEncoding (n + 1) V).IsSurjective := by
  exact fun s => ⟨fun j => if j = 0 then s else 0, by simp [addEncoding]⟩

/-- Boolean masking on bits with `n + 1` shares is private against `n` probes. -/
theorem boolEncoding_isPrivate (n : ℕ) : (boolEncoding (n + 1)).IsPrivate n := by
  apply Encoding.isPrivate_of_shift _ (fun s s' a => a ^^ (s ^^ s'))
  · decide
  · intro s s' x i
    have hx : (List.ofFn x.1).foldr xor false = s := x.2
    simp only [boolEncoding]
    rw [foldr_shift _ _ Bool.xor_assoc Bool.xor_comm, hx, ← Bool.xor_assoc]
    simp

end Masking
