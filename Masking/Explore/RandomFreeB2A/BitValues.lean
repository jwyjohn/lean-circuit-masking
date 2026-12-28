/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2A.Model
public import Masking.Gadgets.Goubin

/-!
# The values of the bit-level conversion and the mask lemma

This file has no circuit. It gives the functions that the wires of the circuit
`Masking.RandomFreeB2A.bitB2A` compute, and the lemma that shows that a wire is safe.

## Main definitions

* `Masking.RandomFreeB2A.arithBit`: for `i < k`, bit `i` of the arithmetic share `A = (x ⊕ r) - r`.
* `Masking.RandomFreeB2A.SafeBit`: the distribution of a value does not depend on the secret.

## Main statements

* `Masking.RandomFreeB2A.arithBit_succ`: the recursion of the circuit.
* `Masking.RandomFreeB2A.packBits_arithBit`: the bits `A_i` with `i < k` are the bits of Goubin's
  function.
* `Masking.RandomFreeB2A.safeBit_of_mask`: the mask lemma.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

variable {k : ℕ}

/-! ### The values -/

/-- Bit `i` of the share `j`. The value is `false` if `i` is out of range. -/
def shareBit (x : Fin k → Fin 2 → Bool) (j : Fin 2) (i : ℕ) : Bool :=
  if h : i < k then x ⟨i, h⟩ j else false

/-- The borrow into the position `i`. It uses the positions below `i` only. -/
def borrowBit (x : Fin k → Fin 2 → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => if shareBit x 0 i then shareBit x 1 i else borrowBit x i

/-- For `i < k`, this is bit `i` of the arithmetic share `A` (`packBits_arithBit`).

For `i ≥ k` the value is not a bit of the word `A`: the recursion continues with the borrow out of the
word. For example, `k = 1` and `x = r = 1` give the value `true` for `i = 1`. -/
def arithBit (x : Fin k → Fin 2 → Bool) (i : ℕ) : Bool := shareBit x 0 i ^^ borrowBit x i

theorem shareBit_eq (x : Fin k → Fin 2 → Bool) (j : Fin 2) (i : ℕ) :
    shareBit x j i = (packShares x j).getLsbD i := by
  by_cases h : i < k
  · rw [packShares, getLsbD_packBits _ i h, shareBit, dite_eq_left h]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h), shareBit, dite_eq_right h]

/-- The recursion of the circuit. The selector is the bit `x_i` of the first Boolean share. It selects
`x_(i+1) ⊕ r_i` if it is 1, and `x_(i+1) ⊕ A_i` if it is 0. The arithmetic bit `A_i` is not the
selector: for `i > 0` it can be different from `x_i`. -/
theorem arithBit_succ (x : Fin k → Fin 2 → Bool) (i : ℕ) :
    arithBit x (i + 1) = ((shareBit x 0 i && (shareBit x 0 (i + 1) ^^ shareBit x 1 i)) ^^
      (!shareBit x 0 i && (shareBit x 0 (i + 1) ^^ arithBit x i))) := by
  simp only [arithBit, borrowBit]
  cases shareBit x 0 i <;> simp

theorem borrowBit_eq (x : Fin k → Fin 2 → Bool) (i : ℕ) :
    borrowBit x i = borrow (packShares x 0 ^^^ packShares x 1) (packShares x 1) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [borrowBit, borrow_xor_self_succ, shareBit_eq, shareBit_eq, ih]

/-- The bits `A_i` with `i < k` are the bits of Goubin's function. -/
theorem packBits_arithBit (x : Fin k → Fin 2 → Bool) :
    packBits (fun i : Fin k => arithBit x i) = goubinPhi (packShares x 0) (packShares x 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_packBits _ i hi, getLsbD_goubinPhi _ _ i hi, arithBit, shareBit_eq, borrowBit_eq]

theorem shareBit_congr {x y : Fin k → Fin 2 → Bool} (l : Fin 2) (i : ℕ)
    (h : ∀ j : Fin k, j.val = i → x j = y j) : shareBit x l i = shareBit y l i := by
  unfold shareBit
  split
  · rw [h _ rfl]
  · rfl

/-- `borrowBit x i` does not use the positions from `i`. -/
theorem borrowBit_congr {x y : Fin k → Fin 2 → Bool} (i : ℕ)
    (h : ∀ j : Fin k, j.val < i → x j = y j) : borrowBit x i = borrowBit y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e (l : Fin 2) : shareBit x l i = shareBit y l i :=
      shareBit_congr l i fun j hj => h j (hj ▸ Nat.lt_succ_self _)
    rw [borrowBit, borrowBit, e, e, ih fun j hj => h j (Nat.lt_succ_of_lt hj)]

/-! ### Safe values -/

theorem second_share : ∀ {a b s : Bool}, (a ^^ (b ^^ false)) = s → (a ^^ s) = b := by decide

/-- The sharing of the secret bits `s` with the first share `x`. -/
def bitSharing (s x : Fin k → Bool) (i : Fin k) : Fin 2 → Bool := ![x i, x i ^^ s i]

/-- The distribution of the value `F` does not depend on the secret. The first share is
uniform. -/
def SafeBit (F : (Fin k → Fin 2 → Bool) → Bool) : Prop :=
  ∀ s s' : Fin k → Bool,
    SameDist (fun x => F (bitSharing s x)) (fun x => F (bitSharing s' x))

/-- A value is safe if it is one fixed function `g` of an injective function of the first
share. The injective function can depend on the secret. -/
theorem safeBit_of_injective {F : (Fin k → Fin 2 → Bool) → Bool}
    (T : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (hT : ∀ s, Function.Injective (T s)) (g : (Fin k → Bool) → Bool)
    (h : ∀ s x, F (bitSharing s x) = g (T s x)) : SafeBit F := by
  have hs (s : Fin k → Bool) : SameDist (fun x => F (bitSharing s x)) g :=
    sameDist_of_equiv (Equiv.ofBijective _ (hT s).bijective_of_finite) fun x => (h s x).symm
  exact fun s s' => (hs s).trans (hs s').symm

/-- **The mask lemma.** The bit `x_j` is a mask for the value `h`, which does not use the
position `j`. A function `g` of the masked value and of the other bits of the first share is
safe. -/
theorem safeBit_of_mask {F : (Fin k → Fin 2 → Bool) → Bool} (j : Fin k)
    (h : (Fin k → Fin 2 → Bool) → Bool)
    (hh : ∀ x y, (∀ i, i ≠ j → x i = y i) → h x = h y)
    (g : (Fin k → Bool) → Bool → Bool)
    (hg : ∀ x y c, (∀ i, i ≠ j → x i = y i) → g x c = g y c)
    (e : ∀ x, F x = g (fun i => x i 0) (x j 0 ^^ h x)) : SafeBit F := by
  apply safeBit_of_injective (fun s x => Function.update x j (x j ^^ h (bitSharing s x)))
    _ (fun y => g y (y j))
  · intro s x
    rw [e]
    simp only [Function.update_self]
    exact hg _ _ _ fun i hi => (Function.update_of_ne hi _ _).symm
  · intro s x y hxy
    have other (i : Fin k) (hi : i ≠ j) : x i = y i := by
      have := congrFun hxy i
      simpa [Function.update_of_ne hi] using this
    have he : h (bitSharing s x) = h (bitSharing s y) :=
      hh _ _ fun i hi => by simp only [bitSharing, other i hi]
    funext i
    by_cases hi : i = j
    · subst i
      have := congrFun hxy j
      simp only [Function.update_self, he] at this
      exact Bool.xor_left_inj.mp this
    · exact other i hi

/-- The mask lemma for the step `i`: the mask is `x_(i+1)`. -/
theorem safeBit_of_next (i : ℕ) (hi : i + 1 < k) {F : (Fin k → Fin 2 → Bool) → Bool}
    (h : (Fin k → Fin 2 → Bool) → Bool)
    (hh : ∀ x y, (∀ j : Fin k, j.val ≤ i → x j = y j) → h x = h y) (g : Bool → Bool → Bool)
    (e : ∀ x, F x = g (shareBit x 0 i) (shareBit x 0 (i + 1) ^^ h x)) : SafeBit F := by
  apply safeBit_of_mask ⟨i + 1, hi⟩ h _ (fun x c => g (x ⟨i, Nat.lt_of_succ_lt hi⟩) c)
  · intro x y c hxy
    rw [hxy _ (by simp [Fin.ext_iff])]
  · intro x
    rw [e]
    simp [shareBit, hi, Nat.lt_of_succ_lt hi]
  · intro x y hxy
    exact hh x y fun j hj => hxy j fun e => by simp [e] at hj

/-- Each share bit is safe. -/
theorem safeBit_share (i : ℕ) (hi : i < k) (j : Fin 2) :
    SafeBit fun x : Fin k → Fin 2 → Bool => shareBit x j i := by
  match j with
  | 0 =>
    apply safeBit_of_mask ⟨i, hi⟩ (fun _ => false) (fun _ _ _ => rfl) (fun _ c => c)
      (fun _ _ _ _ => rfl)
    intro x
    simp [shareBit, hi]
  | 1 =>
    apply safeBit_of_injective (fun s x i => x i ^^ s i) _ (fun y => y ⟨i, hi⟩)
    · intro s x
      simp [shareBit, hi, bitSharing]
    · exact fun s x y hxy => funext fun i => Bool.xor_left_inj.mp (congrFun hxy i)

/-- One sample space for the sharings of all secrets: the first share. -/
def bitSamples (s : Fin k → Bool) :
    (Fin k → Bool) ≃ (((i : Fin k) → (boolEncoding 2).Sharing (s i)) × (Fin 0 → Bool)) where
  toFun x := (fun i => ⟨bitSharing s x i, by simp [boolEncoding, bitSharing]⟩, Fin.elim0)
  invFun p i := (p.1 i).1 0
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (Subsingleton.elim _ _)
    funext j
    match j with
    | 0 => rfl
    | 1 => exact second_share (p.1 i).2

end Masking.RandomFreeB2A
