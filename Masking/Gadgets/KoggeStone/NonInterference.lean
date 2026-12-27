/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Notions

/-!
# Conversions with a fixed output are not non-interfering

Many first-order conversions from arithmetic masking to Boolean masking keep the second share `r`.
Then the first output share is `(A + r) ⊕ r`. For two or more bits this value depends on the two
input shares, and the random values have no effect on it. Thus the conversion is not
non-interfering.

The result is about each gadget with this shape:

* one input and one output, with two shares each;
* the first output share is `(A + r) ⊕ r` for each input and for each random value;
* the type of the random values is finite and not empty;
* the words have two or more bits.

It does not use the circuit. The type of the random values must not be empty: for an empty type the
condition on the output is empty, and the simulation of each observation is trivial. For one bit the
output share is `A`, and it uses one input share only.
-/

@[expose] public section

namespace Masking

/-- A gadget with one input, one output, and two shares each, whose first output share is
`(A + r) ⊕ r`, is not non-interfering at the order one. The statement needs two or more bits and a
finite type of random values that is not empty. -/
theorem not_isNI_one_of_a2b_output {k : ℕ} {R W : Type*} [Fintype R] [Nonempty R]
    (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W) (hk : 2 ≤ k)
    (hout : ∀ x r, G.output x r 0 0 = (x 0 0 + x 0 1) ^^^ x 0 1) : ¬ IsNI G 1 := by
  intro h
  obtain ⟨S, hS, hsim⟩ := h {G.out 0 0} (by simp)
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have eq (x x' : Fin 1 → Fin 2 → BitVec k) (hx : AgreeOn S x x') :
      (x 0 0 + x 0 1) ^^^ x 0 1 = (x' 0 0 + x' 0 1) ^^^ x' 0 1 := by
    obtain ⟨e, he⟩ := (hsim x x' hx).exists_equiv
    have hw := congrFun (he r₀) ⟨G.out 0 0, Finset.mem_singleton_self _⟩
    exact (hout x r₀).symm.trans (hw.symm.trans (hout x' (e r₀)))
  have hp : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have agree (j : Fin 2) (hj : j ∉ S 0) (x x' : Fin 1 → Fin 2 → BitVec k)
      (hx : ∀ i, i ≠ j → x 0 i = x' 0 i) : AgreeOn S x x' := by
    intro i l hl
    rw [Subsingleton.elim i 0] at hl ⊢
    exact hx l fun e => hj (e ▸ hl)
  have hc : (S 0).card ≤ 1 := by simpa using hS 0
  by_cases h0 : (0 : Fin 2) ∈ S 0
  · have h1 : (1 : Fin 2) ∉ S 0 := fun h1 =>
      absurd (Finset.card_le_one.mp hc 0 h0 1 h1) (by decide)
    have e := eq (fun _ => ![1, 0]) (fun _ => ![1, 1])
      (agree 1 h1 _ _ fun i hi => by rw [show i = 0 by omega]; rfl)
    have e : (1 : BitVec k) = (1 + 1) ^^^ 1 := by simpa using e
    have e : (1 : BitVec k) + 1 = 0 := by
      have := congrArg (· ^^^ (1 : BitVec k)) e
      simpa [BitVec.xor_assoc] using this.symm
    have e := congrArg BitVec.toNat e
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega),
      Nat.mod_eq_of_lt (show 2 < 2 ^ k by omega)] at e
  · have e := eq (fun _ => ![1, 0]) (fun _ => ![0, 0])
      (agree 0 h0 _ _ fun i hi => by rw [show i = 1 by omega]; rfl)
    have e : (1 : BitVec k) = 0 := by simpa using e
    have e := congrArg BitVec.toNat e
    simp [Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega)] at e

end Masking
