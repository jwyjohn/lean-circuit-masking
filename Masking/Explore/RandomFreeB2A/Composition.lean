/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2A.Word

/-!
# First-order composition with a uniform output sharing

A conversion without randomness is not non-interfering (see
`Masking.Explore.RandomFreeB2A.NonInterference`). Thus the composition theorems of the library do
not apply to it. This file gives a different condition that is sufficient at the first order:
the output sharing is a uniform sharing of the output secret.

This is the usual argument for threshold implementations. The theorem is for one probe and for a
sequential composition only.

## Main definitions

* `Masking.RandomFreeB2A.HasUniformOutput G encIn encOut f`: for each secret `s` and a uniform
  input sharing, the output is a uniform sharing of `f s`.

## Main statements

* `Masking.RandomFreeB2A.isProbingSecure_comp_of_uniformOutput`: if `G₁` has a uniform output and
  `G₁` and `G₂` are first-order probing secure, then `G₂.comp G₁` is first-order probing secure.
* `Masking.RandomFreeB2A.wordB2A_hasUniformOutput`: the word-level conversion without randomness
  has a uniform output.
* `Masking.RandomFreeB2A.isProbingSecure_comp_wordB2A`: each first-order probing-secure gadget on
  arithmetic shares can follow the conversion.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

open Cslib.Circuits

variable {ι κ μ V R R₁ R₂ W W₁ W₂ : Type*} {nI nM nO : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype V] [DecidableEq V]
variable [Fintype R] [Fintype R₁] [Fintype R₂]

/-- For each secret `s` and a uniform input sharing, the output is a uniform sharing of `f s`. -/
def HasUniformOutput (G : Gadget ι κ nI nM V R₁ W₁) (encIn : Encoding nI V)
    (encOut : Encoding nM V) (f : (ι → V) → κ → V) : Prop :=
  ∀ s : ι → V,
    SameDist (fun p : ((i : ι) → encIn.Sharing (s i)) × R₁ => G.output (fun i => (p.1 i).1) p.2)
      (fun y : (l : κ) → encOut.Sharing (f s l) => fun l => (y l).1)

/-! ### Three facts about distributions -/

/-- Add randomness that the two observations do not use. -/
theorem sameDist_prod_right {A B Ω S : Type*} [Fintype A] [Fintype B] [Fintype S]
    [DecidableEq Ω] {f : A → Ω} {g : B → Ω} (h : SameDist f g) :
    SameDist (fun p : A × S => f p.1) (fun p : B × S => g p.1) := by
  intro v
  rw [count_fst, count_fst, Fintype.card_prod, Fintype.card_prod, Nat.mul_mul_mul_comm, h v,
    Nat.mul_mul_mul_comm]

/-- Move the random values of the second stage to the outside of the sample space. -/
theorem sameDist_assoc {A Ω : Type*} [Fintype A] [DecidableEq Ω] (F : A × R₁ → R₂ → Ω) :
    SameDist (fun p : A × (R₁ × R₂) => F (p.1, p.2.1) p.2.2)
      (fun p : (A × R₁) × R₂ => F p.1 p.2) :=
  sameDist_of_equiv (Equiv.prodAssoc A R₁ R₂).symm fun _ => rfl

omit [Fintype κ] [DecidableEq κ] in
/-- The distribution of one wire of a first-order probing-secure gadget. -/
theorem sameDist_wire {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V}
    (h : IsProbingSecure G enc 1) (w : W) (s s' : ι → V) :
    SameDist (fun p : ((i : ι) → enc.Sharing (s i)) × R => G.wire w (fun i => (p.1 i).1) p.2)
      (fun p : ((i : ι) → enc.Sharing (s' i)) × R => G.wire w (fun i => (p.1 i).1) p.2) :=
  (h {w} (Finset.card_singleton w).le s s').comp fun y => y ⟨w, Finset.mem_singleton_self w⟩

/-! ### The composition theorem -/

section Comp

variable {G₁ : Gadget ι κ nI nM V R₁ W₁} {G₂ : Gadget κ μ nM nO V R₂ W₂} {encIn : Encoding nI V}
  {encMid : Encoding nM V} {f : (ι → V) → κ → V}

/-- A wire of the second gadget has the same distribution for the output of the first gadget and
for a uniform sharing. -/
theorem sameDist_second (hu : HasUniformOutput G₁ encIn encMid f)
    [∀ a, Nonempty (encIn.Sharing a)] [Nonempty R₁] [Nonempty R₂] (w : W₂) (s : ι → V) :
    SameDist (fun p : ((i : ι) → encIn.Sharing (s i)) × (R₁ × R₂) =>
        G₂.wire w (G₁.output (fun i => (p.1 i).1) p.2.1) p.2.2)
      (fun p : ((l : κ) → encMid.Sharing (f s l)) × R₂ =>
        G₂.wire w (fun l => (p.1 l).1) p.2) :=
  (sameDist_assoc fun (p : ((i : ι) → encIn.Sharing (s i)) × R₁) r =>
    G₂.wire w (G₁.output (fun i => (p.1 i).1) p.2) r).trans ((hu s).bind (G₂.wire w))

/-- **First-order composition with a uniform output sharing.**
The condition that each secret has a sharing keeps the sample spaces non-empty. -/
theorem isProbingSecure_comp_of_uniformOutput (hu : HasUniformOutput G₁ encIn encMid f)
    [∀ a, Nonempty (encIn.Sharing a)] [∀ a, Nonempty (encMid.Sharing a)] [Nonempty R₁]
    [Nonempty R₂] (h₁ : IsProbingSecure G₁ encIn 1) (h₂ : IsProbingSecure G₂ encMid 1) :
    IsProbingSecure (G₂.comp G₁) encIn 1 := by
  apply isProbingSecure_one_of_wire
  intro w s s'
  cases w with
  | inl w =>
    have e (a : ι → V) := sameDist_assoc (R₁ := R₁) (R₂ := R₂)
      fun (p : ((i : ι) → encIn.Sharing (a i)) × R₁) _ => G₁.wire w (fun i => (p.1 i).1) p.2
    exact (e s).trans ((sameDist_prod_right (sameDist_wire h₁ w s s')).trans (e s').symm)
  | inr w =>
    exact (sameDist_second hu w s).trans
      ((sameDist_wire h₂ w (f s) (f s')).trans (sameDist_second hu w s').symm)

end Comp

/-! ### The conversion without randomness -/

section Conversion

variable {k : ℕ}

/-- The arithmetic sharings of `s`, with the second share `a ⊕ s`. -/
def arithSamples (s : Fin 1 → BitVec k) :
    BitVec k ≃ ((l : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (s l)) where
  toFun a := fun l => ⟨![s l - (a ^^^ s l), a ^^^ s l], by
    simp [addEncoding, Fin.sum_univ_two]⟩
  invFun y := (y 0).1 1 ^^^ s 0
  left_inv a := by simp [BitVec.xor_assoc]
  right_inv y := by
    funext l
    obtain rfl : l = 0 := Subsingleton.elim _ _
    have h : (y 0).1 0 + (y 0).1 1 = s 0 := (Fin.sum_univ_two _).symm.trans (y 0).2
    have e : (y 0).1 1 ^^^ s 0 ^^^ s 0 = (y 0).1 1 := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    apply Subtype.ext
    funext j
    match j with
    | 0 =>
      exact (congrArg (s 0 - ·) e).trans
        ((congrArg (· - (y 0).1 1) h.symm).trans (BitVec.add_sub_cancel _ _))
    | 1 => exact e

/-- The word-level conversion without randomness has a uniform output: for a uniform Boolean
sharing of `s`, the pair `(A, r)` is a uniform arithmetic sharing of `s`. -/
theorem wordB2A_hasUniformOutput (k : ℕ) :
    HasUniformOutput ((wordB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro s
  apply sameDist_of_equiv ((wordSamples s).symm.trans (arithSamples s))
  intro p
  obtain ⟨a, rfl⟩ := (wordSamples s).surjective p
  funext l
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rw [wordB2A_output, Equiv.trans_apply, Equiv.symm_apply_apply]
  change ![s 0 - (a ^^^ s 0), a ^^^ s 0] = ![(a ^^^ (a ^^^ s 0)) - (a ^^^ s 0), a ^^^ s 0]
  rw [xor_xor_cancel_left]

/-- **The conversion without randomness is composable at the first order.** Each first-order
probing-secure gadget on arithmetic shares can follow it. -/
theorem isProbingSecure_comp_wordB2A (k : ℕ) [Nonempty R₂]
    {G : Gadget (Fin 1) μ 2 nO (BitVec k) R₂ W₂}
    (h : IsProbingSecure G (addEncoding 2 (BitVec k)) 1) :
    IsProbingSecure (G.comp ((wordB2A k).toGadget (wordInterp k))) (xorEncoding 2 k) 1 :=
  have (a : BitVec k) : Nonempty ((xorEncoding 2 k).Sharing a) :=
    let ⟨x, hx⟩ := xorEncoding_isSurjective 1 k a
    ⟨⟨x, hx⟩⟩
  have (a : BitVec k) : Nonempty ((addEncoding 2 (BitVec k)).Sharing a) :=
    let ⟨x, hx⟩ := addEncoding_isSurjective 1 (BitVec k) a
    ⟨⟨x, hx⟩⟩
  isProbingSecure_comp_of_uniformOutput (wordB2A_hasUniformOutput k) (wordB2A_isProbingSecure k) h

end Conversion

end Masking.RandomFreeB2A
