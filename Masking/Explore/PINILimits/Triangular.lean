/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.PrefixTape
public import Masking.Explore.PINILimits.Tight

/-!
# Exact randomness for gadgets that retain every prefix

Run the even-mask gadget on each prefix with its own tape. Pad each
sharing with zeros at the inactive positions. A permutation of the
product tape preserves all values at the requested indices together.
-/

@[expose] public section

namespace Masking.PINILimits.PrefixTape

variable {n k : ℕ}

/-- Prefix j needs j masks. -/
abbrev Tape (n k : ℕ) := (j : Fin (n+1)) → Fin j.val → EvenWord k

/-- A position in the prefix has the same index in the complete tuple. -/
def embed (j : Fin (n+1)) (u : Fin (j.val+1)) : Fin (n+1) := ⟨u.val,by omega⟩

/-- Add zero entries beyond the last position of a prefix. -/
def pad {V : Type} [Zero V] (j : Fin (n+1)) (v : Fin (j.val+1) → V)
    (i : Fin (n+1)) : V := if h : i.val ≤ j.val then v ⟨i.val,by omega⟩ else 0

private theorem sum_pad {V : Type} [AddCommMonoid V] (j : Fin (n+1)) (v : Fin (j.val+1) → V) :
    ∑ i, pad j v i = ∑ u, v u := by
  symm
  apply Fintype.sum_of_injective (embed j) (fun _ _ h => Fin.ext (congrArg (Fin.val (n := n+1)) h))
  · intro i hi
    unfold pad
    split
    · exact False.elim (hi ⟨⟨i.val,by omega⟩,Fin.ext rfl⟩)
    · rfl
  · intro u
    simp [pad,embed,Nat.le_of_lt_succ u.isLt]

/-- Inputs to the conversion on the prefix ending at j. -/
def restricted (j : Fin (n+1)) (x : Fin (n+1) → BitVec k)
    (_ : Fin 1) (u : Fin (j.val+1)) := x (embed j u)

/-- One row of the retained prefix table. -/
def sharing (j : Fin (n+1)) (x : Fin (n+1) → BitVec k) (r : Fin j.val → EvenWord k) :=
  pad j ((evenMaskA2B j.val k).output (restricted j x) r 0)

/-- The XOR of a row is the sum of the corresponding input prefix. -/
theorem sharing_correct (j : Fin (n+1)) (x : Fin (n+1) → BitVec k) (r : Fin j.val → EvenWord k) :
    xorSum (sharing j x r) = total x j := by
  have hp : xorSum (sharing j x r) =
      xorSum ((evenMaskA2B j.val k).output (restricted j x) r 0) := by
    rw [xorSum_eq_sum,xorSum_eq_sum]
    exact sum_pad (V := XorWord k) j _
  have ha : total x j = ∑ u, restricted j x 0 u := by
    rw [← sum_pad j (restricted j x 0)]
    apply Finset.sum_congr rfl
    intro i _
    unfold pad
    split <;> rfl
  exact hp.trans ((evenMaskA2B_implements _ _ (restricted j x) r 0).trans ha.symm)

private theorem permute (A : Finset (Fin (n+1))) (x y : Fin (n+1) → BitVec k)
    (hx : ∀ i ∈ A, x i = y i) (j : Fin (n+1)) :
    ∃ e : Equiv.Perm (Fin j.val → EvenWord k),
      ∀ r i, i ∈ A → sharing j y (e r) i = sharing j x r i := by
  let S := Finset.univ.filter fun u => embed j u ∈ A
  have hs : S.card ≤ j.val+1 := by simpa using Finset.card_le_univ S
  obtain ⟨e,he⟩ := (simulatable_outputs_of_isPINI (evenMaskA2B_isPINI j.val k _) S hs
    (restricted j x) (restricted j y) (fun _ i hi => hx _ (Finset.mem_filter.mp hi).2)).exists_equiv
  refine ⟨e,fun r i hi => ?_⟩
  unfold sharing pad
  split
  · let u : Fin (j.val+1) := ⟨i.val,by omega⟩
    have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    exact congrFun (he r) (0,⟨u,hu⟩)
  · rfl

/-- Every entry is a wire. The last row supplies the outputs. -/
def triangular (n k : ℕ) :
    Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) (Tape n k) (Fin (n+1) × Fin (n+1)) where
  wire p x r := sharing p.2 (x 0) (r p.2) p.1
  out _ i := (i,Fin.last n)

/-- The witness has the joint support property. -/
theorem triangular_stores (n k : ℕ) : StoresPrefixes (triangular n k) := by
  refine ⟨fun i j => (i,j),fun _ => rfl,?_,fun x r j => sharing_correct j x (r j)⟩
  intro i x y h r
  let S := Finset.univ.erase i
  choose e he using permute S x y (fun l hl => h l (Finset.mem_erase.mp hl).1)
  refine ⟨fun j => e j (r j),fun l hl => funext fun j => ?_⟩
  exact he j (r j) l (Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩)

/-- The gadget satisfies PINI at every order, including internal probes. -/
theorem triangular_isPINI (n k t : ℕ) : IsPINI (triangular n k) t := by
  intro P A _
  refine ⟨P.image Prod.fst,Finset.card_image_le,?_⟩
  intro x y h
  choose e he using permute (A ∪ P.image Prod.fst) (x 0) (y 0) (h 0)
  refine sameDist_of_equiv (Equiv.piCongrRight e) (fun r => funext fun w => ?_)
  apply he w.val.2 (r w.val.2) w.val.1
  rcases Finset.mem_union.mp w.property with hw | hw
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  obtain ⟨⟨l,i⟩,hi,hw⟩ := Finset.mem_image.mp hw
  rw [← hw]
  exact Finset.mem_union_left _ (Finset.mem_product.mp hi).2

/-- The product uses one even mask for each pair of input positions. -/
theorem tape_card (n k : ℕ) : Fintype.card (Tape n k) = (2 ^ (k-1)) ^ (n * (n+1) / 2) := by
  have sum : 2 * (∑ j : Fin (n+1), j.val) = n * (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last,Fin.val_castSucc,Nat.mul_add] at ih ⊢
      nlinarith
  unfold Tape
  rw [Fintype.card_pi]
  simp only [card_evenWords,Finset.prod_pow_eq_pow_sum]
  rw [show (∑ j : Fin (n+1), j.val) = n * (n+1) / 2 by omega]

/-- Exact minimum over full-order PINI gadgets that retain jointly
protected Boolean prefix sharings, with a finite nonempty tape. -/
theorem isLeast_card (n k : ℕ) :
    IsLeast {m : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
      (G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W),
      StoresPrefixes G ∧ IsPINI G n ∧ Fintype.card R = m} ((2 ^ (k-1)) ^ (n * (n+1) / 2)) := by
  refine ⟨⟨_,_,inferInstance,inferInstance,inferInstance,triangular n k,
    triangular_stores n k,triangular_isPINI n k n,tape_card n k⟩,?_⟩
  rintro _ ⟨R,W,_,_,_,G,⟨_,_,hm,hc⟩,_,rfl⟩
  exact card _ hm hc

end Masking.PINILimits.PrefixTape
