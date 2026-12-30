/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.SparseA2B

/-!
# Optimal splits for the direct tree

A split may depend on its location in the tree. The children must be
nonempty. A unit increase of the marginal cost pays for the possible
saving of one gate when a leaf moves to the left child.
-/

@[expose] public section

namespace Masking.PINIConv.Split

open Rec

/-- Total cost of an ordered split tree with charge `g left right` per internal node. -/
inductive Attains (g : ℕ → ℕ → ℕ) : ℕ → ℕ → Prop where
  /-- Zero and one share require no merge. -/
  | leaf {n : ℕ} (h : n < 2) : Attains g n 0
  /-- Both positive subtrees use the same charge function. -/
  | node {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
      (left : Attains g a x) (right : Attains g b y) :
      Attains g (a+b) (x+y+g a b)

variable {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

/-- Conditions at a balanced node and the allowance for an asymmetric merge. -/
structure Charge (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : Prop where
  /-- Put the larger child on the left. -/
  balanced : ∀ n, 2 ≤ n → g (n-n/2) (n/2) = f n
  /-- Any saving is bounded by the excess size of the larger child. -/
  allowance : ∀ a b, 0 < a → 0 < b →
    f (a+b) + (a+b-(a+b)/2) ≤ g a b + max a b
  /-- The first merge is cheaper than a merge on three shares. -/
  start : f 2 + 1 ≤ f 3
  /-- The discrete slopes grow by at least one per additional share. -/
  slope : ∀ i, 2 ≤ i → f (i+1) + f (i+1) + 1 ≤ f i + f (i+2)

private theorem curvature (h : Charge g f) (i : ℕ) (hi : 1 ≤ i) :
    treeSum f (i+1) + treeSum f (i+1) + 1 ≤ treeSum f i + treeSum f (i+2) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hs : i = 1
    · subst i
      have e := treeSum_split f (by decide : 2 ≤ 2)
      have d := treeSum_split f (by decide : 2 ≤ 3)
      norm_num [treeSum_leaf f (by decide : 1 < 2)] at e d ⊢
      have := h.start
      omega
    rw [treeSum_split f (by omega : 2 ≤ i+1), treeSum_split f (by omega : 2 ≤ i),
      treeSum_split f (by omega : 2 ≤ i+2)]
    have hm := h.slope i (by omega)
    by_cases he : i % 2 = 0
    · rw [show i-i/2 = i/2 by omega, show (i+1)/2 = i/2 by omega,
        show i+1-i/2 = i/2+1 by omega, show (i+2)/2 = i/2+1 by omega,
        show i+2-(i/2+1) = i/2+1 by omega]
      omega
    have := ih (i/2) (by omega) (by omega)
    rw [show i-i/2 = i/2+1 by omega, show (i+1)/2 = i/2+1 by omega,
      show i+1-(i/2+1) = i/2+1 by omega, show (i+2)/2 = i/2+1 by omega,
      show i+2-(i/2+1) = i/2+2 by omega]
    omega

private theorem step (h : Charge g f) (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    treeSum f (a+1) + treeSum f b + 1 ≤ treeSum f a + treeSum f (b+1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    change treeSum f (a+1) + treeSum f (b+1) + 1 ≤ treeSum f a + treeSum f (b+2)
    have := curvature h b (by omega)
    by_cases he : a = b
    · subst a
      omega
    have := ih (by omega)
    omega

private theorem middle (h : Charge g f) (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    treeSum f ((a+b)/2) + treeSum f (a+b-(a+b)/2) + b ≤
      treeSum f a + treeSum f b + (a+b-(a+b)/2) := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    by_cases he : a < b
    · have hm := ih (a+1) (by omega) (by omega)
      rw [show a+1+b = a+(b+1) by omega] at hm
      have := step h a b ha he
      omega
    rw [show (a+b.succ)/2 = a by omega, show a+b.succ-a = b.succ by omega]

private theorem least (h : Charge g f) {n c : ℕ} (hc : Attains g n c) : treeSum f n ≤ c := by
  induction hc with
  | leaf hi => rw [treeSum_leaf f hi]
  | @node a b x y ha hb _ _ left right =>
    have hs := h.allowance a b ha hb
    rw [treeSum_split f (by omega : 2 ≤ a+b)]
    rcases le_total a b with hab | hab
    · have := middle h a b ha hab
      omega
    have hm := middle h b a hb hab
    rw [Nat.add_comm b a] at hm
    omega

private theorem attained (h : Charge g f) (n : ℕ) : Attains g n (treeSum f n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · have H := Attains.node (by omega : 0 < n-n/2) (by omega : 0 < n/2)
        (ih (n-n/2) (by omega)) (ih (n/2) (by omega))
      rw [h.balanced n hn, Nat.sub_add_cancel (by omega : n/2 ≤ n),
        Nat.add_comm (treeSum f (n-n/2))] at H
      rw [treeSum_split f hn]
      exact H
    rw [treeSum_leaf f (by omega : n < 2)]
    exact .leaf (by omega)

/-- Midpoint splitting at every node minimizes the sum over all ordered trees. -/
theorem optimal (h : Charge g f) (n : ℕ) :
    IsLeast {c | Attains g n c} (treeSum f n) :=
  ⟨attained h n, fun _ hc => least h hc⟩

end Masking.PINIConv.Split
