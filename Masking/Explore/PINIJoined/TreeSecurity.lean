/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.TreeWidths

/-!
# Security orders of the conversion families

The direct A2B cases have an explicit range for their order test.
The interval mask circuit has an unconditional PINI and NI entry.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIConv PINIMixed

variable {n k t : ℕ}

/-- PINI and NI at the requested order. -/
def BothOrders (c : Rec.Circuit n k) (t : ℕ) : Prop :=
  IsPINI (c.toGadget (wordInterp k)) t ∧ IsNI (c.toGadget (wordInterp k)) t

/-- A table entry with an exact SNI test. -/
def OrderEntry (c : Rec.Circuit n k) (t : ℕ) (condition : Prop) : Prop :=
  BothOrders c t ∧ (IsSNI (c.toGadget (wordInterp k)) t ↔ condition)

private theorem both {c : Rec.Circuit n k}
    (h : IsPINI (c.toGadget (wordInterp k)) t) : BothOrders c t := ⟨h,h.isNI⟩

/-- At positive width every correct full-order SNI mask conversion
stops at the share count. Empty inputs admit every order. -/
theorem mask_orders {c : Rec.Circuit n k}
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) fun s => s)
    (hs : IsSNI (c.toGadget (wordInterp k)) (n-1)) (t : ℕ) :
    OrderEntry c t (n = 0 ∨ k = 0 ∨ t < n) := by
  refine ⟨both (hs.isPINI_each_order t),?_⟩
  by_cases h : n = 0 ∨ k = 0
  · refine iff_of_true ?_ (by tauto)
    intro P O _
    refine ⟨fun _ => ∅,fun _ => Nat.zero_le _,simulatable_of_pointwise ?_⟩
    intro x y _ _
    suffices x = y by rw [this]
    funext i j
    rcases h with rfl|rfl
    · exact j.elim0
    exact BitVec.eq_of_getLsbD_eq fun _ hi => (Nat.not_lt_zero _ hi).elim
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by tauto)
  constructor
  · intro ht
    right; right
    apply ht.lt_of_implements hc (xorEncoding_isSurjective d k)
      (s := fun _ => 0) (s' := fun _ => 1) (k := 0)
    intro e
    have f : (0 : BitVec k).getLsbD 0 = (1 : BitVec k).getLsbD 0 :=
      congrArg (·.getLsbD 0) e
    simp at f
    omega
  intro ht
  exact hs.mono (by omega)

/-- Security orders of ten A2B and eight B2A circuits. The two full-order
direct tests have no parameter restriction. -/
theorem tree_security (n k t : ℕ) :
    (∀ c : Rec.Circuit n k, Price.StrongWithPair c ∨ c = balancedPairA2B n k →
      OrderEntry c t (n = 0 ∨ k = 0 ∨ t < n)) ∧
    (∀ c ∈ [piniRecA2B n k,sparseRecA2B n k], BothOrders c t ∧
      (IsSNI (c.toGadget (wordInterp k)) (n-1) ↔ n ≤ 2 ∨ k = 0) ∧
      (n ≤ 4 ∨ t ≤ 1 ∨ n-n/2 ≤ t →
        (IsSNI (c.toGadget (wordInterp k)) t ↔ n = 0 ∨ k = 0 ∨ (t < n ∧ t ≤ 1)))) ∧
    OrderEntry (pairRecA2B n k) t (n = 0 ∨ k = 0 ∨ t = 0) ∧
    (∀ c : Rec.Circuit n k, Price.DirectB c ∨ c = strongPairB2A n k →
      OrderEntry c t (n = 0 ∨ k = 0 ∨ t < n)) ∧
    BothOrders (pairRecB2A n k) t := by
  refine ⟨?_,?_,⟨both (pairRecA2B_isPINI n k t),pairRecA2B_isSNI_iff n k t⟩,
    ?_,both (pairRecB2A_isPINI n k t)⟩
  · rintro c (h|rfl)
    · have v := (Price.strongWithPair_family n k).valid h
      exact ⟨both (v.pini t),strong_orders_iff v.correct
        ((Price.strongWithPair_family n k).strong h) t⟩
    exact ⟨both (balancedPairA2B_isPINI n k t),
      strong_tree_orders n k t _ (by simp)⟩
  · intro c h
    have v := direct_orders n k t c h
    exact ⟨both v.1,v.2.2.1,fun e => direct_tree_orders n k t e c h⟩
  rintro c (h|rfl)
  · exact mask_orders ((Price.directB_family n k).valid h).correct
      ((Price.directB_family n k).strong h) t
  exact mask_orders (strongPairB2A_implements n k) (strongPairB2A_isSNI n k) t

end Masking.PINIJoined
