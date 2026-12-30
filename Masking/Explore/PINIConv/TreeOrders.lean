/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.StrongCosts
public import Masking.Explore.PINIConv.PairParity
public import Masking.Explore.PINIConv.FoldStrong
public import Masking.Security.Folklore.Order

/-!
# Exact strong orders of the conversion trees

The output count bounds the order of any correct conversion at
positive width and positive share count. The direct trees have the
additional bound from the right subtree.
-/

@[expose] public section

namespace Masking.PINIConv

variable {n k t : ℕ} {c : Rec.Circuit n k}

private theorem trivial_order (c : Rec.Circuit n k) (h : n = 0 ∨ k = 0) :
    IsSNI (c.toGadget (wordInterp k)) t := by
  intro P O _
  refine ⟨fun _ => ∅,fun _ => Nat.zero_le _,simulatable_of_pointwise ?_⟩
  intro x y _ _
  suffices x = y by rw [this]
  funext i j
  rcases h with rfl | rfl
  · exact j.elim0
  exact BitVec.eq_of_getLsbD_eq fun _ hi => (Nat.not_lt_zero _ hi).elim

private theorem limit (correct : Implements (c.toGadget (wordInterp k))
    (addEncoding n (BitVec k)) (xorEncoding n k) fun x => x)
    (h : IsSNI (c.toGadget (wordInterp k)) t) (hn : n ≠ 0) (hk : k ≠ 0) : t < n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  apply h.lt_of_implements correct (addEncoding_isSurjective d _)
    (s := fun _ => 0) (s' := fun _ => 1) (k := 0)
  intro e
  have f : (0 : BitVec k).getLsbD 0 = (1 : BitVec k).getLsbD 0 :=
    congrArg (·.getLsbD 0) e
  simp at f
  omega

/-- All strong orders of a correct A2B with full-order SNI. -/
theorem strong_orders_iff (correct : Implements (c.toGadget (wordInterp k))
    (addEncoding n (BitVec k)) (xorEncoding n k) fun x => x)
    (full : IsSNI (c.toGadget (wordInterp k)) (n-1)) (t : ℕ) :
    IsSNI (c.toGadget (wordInterp k)) t ↔ n = 0 ∨ k = 0 ∨ t < n := by
  constructor
  · exact fun h => or_iff_not_imp_left.mpr fun hn =>
      or_iff_not_imp_left.mpr fun hk => limit correct h hn hk
  rintro (hn | hk | ht)
  · exact trivial_order c (.inl hn)
  · exact trivial_order c (.inr hk)
  exact full.mono (by omega)

/-- Exact orders for the five full-order A2B trees. -/
theorem strong_tree_orders (n k t : ℕ) :
    ∀ c ∈ [recA2B n k,xorRecA2B n k,strongSparseA2B n k,strongPairA2B n k,balancedPairA2B n k],
      IsSNI (c.toGadget (wordInterp k)) t ↔ n = 0 ∨ k = 0 ∨ t < n := by
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact strong_orders_iff (recA2B_implements n k) (recA2B_isSNI n k) t
  · exact strong_orders_iff (xorRecA2B_implements n k) (xorRecA2B_isSNI n k) t
  · exact strong_orders_iff (strongSparseA2B_implements n k) (strongSparseA2B_isSNI n k) t
  · exact strong_orders_iff (strongPairA2B_implements n k) (strongPairA2B_isSNI n k) t
  exact strong_orders_iff (balancedPairA2B_implements n k) (balancedPairA2B_isSNI n k) t

/-- Exact orders of the direct trees outside the interval from two to the right size minus one. -/
theorem direct_tree_orders (n k t : ℕ) (range : n ≤ 4 ∨ t ≤ 1 ∨ n-n/2 ≤ t) :
    ∀ c ∈ [piniRecA2B n k,sparseRecA2B n k],
      IsSNI (c.toGadget (wordInterp k)) t ↔ n = 0 ∨ k = 0 ∨ (t < n ∧ t ≤ 1) := by
  intro c hc
  have one := (direct_orders n k t c hc).2.1
  constructor
  · intro h
    apply or_iff_not_imp_left.mpr
    intro hn
    apply or_iff_not_imp_left.mpr
    intro hk
    have correct : Implements (c.toGadget (wordInterp k))
        (addEncoding n (BitVec k)) (xorEncoding n k) fun x => x := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact piniRecA2B_implements n k
      exact sparseRecA2B_implements n k
    have lt := limit correct h hn hk
    refine ⟨lt,?_⟩
    by_contra! ne
    have big : 3 ≤ n := by omega
    have ht : n-n/2 ≤ t := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact Direct.Core.sni_limit (Direct.dense_sound k) (.inl rfl) big (by omega) (h.mono ht)
    exact Direct.Core.sni_limit (Direct.sparse_sound k) (.inr rfl) big (by omega) (h.mono ht)
  rintro (hn|hk|ht)
  · exact trivial_order c (.inl hn)
  · exact trivial_order c (.inr hk)
  exact one.mono (by omega)

end Masking.PINIConv
