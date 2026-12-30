/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectLimit
public import Masking.Explore.PINIConv.StrongPair

/-!
# Security and cost of the unrefreshed and refreshed trees
-/

@[expose] public section

namespace Masking.PINIConv

open Direct

/-- Joint guarantees and the full-order criterion for both direct circuits. -/
theorem direct_orders (n k t : ℕ) :
    ∀ c ∈ [piniRecA2B n k, sparseRecA2B n k],
      let G := c.toGadget (wordInterp k)
      IsPINI G t ∧ IsSNI G (min 1 (n-1)) ∧ (IsSNI G (n-1) ↔ n ≤ 2 ∨ k = 0) ∧
      ∀ P O, P.card + O.card ≤ n-1 → (P.Nonempty → Early P.card (O.image Prod.snd)) →
        ∃ S, (∀ i, (S i).card ≤ P.card) ∧ Simulatable (G.obs (P ∪ G.outWires O)) S := by
  intro c hc
  obtain ⟨op,hs,hk,rfl⟩ : ∃ op : Core k, op.Sound ∧ (op = dense k ∨ op = sparse k) ∧
      c = op.circuit n := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_,dense_sound k,.inl rfl,rfl⟩
    exact ⟨_,sparse_sound k,.inr rfl,rfl⟩
  refine ⟨(Core.spec hs n).2.2.secure.each_order t,?_,Core.sni_iff hs hk n,
    Core.joint_simulation hs n⟩
  by_cases hn : 2 ≤ n
  · exact (Core.one_sni hs hn).mono (min_le_left ..)
  rw [show min 1 (n-1) = 0 by omega]
  exact isSNI_zero _

/-- Each final refresh adds the same gate and word counts and gives full-order SNI. -/
theorem refresh_price (n k : ℕ) :
    let price := fun c d : Rec.Circuit n k =>
      IsSNI (d.toGadget (wordInterp k)) (n-1) ∧ d.size = c.size + n * (n-1) ∧
        d.randCount = c.randCount + n * (n-1) / 2
    price (sparseRecA2B n k) (strongSparseA2B n k) ∧
    price (pairRecA2B n k) (strongPairA2B n k) :=
  ⟨⟨strongSparseA2B_isSNI n k,strongSparseA2B_cost n k⟩,
    ⟨strongPairA2B_isSNI n k,thenRefresh_size _ _,thenRefresh_randCount _ _⟩⟩

namespace Price

/-- Filter the seven actual circuits by full-order SNI. At positive widths
and at least three shares this gives exactly the five strong candidates. -/
theorem full_order_minima (n k : ℕ) :
    let c := if n ≤ 2 ∨ k = 0 then sparseRecA2B n k else strongSparseA2B n k
    Minima (StrongAt (n := n) (k := k) (n-1))
      (min (cgvA2B n k).size c.size) (min (cgvA2B n k).randCount c.randCount) := by
  dsimp only
  split
  · rename_i h
    exact strongAt_minima n k _ le_rfl ((sparseRecA2B_isSNI_iff n k).mpr h)
  rename_i h
  have he : StrongAt (n := n) (k := k) (n-1) = Strong := by
    funext c
    apply propext
    constructor
    · rintro ⟨hc,hs⟩
      rcases hc with hc | rfl | rfl
      · exact hc
      · exact (h ((piniRecA2B_isSNI_iff n k).mp hs)).elim
      exact (h ((sparseRecA2B_isSNI_iff n k).mp hs)).elim
    exact fun hc => ⟨.inl hc,(strong_family n k).strong hc⟩
  rw [he]
  exact sni_minima n k

end Price
end Masking.PINIConv
