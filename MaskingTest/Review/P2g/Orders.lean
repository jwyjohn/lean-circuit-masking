/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.TreeOrders
import Masking.Tools.FastCheck.Decide

/-! Check the right subtree threshold and the two small share counts. -/

namespace MaskingTest.Review.P2g

open Masking Masking.PINIConv

variable {n k t : ℕ} {c : Rec.Circuit n k}

#guard [1,2,3].all fun k =>
  fastIsSNI (piniRecA2B 2 k) 1 && fastIsSNI (sparseRecA2B 2 k) 1 &&
  !fastIsSNI (piniRecA2B 1 k) 1 && !fastIsSNI (sparseRecA2B 1 k) 1

/-- At positive share count and width there is exactly one exception at or above the threshold. -/
theorem threshold_exception (hn : 0 < n) (hk : 0 < k)
    (hc : c ∈ [piniRecA2B n k, sparseRecA2B n k]) :
    (n - n / 2 ≤ t ∧ IsSNI (c.toGadget (wordInterp k)) t) ↔ n = 2 ∧ t = 1 := by
  by_cases h : n - n / 2 ≤ t
  · rw [direct_tree_orders n k t (.inr (.inr h)) c hc]
    omega
  omega

/-- Exact failure region on the domain covered by the order theorem. -/
theorem failure (hn : 0 < n) (hk : 0 < k) (hc : c ∈ [piniRecA2B n k, sparseRecA2B n k])
    (hr : n ≤ 4 ∨ t ≤ 1 ∨ n - n / 2 ≤ t) :
    ¬ IsSNI (c.toGadget (wordInterp k)) t ↔ n ≤ t ∨ (3 ≤ n ∧ n - n / 2 ≤ t) := by
  rw [direct_tree_orders n k t hr c hc]
  omega

example : ¬ (5 ≤ 4 ∨ 2 ≤ 1 ∨ 5 - 5 / 2 ≤ 2) := by decide

example : IsSNI ((piniRecA2B 5 0).toGadget (wordInterp 0)) 2 :=
  ((piniRecA2B_isSNI_iff 5 0).mpr (.inr rfl)).mono (by decide)

example (t : ℕ) : IsSNI ((sparseRecA2B 0 k).toGadget (wordInterp k)) t :=
  (direct_tree_orders 0 k t (.inl (by decide)) _ (by simp : sparseRecA2B 0 k ∈
    [piniRecA2B 0 k, sparseRecA2B 0 k])).mpr (.inl rfl)

example (hk : 0 < k) : ¬ IsSNI ((piniRecA2B 5 k).toGadget (wordInterp k)) 3 :=
  (failure (by decide) hk (by simp : piniRecA2B 5 k ∈ [piniRecA2B 5 k, sparseRecA2B 5 k])
    (by decide)).mpr (by decide)

end MaskingTest.Review.P2g
