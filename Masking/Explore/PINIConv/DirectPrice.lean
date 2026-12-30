/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectOutput
public import Masking.Explore.PINIConv.Price

/-!
# Strong simulation and the cost of the direct trees

Filter the seven circuits by the SNI order. A proof for the sparse
tree suffices to retain both separate minima.
-/

@[expose] public section

namespace Masking.PINIConv

open Direct

/-- The refreshed circuit adds the pair sum to the dense size.
Both direct trees use exactly one root refresh less tape. -/
theorem strongSparseA2B_vs_direct (n k : ℕ) :
    (strongSparseA2B n k).size = (piniRecA2B n k).size + pairCount n ∧
    (strongSparseA2B n k).randCount = (piniRecA2B n k).randCount + n * (n - 1) / 2 ∧
    ((piniRecA2B n k).size < (strongSparseA2B n k).size ↔ 2 ≤ n) ∧
    ((sparseRecA2B n k).size < (strongSparseA2B n k).size ↔ 2 ≤ n) ∧
    ((piniRecA2B n k).randCount < (strongSparseA2B n k).randCount ↔ 2 ≤ n) ∧
    ((sparseRecA2B n k).randCount < (strongSparseA2B n k).randCount ↔ 2 ≤ n) := by
  have := strongSparseA2B_cost n k
  have := sparseRecA2B_savings n k
  have := pair_pos n
  have eq := pair_partition n
  rw [tree_pairs] at eq
  by_cases hn : 2 ≤ n
  · have : 2 ≤ n * (n - 1) := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have : n * (n - 1) = 0 := by simp [show n - 1 = 0 by omega]
  omega

namespace Price

/-- Members of the seven-circuit family satisfying the given SNI order. -/
def StrongAt {n k : ℕ} (t : ℕ) (c : Rec.Circuit n k) : Prop :=
  DirectA c ∧ IsSNI (c.toGadget (wordInterp k)) t

/-- A sufficient SNI order on the two minimizers preserves both costs. -/
theorem strongAt_minima (n k t : ℕ) (ht : t ≤ n - 1)
    (hs : IsSNI ((sparseRecA2B n k).toGadget (wordInterp k)) t) :
    Minima (StrongAt (n := n) (k := k) t)
      (min (cgvA2B n k).size (sparseRecA2B n k).size)
      (min (cgvA2B n k).randCount (sparseRecA2B n k).randCount) := by
  have hu : StrongAt t (cgvA2B n k) :=
    ⟨.inl (.inr (.inl rfl)), (cgvA2B_isSNI n k).mono ht⟩
  have hv : StrongAt t (sparseRecA2B n k) := ⟨.inr (.inr rfl), hs⟩
  have lift (f : Rec.Circuit n k → ℕ) :
      let m := min (f (cgvA2B n k)) (f (sparseRecA2B n k))
      IsLeast {i | ∃ c, DirectA c ∧ f c = i} m →
      IsLeast {i | ∃ c, StrongAt t c ∧ f c = i} m := by
    intro m h
    refine ⟨?_, ?_⟩
    · rcases le_total (f (cgvA2B n k)) (f (sparseRecA2B n k)) with e | e
      · exact ⟨_, hu, (min_eq_left e).symm⟩
      exact ⟨_, hv, (min_eq_right e).symm⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact h.2 ⟨c, hc.1, rfl⟩
  exact ⟨lift _ (pini_minima n k).1, lift _ (pini_minima n k).2⟩

/-- First-order SNI has the same gate and tape minima as PINI in this family. -/
theorem sni_one_minima (n k : ℕ) (hn : 2 ≤ n) :
    Minima (StrongAt (n := n) (k := k) 1)
      (min (cgvA2B n k).size (sparseRecA2B n k).size)
      (min (cgvA2B n k).randCount (sparseRecA2B n k).randCount) :=
  strongAt_minima n k 1 (by omega) (sparseRecA2B_isSNI_one n k hn)

end Price

end Masking.PINIConv
