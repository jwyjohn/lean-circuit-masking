/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.MaskLift

/-!
# Exact price of the strong interval mask conversion
-/

@[expose] public section

namespace Masking.PINIConv

open Direct

/-- Only the child costs change. The word saving is one third of the original child tape. -/
theorem strongPairB2A_savings (n k : ℕ) :
    (strongPairB2A n k).size + (piniRecA2B (n-1) k).size =
      (piniRecB2A n k).size + (pairRecA2B (n-1) k).size ∧
    (strongPairB2A n k).randCount + ksRounds k * pairCount (n-1) =
      (piniRecB2A n k).randCount := by
  obtain ⟨g,w⟩ := strongPairB2A_cost n k
  by_cases hn : 2 ≤ n
  · rw [g,w,ite_eq_left hn,piniRecB2A_size_eq _ _ hn,piniRecB2A_randCount_eq _ _ hn,
      (pairRecA2B_cost _ _).2,piniRecA2B_randCount_eq]
    constructor <;> ring
  have z : n-1 = 0 := by omega
  rw [g,w,ite_eq_right hn,piniRecB2A_size,piniRecB2AGates,piniRecB2A_randCount,
    piniRecB2ARand,ite_eq_right hn,z,piniRecA2B_size_eq,(pairRecA2B_cost _ _).1,
    (pairRecA2B_cost _ _).2]
  simp [hn,foldWords,show mass 0 = 0 by decide,show pairCount 0 = 0 by decide]

/-- Exact strict thresholds for the gate increase and the random word saving. -/
theorem strongPairB2A_vs_direct (n k : ℕ) :
    let c := strongPairB2A n k
    let b := piniRecB2A n k
    (b.size < c.size ↔ 3 ≤ n) ∧ (c.size < b.size ↔ False) ∧
    (c.randCount < b.randCount ↔ 3 ≤ n) ∧ (b.randCount < c.randCount ↔ False) := by
  obtain ⟨g,w⟩ := strongPairB2A_savings n k
  have h := (pairRecA2B_gates (n-1) k).2
  have hw : 0 < ksRounds k * pairCount (n-1) ↔ 2 ≤ n-1 := by
    rw [Nat.mul_pos_iff_of_pos_left (one_le_ksRounds k),pair_pos]
  dsimp only
  simp only [iff_false]
  by_cases hn : 3 ≤ n
  · omega
  have hz : (pairRecA2B (n-1) k).size = 0 := by
    have p : pairCount (n-1) = 0 := by have := pair_pos (n-1); omega
    have m : mass (n-1) = 0 := by rw [← tree_mass,Rec.treeSum_leaf _ (by omega)]
    rw [(pairRecA2B_cost _ _).1,p,m]
    simp
  have hz' : (piniRecA2B (n-1) k).size = 0 := by
    rw [piniRecA2B_size,piniRecA2BGates,Rec.treeSum_leaf _ (by omega)]
  omega

/-- Bounds valid also at zero width and zero shares. -/
theorem strongPairB2A_le (n k : ℕ) :
    (strongPairB2A n k).size ≤ 47*n^2*(Nat.clog 2 k+1) ∧
    (strongPairB2A n k).randCount ≤ 6*n^2*(Nat.clog 2 k+1) := by
  obtain ⟨g,w⟩ := strongPairB2A_savings n k
  obtain ⟨_,h,_,h'⟩ := piniRecB2A_savings n k
  have a := recB2A_size_le n k
  have b := recB2A_randCount_le n k
  have u : (pairRecA2B (n-1) k).size ≤ 20*n^2*(Nat.clog 2 k+1) :=
    (pairRecA2B_le _ _).1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)))
  rw [show 47 = 27 + 20 by decide,Nat.add_mul,Nat.add_mul]
  omega

end Masking.PINIConv
