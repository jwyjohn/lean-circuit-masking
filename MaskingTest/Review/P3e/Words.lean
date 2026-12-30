/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.PairStage
import Masking.Explore.PINIMixed.RegisterWords

/-! The depth witness also improves both registered tape intervals at width two. -/

namespace MaskingTest.Review.P3e
open Masking Masking.PINIMixed Pipeline

private theorem tree_words (n : ℕ) (hn : 2 ≤ n) :
    Prefix.addWords n 2 ≤ min (intervalWords n 2) (csaWords n 2) ∧
    Prefix.addWords n 2 ≤ min (intervalMaskWords n 2) (csaMaskWords n 2) := by
  have i : Prefix.addWords n 2 ≤ intervalWords n 2 := by
    rw [intervalWords,PINIConv.Rec.treeSum_split _ hn,Merge.words]
    exact Nat.le_add_left _ _
  have c : Prefix.addWords n 2 ≤ csaWords n 2 := by
    rw [csaWords,ite_eq_left hn]
    exact Nat.le_add_left _ _
  refine ⟨le_min i c,?_⟩
  rw [intervalMaskWords,csaMaskWords,ite_eq_left hn]
  omega

/-- The same positive word count is available in both directions at full
order. Both upper endpoints in the registered intervals are at least twice it. -/
theorem pair_words (m : ℕ) :
    let n := m+2
    let w := (pairTwo m).randCount
    0 < w ∧
    w ∈ registeredWords (m+1) 2 (addEncoding n (BitVec 2)) (xorEncoding n 2) ∧
    w ∈ registeredWords (m+1) 2 (xorEncoding n 2) (addEncoding n (BitVec 2)) ∧
    2*w ≤ min (intervalWords n 2) (csaWords n 2) ∧
    2*w ≤ min (intervalMaskWords n 2) (csaMaskWords n 2) := by
  obtain ⟨hb,ha⟩ := pairTwo_implements m
  have h := (pairTwo_cost m).2.2.1
  dsimp only
  refine ⟨?_,⟨_,(pairTwo_valid m).1,pairTwo_marks m,ha,pairTwo_isRobustPINI m (m+1),rfl⟩,
    ⟨_,(pairTwo_valid m).1,pairTwo_marks m,hb,pairTwo_isRobustPINI m (m+1),rfl⟩,?_⟩
  · rw [h]
    exact Nat.div_pos (by nlinarith) (by decide)
  have e : 2*(pairTwo m).randCount = Prefix.addWords (m+2) 2 := by
    rw [h,Prefix.addWords,show ksRounds 2 = 1 by decide,Nat.mul_one]
    rfl
  rw [e]
  exact tree_words _ (by omega)

end MaskingTest.Review.P3e
