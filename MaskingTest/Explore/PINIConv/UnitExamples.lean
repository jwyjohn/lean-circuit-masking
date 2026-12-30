/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.PinGrowth

namespace Masking.PINIConv

open UnitDepth

#guard [1,2].all fun k =>
  (piniRecA2B 3 k).randCount == 12 && (sparseRecA2B 3 k).randCount == 12

private def check (n k : ℕ) := Id.run do
  let p := tableDepth (pairRecA2B n k) (fun _ => 1)
  let s := tableDepth (strongPairA2B n k) (fun _ => 1)
  let b := tableDepth (balancedPairA2B n k) (fun _ => 1)
  let lower := Heights.floor n k
  let upper := Heights.ceiling n k
  return decide (n*ksRounds k ≤ lower ∧ upper ≤ 27*(n-1)*ksRounds k ∧
    lower ≤ p ∧ p ≤ upper ∧ lower+(n-1) ≤ s ∧ s ≤ upper+(n-1) ∧
    lower+1 ≤ b ∧ b ≤ upper+1 ∧ p ≤ b ∧ b ≤ p+1 ∧ b ≤ s)

#guard [2,3,4].all fun n => [1,4,8].all fun k => check n k

example : (piniRecA2B 2 1).depth (fun _ => 1) = 13 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (sparseRecA2B 2 1).depth (fun _ => 1) = 13 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (recA2B 2 1).depth (fun _ => 1) = 14 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (xorRecA2B 2 1).depth (fun _ => 1) = 14 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (piniRecB2A 2 1).depth (fun _ => 1) = 14 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (pairRecA2B 2 1).depth (fun _ => 1) = 12 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (strongPairA2B 2 1).depth (fun _ => 1) = 13 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (balancedPairA2B 2 1).depth (fun _ => 1) = 13 := by
  rw [← tableDepth_eq]
  decide +kernel

end Masking.PINIConv
