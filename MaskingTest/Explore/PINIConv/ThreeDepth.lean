/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.PinGrowth

namespace Masking.PINIConv

example : (recA2B 3 4).depth (fun _ => 1) = 43 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (xorRecA2B 3 4).depth (fun _ => 1) = 43 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (piniRecA2B 3 4).depth (fun _ => 1) = 40 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (sparseRecA2B 3 4).depth (fun _ => 1) = 40 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (piniRecB2A 3 4).depth (fun _ => 1) = 43 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (pairRecA2B 3 4).depth (fun _ => 1) = 38 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (strongPairA2B 3 4).depth (fun _ => 1) = 40 := by
  rw [← tableDepth_eq]
  decide +kernel

example : (balancedPairA2B 3 4).depth (fun _ => 1) = 39 := by
  rw [← tableDepth_eq]
  decide +kernel

end Masking.PINIConv
