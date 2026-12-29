/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINIConv.DepthModel

/-!
# Unit and nonlinear depths of the five A2B programs
-/

namespace Masking.PINIConv

example : conversionDepths 2 1 = [(14,2), (14,2), (13,2), (14,2), (6,1)] := by
  decide +kernel

#eval [32, 64].map fun k => (k, [2, 3, 4, 6, 8].map fun n => (n, conversionDepths n k))

#guard (List.range 9).all fun n => [0, 1, 2, 3, 4, 8, 17, 32, 64].all fun k =>
  conversionDepths n k == DepthModel.predicted n k

end Masking.PINIConv
