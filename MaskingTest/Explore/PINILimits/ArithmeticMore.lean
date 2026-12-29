/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINILimits.ArithmeticSearch

/-! Test five-gate programs with two or three used random words. -/

namespace Masking.PINILimits.ArithmeticSearch

#eval search .b2a 2 5
#eval search .b2a 3 5
#eval search .a2b 2 5
#eval search .a2b 3 5

end Masking.PINILimits.ArithmeticSearch
