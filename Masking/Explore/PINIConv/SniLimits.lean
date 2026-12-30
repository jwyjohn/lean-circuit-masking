/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.ErasedCsa
public import Masking.Tools.FastCheck.Decide

/-!
# A checked SNI boundary for the erased carry-save A2B

Register erasure preserves PINI. The resulting word circuit does not retain
the full-order SNI guarantee. The smallest positive-width case gives a kernel
checked counterexample.
-/

@[expose] public section

namespace Masking.PINIConv

open PINIMixed

/-- The two-share width-two erased carry-save A2B is not first-order SNI. -/
theorem erasedCsaA2B_two_two_not_isSNI :
    ¬ IsSNI ((erasedCsaA2B 2 2).toGadget (wordInterp 2)) 1 := by
  intro h
  have hf : fastIsSNI (erasedCsaA2B 2 2) 1 = true :=
    (fastIsSNI_iff (erasedCsaA2B 2 2) 1).mpr h
  exact absurd hf (by decide +kernel)

end Masking.PINIConv
