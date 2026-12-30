/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.CarryMaskComparison
import Masking.Explore.PINIMixed.JointMin
import Masking.Explore.PINIMixed.FourMessage

/-! Test three proposed register inequalities on concrete programs. -/

namespace MaskingTest.PINIMixed.RegisterCandidates
open Masking Masking.PINIMixed

private def candidates (n r : ℕ) :=
  n ≤ r && 2*(n-1) ≤ r && n*(n-1)/2 ≤ r

#guard candidates 2 jointTwo.regCount
#guard [2,3,4].all fun k =>
  [2,3,4,5].all fun n =>
    [robustCsaA2B n k,robustCsaB2A n k,robustRecA2B n k,robustRecB2A n k,
      robustKsA2B n k,robustKsB2A n k].all fun c =>
      candidates n c.regCount && n-1-(n-1)/k ≤ c.randCount

#guard (robustCsaA2B 1 2).regCount == 0 && (robustCsaB2A 1 2).regCount == 0

end MaskingTest.PINIMixed.RegisterCandidates
