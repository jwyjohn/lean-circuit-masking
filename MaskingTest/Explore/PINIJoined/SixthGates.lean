/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.SixthJoined

namespace Masking.PINIJoined
open PINIConv PINILimits A2BCostAlt

#guard thirteen.size == 13 && strongThree.size == 15 && strongThree.randCount == 1
#guard (List.range 20).all fun k =>
  (shiftSeed k).size == 11 + 5*(k-2) && (shiftSeed k).randCount == 1 &&
  (goubinB2AOneRand k).size == 7

#eval (List.range 17).map fun k =>
  (k, (shiftSeed k).size, Reuse.gates k + 2, (goubinA2BOneRand k).size,
    shortUpper false k, shortUpper true k)

example (k : ℕ) (hk : 3 ≤ k) :
    ∃ a, IsLeast (twoGates (IsSNIA2B (k := k))) a ∧
      1 ≤ (joinedSeedUpper true k : ℚ) / a := by
  obtain ⟨a,ha,h,_⟩ := (joined_two_share_ratios k hk).2.2.1
  exact ⟨a,ha,h⟩

end Masking.PINIJoined
