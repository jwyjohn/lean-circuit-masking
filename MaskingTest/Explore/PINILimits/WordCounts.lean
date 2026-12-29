/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Words

/-! Evaluate the bounds on the number of random words. -/

namespace Masking.PINILimits

private def costs (m k : Nat) :=
  (m, k, m - 1 - (m - 1) / k, b2aWords m k, a2bWords m k)

#eval [3,4,8,16].flatMap fun n => [2,3,4,8,32].map (costs n)
#guard costs 3 4 == (3,4,2,7,28)
#guard costs 4 32 == (4,32,3,18,128)

-- Group the shares by residues. Every omitted group must leave at most t shares.
private def checkGroups (n t m : Nat) :=
  if (m+1) * (n-t) ≤ n && t < n then
    (List.range (m+1)).all fun i => ((List.range n).filter fun j => j % (m+1) != i).length ≤ t
  else true

#guard (List.range 25).all fun n => (List.range n).all fun t =>
  (List.range n).all (checkGroups n t)

end Masking.PINILimits
