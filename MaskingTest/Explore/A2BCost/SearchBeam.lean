/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# A bounded heuristic run at width three

The beam parameter controls a deterministic threshold. The run prints the numbers
of retained sets. It supplies no lower bound.
-/

namespace MaskingTest.A2BSearch

#eval show IO Unit from do
  if let some p ← heuristic 3 1 9 2000 then
    unless libCheck 3 p do
      throw (IO.userError "the solution does not pass the check of the library")

end MaskingTest.A2BSearch
