/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINIModQ.RegisteredInstances

/-! Direct counts at width 24 for both registered programs. -/

namespace MaskingTest.Explore.PINIModQ.RegisteredInstances

#guard [2,3,4].map (row 24 8380417) == [
  (2,(786,410,21),(788,410,21)),
  (3,(1746,867,63),(3576,1812,126)),
  (4,(3084,1492,126),(9264,4476,378))]

end MaskingTest.Explore.PINIModQ.RegisteredInstances

open MaskingTest.Explore.PINIModQ.RegisteredInstances

/-- Run the two long direct measurements separately from elaboration. -/
def main : IO Unit := do
  let a := row 13 3329 8
  IO.println a
  unless a == (8,(9912,4600,476),(69440,32200,3332)) do
    throw (IO.userError "Unexpected counts at width 13")
  let b := row 24 8380417 8
  IO.println b
  unless b == (8,(12216,5672,588),(85568,39704,4116)) do
    throw (IO.userError "Unexpected counts at width 24")
