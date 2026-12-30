/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredWord
import Masking.Explore.PINIModQ.Minimum

/-! # Register flags, emitted costs and small depth boundaries -/

namespace MaskingTest.Review.P5c
open Masking Masking.PINIModQ Masking.PINIMixed

private def counts {n k m : ℕ}
    (c : RegisterCircuit (regSignature (wordSignature k)) (Fin m) (Fin 1) n n) :=
  (c.size, c.regCount, c.randCount)

example (n k q : ℕ) :
    (robustAddQ n k q).isReg = isRegGate (robustAddQ n k q).program ∧
    (robustA2BQ n k q).isReg = isRegGate (robustA2BQ n k q).program := ⟨rfl,rfl⟩

private def cells (n k q : ℕ) :=
  (counts (RegSum.add n k q).stage.indexedCircuit,
   counts (RegTree.root n k q).box.stage.indexedCircuit,
   counts (robustRecA2BQ n k q))

#guard cells 2 13 3329 == ((642,334,17),(644,334,17),(634,330,17))
#guard cells 3 13 3329 == ((1422,705,51),(2916,1476,102),(2066,1051,68))
#guard cells 4 13 3329 == ((2508,1212,102),(7536,3636,306),(3760,1864,136))
#guard cells 2 24 8380417 == ((786,410,21),(788,410,21),(778,406,21))
#guard cells 3 24 8380417 == ((1746,867,63),(3576,1812,126),(2538,1293,84))
#guard cells 4 24 8380417 == ((3084,1492,126),(9264,4476,378),(4624,2296,168))
#guard counts (robustRecA2BQ 8 13 3329) == (17400,8312,748)
#guard counts (robustRecA2BQ 8 24 8380417) == (21432,10248,924)
#guard [0,1,2,4].map (fun n => counts (robustToWord n 13 3329)) ==
  [(0,0,0),(74,43,0),(1252,665,35),(6810,3425,257)]

#guard [1,2,3].map (fun k => counts (oneRandRobustA2BQ k (2^k))) ==
  [(64,7,1),(206,11,1),(730,19,1)]
#guard [1,2,3].all fun k =>
  let c := oneRandRobustA2BQ k (2^k)
  match c.out 0 0, c.out 0 1 with
  | some (.gate a), some (.gate b) => !c.isReg a && c.isReg b
  | _, _ => false

example : (robustRecA2BQ 2 1 1).depth regCost = 10 ∧
    Nat.clog 2 2 * (10 * Nat.clog 2 1) = 0 := by
  rw [(robustRecA2BQ_cost 2 1 1).2.2.2]
  decide

end MaskingTest.Review.P5c
