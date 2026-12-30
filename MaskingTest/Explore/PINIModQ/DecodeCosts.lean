/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.DecodeCosts
import Masking.Explore.PINIModQ.RegisteredDecode

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Prefix

private def expected (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (recA2BQGates n 13 + (if n = 0 then 0 else 2*prefixGates n 13 + n^2 + n + 3),
   recA2BQRand n 13 + (6*ksRounds 13-1)*(n*(n-1)/2),
   intervalQGates n 13 + (2*addGates n 13 + 8*n),
   intervalQRegs n 13 + 2*addRegs n 13, intervalQWords n 13 + 2*addWords n 13)

example (n : ℕ) :
    let c := decodeQ n 13 3329
    let d := robustDecodeQ n 13 3329
    (c.size,c.randCount,d.size,d.regCount,d.randCount) = expected n := by
  obtain ⟨a,b⟩ := decodeQ_cost n 13 3329
  obtain ⟨g,r,w,_⟩ := robustDecodeQ_cost n 13 3329
  dsimp only
  rw [a,b,g,r,w]
  rfl

#guard [2,3,4,8].map expected ==
  [(425,49,1226,626,33), (1200,173,3386,1687,116), (2205,346,6096,2968,232),
    (9921,1788,26680,12568,1196)]

#guard (List.range 4).all fun n => (List.range 6).all fun k =>
  let a := addQ n k 3
  let b := geConst n k (lo 3 + (3-hi 3))
  let c := intervalQ n k 3
  decide (c.size < a.size + b.size) &&
    decide (c.randCount < a.randCount + b.randCount) == decide (2 ≤ n)

end Masking.PINIModQ
