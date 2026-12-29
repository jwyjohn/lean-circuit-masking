/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.TwoWidths
import Masking.Explore.PINILimits.Gates
import Masking.Explore.PINIConv.RefreshConversions

/-!
# Direct checks of the nondominated cost pairs
-/

namespace Masking.PINIJoined

open PINIMixed

private def frontier (ps : List (ℕ × ℕ)) : List Bool :=
  ps.map fun p => ps.all fun q => p == q || p.1 < q.1 || p.2 < q.2

private def directPairs (n k : ℕ) : List (ℕ × ℕ) :=
  [carryAdd n k, ksPiniAdd n k, compactAdd n k].map fun c => (c.size,c.randCount)

#guard (List.range 6).all fun n => ((List.range 21) ++ [32,64]).all fun k =>
  let small := n ≤ 1 || k ≤ 1
  frontier (directPairs n k) ==
    [small || k ≤ 8 || k == 10 || k == 11, small, small || k == 3 || 8 ≤ k]

#guard (List.range 68).all fun k =>
  let via := (16 + (twoGateA k).size, 2 + (twoGateA k).randCount)
  let words := (16 + (goubinA2BOneRand k).size, 3)
  let flags := [decide (4 ≤ k), decide (k ≤ 4), decide (k ≤ 1),
      k ≤ 1 || k == 3 || k == 16 || k == 17 || 21 ≤ k]
  frontier (via :: directPairs 2 k) == flags &&
    frontier (words :: via :: directPairs 2 k) == (decide (4 ≤ k) :: flags)

#guard (List.range 5).all fun m =>
  let S := convSum (Conv.ofCircuit (PINILimits.b2aTwoBit.circuit 2))
    (Conv.ofCircuit (a2bTwoBit.circuit 2)) m
  S.net.gates == 6*m + 8 && S.net.rands == m + 2

#guard frontier ((14,3) :: directPairs 2 2) == [true,true,false,false]

#guard (List.range 68).all fun k =>
  let x := PINIConv.xorRecA2B 2 k
  let via := (16 + x.size, 2 + x.randCount)
  let best := (16 + (twoGateA k).size, 2 + (twoGateA k).randCount)
  let words := (16 + (goubinA2BOneRand k).size, 3)
  let ps := words :: best :: directPairs 2 k
  decide (x.size < (twoGateA k).size) == decide (25 ≤ k) &&
    frontier (via :: ps) == (false :: frontier ps)

end Masking.PINIJoined
