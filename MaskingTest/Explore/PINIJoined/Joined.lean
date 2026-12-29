/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Four
import Masking.Explore.PINIConv.RefreshConversions
import Masking.Explore.PINIMixed.SumCosts
import Masking.Explore.PINIJoined.CompactComparison

/-!
# Checks of two-share circuits and network costs
-/

namespace Masking.PINIJoined

open PINIConv PINIMixed

#guard [a2bTwoBit.circuit 2, PINILimits.b2aTwoBit.circuit 2].all fun c =>
  fastIsPINI c 1 && c.size == 4 && c.randCount == 1
#guard (List.range 68).all fun k =>
  (xorRecA2B 2 k).size == 24 * ksRounds k + 7 &&
  (xorRecA2B 2 k).randCount == 3 * ksRounds k + 1
#guard ((logA2B 32).size, (xorRecA2B 2 32).size) == (139,127)

private def pairCheck (k : ℕ) : Bool :=
  let c := compactAdd 2 k
  let test (b a : ConvCircuit 2 k) (g : Bool) (w : ℕ) :=
    decide (2 * b.size + 2 + a.size < c.size) == g &&
      decide (2 * b.randCount + a.randCount < c.randCount) == decide (w ≤ k)
  let small := (4 ≤ k && k ≤ 15) || (18 ≤ k && k ≤ 20)
  let even := k == 4 || (6 ≤ k && k ≤ 8) || (10 ≤ k && k ≤ 12)
  [oneWordB2A k, goubinB2AOneRand k, evenB2A k].all fun b =>
    test b (goubinA2BOneRand k) (b.size == 7 && small) 4 &&
    test b (evenA2B k) (b.size == 7 && even) 4 &&
    test b (logA2B k) false 6

#guard (List.range 68).all pairCheck

private def sumsCheck (k m : ℕ) : Bool :=
  let c := compactAdd 2 k
  let b := oneWordB2A k
  let g := if (4 ≤ k && k ≤ 15) || (18 ≤ k && k ≤ 20) then 1 else 2
  let w := if k ≤ 3 then 2 else 1
  decide ((m+1)*b.size + m*2 + (twoGateA k).size < m*c.size) == decide (2 ≤ k ∧ g ≤ m) &&
    decide ((m+1)*b.randCount + (goubinA2BOneRand k).randCount < m*c.randCount) ==
      decide (2 ≤ k ∧ w ≤ m)

#guard (List.range 68).all fun k => (List.range 5).all (sumsCheck k)

private def networkCheck (n k : ℕ) : Bool :=
  [ksPiniAdd n k, compactAdd n k].all fun c =>
    let S := directSum c 3
    let R := directRounds c 1 2 (fun _ => (0 : Fin 1)) 2
    S.net.gates == 3 * c.size && S.net.rands == 3 * c.randCount &&
      R.net.gates == 2 * (c.size + 8 * n) && R.net.rands == 2 * c.randCount

#guard (List.range 3).all fun n => [0,1,2].all (networkCheck n)

end Masking.PINIJoined
