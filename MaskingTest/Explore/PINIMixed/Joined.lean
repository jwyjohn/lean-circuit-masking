/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.Joined

/-!
# Conversion cells and addition networks

The small checks evaluate the actual networks. Larger costs use the circuit
programs directly so that evaluation does not construct a finite tape enumeration.
-/

namespace MaskingTest.PINIMixed

open Masking Masking.PINIMixed Masking.PINIConv Masking.PINIJoined

#guard decide (Conv.ofCircuit (evenB2A 2)).IsB2A
#guard decide (Conv.ofCircuit (evenA2B 2)).IsA2B
#guard decide (Conv.ofCircuit (logA2B 2)).IsA2B
#guard decide (Conv.ofCircuit (ksCgvA2B 2 1)).IsA2B
#guard decide (Conv.bcz 0 2).IsB2A
#guard (convAdder (Conv.bcz 0 2) (Conv.ofCircuit (ksCgvA2B 0 2))).rands == 0

#guard
  let B := Conv.ofCircuit (evenB2A 2)
  let A := Conv.ofCircuit (logA2B 2)
  let D := convAdder B A
  let S := arxRounds B A 1 1 (fun _ => (0 : Fin 1)) 2
  D.gates == 73 && D.rands == 6 && S.net.gates == 178 && S.net.rands == 12 &&
  decide (S.net.WellTyped (fun _ => .bool))

#guard
  let A := Conv.ofCircuit (ksCgvA2B 2 1)
  let D := convAdder (Conv.coron 2 1) A
  let E := convAdder (Conv.bcz 2 1) A
  D.gates == 54 && E.gates == 58 && D.rands == 8 && E.rands == 8

#guard (List.range 4).all fun n => (List.range 4).all fun k =>
  let g := 2 * (coronB2A n k).size + n + (cgvA2B n k).size
  let w := 2 * (coronB2A n k).randCount + (cgvA2B n k).randCount
  [piniAdd n k, carryAdd n k].all fun c =>
    c.size < g && c.randCount ≤ w && decide (c.randCount < w) == decide (2 ≤ n)

end MaskingTest.PINIMixed
