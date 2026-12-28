/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.RandomFreeB2AAlt.Word

/-!
# Complete word observations at small widths

Evaluate each sharing and compare the sorted lists of wire values across all secrets.
-/

namespace MaskingTest.RandomFreeB2AAlt.Word

open Masking Masking.RandomFreeB2AAlt

private def check (k : Nat) : Bool := Id.run do
  let c := wordCircuit k
  let g := c.toGadget (wordInterp k)
  let rows := List.range (2^k)
  for i in rows do
    for j in rows do
      let a := BitVec.ofNat k i
      let b := BitVec.ofNat k j
      let ys := g.output (fun _ => ![a,b]) Fin.elim0 0
      if ys 0 + ys 1 != a ^^^ b || ys 1 != b then return false
  for w in (List.finRange c.inputCount).map Cslib.Circuits.Wire.input ++
      (List.finRange c.size).map Cslib.Circuits.Wire.gate do
    let values := fun s => (rows.map fun i =>
      let a := BitVec.ofNat k i
      (g.wire (some w) (fun _ => ![a, a ^^^ BitVec.ofNat k s]) Fin.elim0).toNat).mergeSort
    let base := values 0
    if !rows.all (fun s => values s == base) then return false
  return true

#guard (List.range 5).all check
#guard (List.range 17).all fun k =>
  let c := wordCircuit k
  MaskedCircuit.buildOk 1 2 2 1 0 (wordBody k) && c.randCount == 0 &&
    c.size == (if k == 0 then 1 else 2 + 15 * (k-1)) &&
    c.xorNonlinearCount == (if k == 0 then 0 else 1 + 6 * (k-1))

end MaskingTest.RandomFreeB2AAlt.Word
