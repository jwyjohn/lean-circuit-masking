/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.A2BCostAlt.Serial

/-! # Exhaustive evaluations of the serial conversion -/

namespace MaskingTest.A2BCostAlt.Serial

open Masking Masking.A2BCostAlt.Serial

private def check (k : ℕ) : Bool :=
  let c := circuit k
  let words := (List.range (2 ^ k)).map (BitVec.ofNat k)
  let rows := fun (x : BitVec k) (i : ℕ) =>
    (words.map fun r =>
      (c.wireValue (wordInterp k) (fun _ => ![x - r, r]) (fun _ => 0)
        (resolve c.inputCount c.size i)).toNat).mergeSort
  MaskedCircuit.buildOk 1 2 2 1 0 (body k) && c.size == 3 + 14 * (k - 1) && c.randCount == 0 &&
    (words.all fun x => words.all fun r =>
      let out := (c.toGadget (wordInterp k)).output (fun _ => ![x - r, r]) (fun _ => 0) 0
      out 1 == r && out 0 == x ^^^ r) &&
    ((List.range (c.inputCount + c.size)).all fun i =>
      let ref := rows 0 i
      words.all fun x => rows x i == ref)

#guard (List.range 6).all check

private def checkLow (k m : ℕ) : Bool :=
  let c := low k m
  let words := (List.range (2 ^ k)).map (BitVec.ofNat k)
  let cut := fun w : BitVec k => (w.setWidth (m+1)).setWidth k
  MaskedCircuit.buildOk 1 2 2 1 0 (lowBody k m) && c.size == 5 + 14 * m && c.randCount == 0 &&
    (words.all fun x => words.all fun r =>
      let out := (c.toGadget (wordInterp k)).output (fun _ => ![x - r, r]) (fun _ => 0) 0
      out 1 == cut r && out 0 == cut (x ^^^ r) && (out 0 ^^^ out 1) == cut x)

#guard (List.range 6).all fun k => (List.range k).all (checkLow k)

#guard (List.range 2).all fun k =>
  (forward k).size == 0 && (forward k).randCount == 0 &&
  decide (Implements ((forward k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
    (xorEncoding 2 k) (fun s => s)) &&
  decide (IsProbingSecure ((forward k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1)

end MaskingTest.A2BCostAlt.Serial
