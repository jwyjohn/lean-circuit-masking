/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.A2BCostAlt.SerialProof

/-!
# Evaluation of the carry circuit with shared products

Each triple in `check` covers the entire sum. Check both shares on every input and
compare the multiset of values on each wire at every secret with that at zero.
For the selected parameters check the size and a full carry chain at each listed width.
-/

namespace MaskingTest.A2BCostAlt.Reuse

open Masking Masking.A2BCostAlt.Reuse

private def check (k e m expected : ℕ) : Bool :=
  let c := circuit k e m
  let words := (List.range (2 ^ k)).map (BitVec.ofNat k)
  let samples := words.product words
  let rows := fun (x : BitVec k) (i : ℕ) =>
    (samples.map fun (r, γ) =>
      (c.wireValue (wordInterp k) (fun _ => ![x - r, r]) (fun _ => γ)
        (resolve c.inputCount c.size i)).toNat).mergeSort
  MaskedCircuit.buildOk 1 2 2 1 1 (body k e m) &&
    c.size == expected && expected == cost e m && c.randCount == 1 &&
    c.countOps A2BCostAlt.arithmetic == 0 &&
    (words.all fun x => samples.all fun (r, γ) =>
      let out := (c.toGadget (wordInterp k)).output (fun _ => ![x - r, r]) (fun _ => γ) 0
      out 1 == r && out 0 == (x ^^^ r)) &&
    ((List.range (c.inputCount + c.size)).all fun i =>
      let ref := rows 0 i
      words.all fun x => rows x i == ref)

#guard check 2 0 0 9
#guard check 3 0 1 18
#guard check 3 1 1 31
#guard check 4 2 1 47

private def selected (k expected : ℕ) : Bool :=
  let c := A2BCostAlt.reuse k
  let out := (c.toGadget (wordInterp k)).output (fun _ => ![BitVec.allOnes k, 1])
    (fun _ => BitVec.ofNat k 0x5a5a5a5a) 0
  c.size == expected && c.randCount == (if k ≤ 1 then 0 else 1) &&
    c.countOps A2BCostAlt.arithmetic == 0 && out 0 == 1 && out 1 == 1

#guard [7, 8, 9, 10, 32].map exponent == [0, 1, 1, 1, 3]
#guard [(0,0), (1,0), (2,9), (3,18), (7,38), (8,41), (9,46), (10,46),
  (16,61), (32,78), (64,94), (128,110), (256,126)].all fun (k, g) => selected k g

end MaskingTest.A2BCostAlt.Reuse
