/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.A2BCostAlt.Bounds

/-!
# Evaluation of the masked carry circuit

For a fixed secret we enumerate all pairs of the second share and the fresh word.
Sorting the observations preserves multiplicities. We compare each wire separately
with its observations at secret zero. For every sample we check both full
output shares against the carry recursion. We also compare the low
`min k (2 + m * 2 ^ e)` decoded bits with the sum. This covers the full sum
for six triples and the low two bits for `(4,0,0)`.
-/

namespace MaskingTest.A2BCostAlt

open Masking Masking.A2BCostAlt

private def check (k e m : ℕ) : Bool :=
  let c := circuit k e m
  let words := (List.range (2 ^ k)).map (BitVec.ofNat k)
  let samples := words.product words
  let rows := fun (x : BitVec k) (i : ℕ) =>
    (samples.map fun (r, γ) =>
      (c.wireValue (wordInterp k) (fun _ => ![x - r, r]) (fun _ => γ)
        (resolve c.inputCount c.size i)).toNat).mergeSort
  let w := 2 + m * 2 ^ e
  MaskedCircuit.buildOk 1 2 2 1 1 (body k e m) &&
    c.size == 13 + 16 * e + 5 * m && c.xorNonlinearCount == 4 + 6 * e + 2 * m &&
    c.randCount == 1 &&
    (words.all fun x => samples.all fun (r, γ) =>
      let out := (c.toGadget (wordInterp k)).output (fun _ => ![x - r, r]) (fun _ => γ) 0
      out 1 == r && out 0 == ((x - r) ^^^ goubinU (x - r) r (m * 2 ^ e + 1)) &&
        ((out 0 ^^^ out 1).setWidth (min k w) == x.setWidth (min k w))) &&
    ((List.range (c.inputCount + c.size)).all fun i =>
      let ref := rows 0 i
      words.all fun x => rows x i == ref)

#guard check 0 0 0
#guard check 1 0 0
#guard check 2 0 0
#guard check 3 0 1
#guard check 3 2 1
#guard check 4 0 0
#guard check 4 1 1

#guard
  let out := ((circuit 4 0 0).toGadget (wordInterp 4)).output (fun _ => ![15,1]) (fun _ => 0) 0
  out 0 == 13 && out 1 == 1 && (out 0 ^^^ out 1) == 12

#guard [8, 16, 32, 64, 128, 256].map (fun k => (conversion k).size) ==
  [43, 64, 81, 97, 113, 129]

private def fullChain (k : ℕ) : Bool :=
  let c := conversion k
  let out := (c.toGadget (wordInterp k)).output (fun _ => ![BitVec.allOnes k, 1])
    (fun _ => BitVec.ofNat k 0x5a5a5a5a) 0
  out 0 == 1 && out 1 == 1

#guard [8, 16, 32, 64, 128, 256].all fullChain

/-- At width four and exponent zero, compare the lists of secrets that decode
correctly for all masks and for the single pair `(allOnes, 0)`. -/
private def restricted (m : ℕ) (expected : ℕ) : Bool :=
  let words := (List.range 16).map (BitVec.ofNat 4)
  let c := circuit 4 0 m
  let correct := fun (x r γ : BitVec 4) =>
    let out := (c.toGadget (wordInterp 4)).output (fun _ => ![x-r,r]) (fun _ => γ) 0
    (out 0 ^^^ out 1) == x
  let allMasks := words.filter fun x => words.all fun r => words.all (correct x r)
  allMasks.length == expected && allMasks == words.filter (fun x => correct x (-1) 0)

#guard restricted 0 8
#guard restricted 1 14

end MaskingTest.A2BCostAlt
