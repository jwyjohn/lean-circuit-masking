/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Gadgets.TableA2B.Cost

/-!
# Evaluation of the table-based conversions

These checks are evaluations. They are not proofs.

For each secret, the function `leaks` counts the values of each wire over all sharings and all
random words. A wire leaks when the counts for a secret are different from the counts for the
secret zero. This check does not use the proofs of the library.
-/

namespace MaskingTest.TableA2B

open Masking Cslib.Circuits

/-- The values of all wires for an input vector. The input wires come first. -/
def wires {K d N g : ℕ} (p : Program (tableSignature K d) N g) (inp : Fin N → BitVec K) :
    Array (BitVec K) :=
  p.foldl (fun acc line =>
    acc.push (tableInterp K d line.op (fun i => acc.getD (Wire.toId (line.wires i)) 0)))
    (Array.ofFn inp)

/-- The first component is true when all outputs are correct. The second component is the list of
the wires that leak. -/
def leaks {K d r : ℕ} (body : BuildM (tableSignature K d) (1 * 2 + r) (List (List WireId))) :
    Bool × List ℕ :=
  let st := body.run'.2
  let q := 2 ^ K
  let out := body.run'.1.getD 0 []
  let run (x : ℕ) : Bool × Array (Array ℕ) := Id.run do
    let mut ok := true
    let mut h := Array.replicate (2 + r + st.size) (Array.replicate q 0)
    for b in [0:q] do
      for w in [0:q ^ r] do
        let inp : Fin (1 * 2 + r) → BitVec K := fun i =>
          if i.val = 0 then BitVec.ofNat K (x + q - b) else if i.val = 1 then BitVec.ofNat K b
          else BitVec.ofNat K (w / q ^ (i.val - 2))
        let vs := wires st.program inp
        ok := ok && (out.foldl (fun a i => a ^^^ vs.getD i 0) 0).toNat == x
        for j in [0:vs.size] do
          h := h.modify j (·.modify (vs.getD j 0).toNat (· + 1))
    return (ok, h)
  let rs := (List.range q).map run
  let h0 := (run 0).2
  (rs.all (·.1), (List.range (2 + r + st.size)).filter fun j =>
    rs.any fun x => x.2.getD j #[] != h0.getD j #[])

/-! ### The one-table version of the method of Coron and Tchulkine -/

#guard (List.range 4).all fun c => (List.range 5).all fun n =>
  MaskedCircuit.buildOk 1 2 2 1 1 (ctA2BBody c n)

#guard (List.range 4).all fun c => (List.range 4).all fun n =>
  (ctA2B c (n + 1)).size == 3 * 2 ^ c + 19 * (n + 1) + 5

/- The formula for one or more chunks does not apply to zero chunks. -/
#guard (ctA2B 1 0).size == 13

/- The number of lookups, and the cost for 32 bits when a lookup has the price 10. -/
#guard (List.range 4).all fun c => (List.range 5).all fun n =>
  (ctA2B c n).countOps (fun op => op.isLookup) == n
#guard (ctA2B 4 8).weightedSize (tableCost 10) == 197 + 8 * 10

#guard leaks (ctA2BBody 1 1) == (true, [])
#guard leaks (ctA2BBody 1 2) == (true, [])
#guard leaks (ctA2BBody 1 3) == (true, [])
#guard leaks (ctA2BBody 2 1) == (true, [])
#guard leaks (ctA2BBody 2 2) == (true, [])

/-! ### The "new method" of Debraize -/

#guard (List.range 3).all fun c => (List.range 5).all fun n =>
  MaskedCircuit.buildOk 1 2 2 1 2 (debraizeA2BBody c n)

#guard (List.range 2).all fun c => (List.range 3).all fun n =>
  (debraizeA2B (c + 1) (n + 2)).size == 6 * 2 ^ (c + 2) + 17 * (n + 2) + 9

#guard (debraizeA2B 4 8).weightedSize (tableCost 10) == 329 + 8 * 10

/- For `c = 1`, the circuit is correct for two and three chunks, but some wires leak. -/
#guard leaks (debraizeA2BBody 1 2) == (true, [56, 58, 59, 61])
#guard leaks (debraizeA2BBody 1 3) == (true, [58, 60, 61, 63, 73, 75, 76, 78])

/- For `c = 1` and one chunk, a word has one bit. It cannot hold the address of the table, which has
two bits. The circuit is not correct. -/
#guard (leaks (debraizeA2BBody 1 1)).1 == false

end MaskingTest.TableA2B
