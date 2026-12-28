/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Gadgets.KoggeStone.Circuit
import MaskingTest.Util

/-!
# Evaluation of the conversion with logarithmic cost

These checks are evaluations. They are not proofs.

The function `leakingGates` counts the values of each gate over all sharings and all random words.
A gate leaks when the counts for a secret are different from the counts for the secret zero.
This check does not use the proofs of the library.
-/

namespace MaskingTest.KoggeStone

open Masking Cslib.Circuits MaskingTest

/-- The gates that leak, for the word size `k`. -/
def leakingGates (k : ℕ) : List ℕ :=
  let st := (ksA2BBody k).run'.2
  let q := 2 ^ k
  let counts (x : ℕ) : Array (Array ℕ) := Id.run do
    let mut h := Array.replicate st.size (Array.replicate q 0)
    for r in [0:q] do
      for s in [0:q] do
        for t in [0:q] do
          for u in [0:q] do
            let inp : Fin (1 * 2 + 3) → BitVec k := fun i =>
              BitVec.ofNat k ([x + q - r, r, s, t, u].getD i.val 0)
            let vs := st.program.foldl (fun (acc : Array (BitVec k)) line =>
              acc.push (wordInterp k line.op (fun i =>
                match line.wires i with
                | .input a => inp a
                | .gate j => acc.getD j.val 0))) #[]
            for j in [0:st.size] do
              h := h.modify j (·.modify (vs.getD j 0).toNat (· + 1))
    return h
  -- One table of counts for each secret. All gates use the same tables.
  let cs := (List.range q).map counts
  let h0 := cs.headD #[]
  (List.range st.size).filter fun j => cs.any fun h => h.getD j #[] != h0.getD j #[]

/- The builder finds no error. -/
#guard (fromTo 0 40).all fun k => MaskedCircuit.buildOk 1 2 2 1 3 (ksA2BBody k)

/- The cost for the word sizes 8, 16, 32, and 64, and the cost of Goubin's conversion. -/
#guard [8, 16, 32, 64].map (fun k => (ksA2B k).size) == [81, 109, 137, 165]
#guard [8, 16, 32, 64].map (fun k => (ksA2B k).xorNonlinearCount) == [22, 30, 38, 46]
#guard [8, 16, 32, 64].map (fun k => (goubinA2B k).size) == [45, 85, 165, 325]

/- The formula `5 * k + 5` for Goubin's conversion does not apply to the word size 0. -/
#guard (goubinA2B 0).size == 10

/- The number of AND gates is equal to the number of gates that are not XOR-affine. -/
#guard (fromTo 0 40).all fun k =>
  (ksA2B k).countOps (fun op => decide (op = WordOp.and)) == (ksA2B k).xorNonlinearCount

/- The conversion gives the correct result on pseudo-random inputs. -/
#guard (fromTo 0 34).all fun k => check1 (ksA2B k) addL xorL 20

/- No gate leaks for the word sizes 1 and 2. -/
#guard leakingGates 1 == []
#guard leakingGates 2 == []

end MaskingTest.KoggeStone
