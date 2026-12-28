/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.Refresh4.Checker

/-!
# Evaluation of the refresh gadgets

The checks agree with the theorem statements in `Masking.Explore.Refresh4`. A check with `linViolation`
or `distViolation` examines all pairs of a set of program wires and a set of output wires with the
permitted number of elements. These are evaluations, not proofs.
-/

namespace MaskingTest.Refresh4

open Masking Cslib.Circuits MaskingTest

/-! ### The gadget with 4 random words -/

#guard (ringRefresh 4 1).size == 8 && (ringRefresh 4 1).randCount == 4
#guard check1 (ringRefresh 4 8) xorL xorL 100
#guard [1, 2, 3, 4].all fun k => linSafe (ringRefresh 4 k) 3
-- The distribution checker: all sets of at most 3 probes, all inputs, all random values.
#guard (distViolation (ringRefresh 4 1) 3).isNone
#guard [1, 2].all fun k => linSafe (ringRefresh 5 k) 4

/-- The ring refresh with a different sequence of the gates: `y i = (x i ⊕ r i) ⊕ r (i - 1)`. No wire has
the sum of two random words. -/
def ringOther (n k : Nat) : Circ k n :=
  Netlist.circuit n n k
    ((List.range n).map (fun i => (.xor, [i, n + i])) ++
      (List.range n).map (fun i => (.xor, [2 * n + i, n + (i + n - 1) % n])))
    ((List.range n).map (3 * n + ·))

-- The sequence of the gates is important for 5 shares. The gadget `ringRefresh` computes
-- `r i ⊕ r (i - 1)` first, and it is 4-SNI. The other sequence is `(n - 1)`-SNI for 3 and 4 shares only.
#guard linSafe (ringOther 3 1) 2 && linSafe (ringOther 4 1) 3
#guard linViolation (ringOther 5 1) 4 matches .ok (some ([5, 13], [15, 19]))
#guard linDep 5 1 (forms (ringOther 5 1)) [5, 13, 15, 19] == [0, 3, 4]
-- For 6 shares, `ringRefresh` is not 5-SNI.
#guard linSafe (ringRefresh 3 1) 2 && linLeaks (ringRefresh 6 1) 5

/-! ### The gadget with 3 random words -/

#guard (fourRefresh 2).size == 18 && (fourRefresh 2).randCount == 3
#guard [1, 2, 3, 8, 32].all fun k => check1 (fourRefresh k) xorL xorL 100
#guard [2, 3, 4, 5, 6, 7, 8].all fun k => linSafe (fourRefresh k) 3
-- The number of the pairs `(P, O)` with at most 3 elements for `fourRefresh`.
#guard (probeSets 25 (outIds (fourRefresh 2)) 3).length == 4090
-- For one bit, the gadget is not 3-SNI. The first violation is one probe on the wire 18 and the output
-- shares on the wires 9 and 24.
#guard linViolation (fourRefresh 1) 3 matches .ok (some ([18], [9, 24]))
#guard distViolation (fourRefresh 1) 3 == some ([18], [9, 24])
-- For one bit, `lfsrStep` is the identity. The XOR of the three values is `x 1 ⊕ x 2 ⊕ x 3`. This parity
-- is the only information about the input. A simulator needs the three shares 1, 2, and 3, but only one
-- probe is available.
#guard linDep 4 1 (forms (fourRefresh 1)) [18, 9, 24] == [1, 2, 3]
#guard distDep 4 3 1 (valueTable (fourRefresh 1)) [18, 9, 24] == [1, 2, 3]
#guard (List.range (2 ^ 7)).all fun m =>
  let v := wireValues (fourRefresh 1) m
  v[18]! ^^^ v[9]! ^^^ v[24]! == v[1]! ^^^ v[2]! ^^^ v[3]!

/-- The wires of a circuit that do not use the input shares, by the connections of the gates. -/
def shareFree {k n : Nat} (c : Circ k n) : List Nat :=
  let inputs := (List.finRange c.inputCount).map Wire.input
  let gates := (List.finRange c.size).map Wire.gate
  ((inputs ++ gates).filter fun w => !c.usesShares w).map Wire.toId

-- In `fourRefresh`, each gate uses the input shares. In `wideRefresh`, the wires 4 to 45 do not use them.
#guard shareFree (fourRefresh 2) == [4, 5, 6]
#guard shareFree (wideRefresh 3) == (List.range 42).map (4 + ·)

/-- The distribution checker for `fourRefresh 2` on a selection of 120 triples. Each triple has a set `P`
of the wires 18 to 23 and a set `O` of the output wires 7, 8, 9, and 24, with `|P| + |O| = 3`. The check
does not examine the other wires (the inputs 0 to 6 and the gates 10 to 17), and it does not examine
sets with fewer than three elements. -/
def fourDist : Bool :=
  let T := valueTable (fourRefresh 2)
  (List.range 4).all fun p => (choose p [18, 19, 20, 21, 22, 23]).all fun P =>
    (choose (3 - p) [7, 8, 9, 24]).all fun O => (distDep 4 3 2 T (P ++ O)).length ≤ p

#guard fourDist

-- The number of the triples.
#guard ((List.range 4).map fun p =>
  (choose p [18, 19, 20, 21, 22, 23]).length * (choose (3 - p) [7, 8, 9, 24]).length).sum == 120

/-! ### The variant that computes the masks before it reads the shares -/

#guard (wideRefresh 3).size == 43 && (wideRefresh 3).randCount == 3
#guard [1, 2, 3, 8, 32].all fun k => check1 (wideRefresh k) xorL xorL 100
#guard [3, 4, 5].all fun k => linSafe (wideRefresh k) 3
#guard [1, 2].all fun k => linLeaks (wideRefresh k) 3

/-! ### Known gadgets of the library -/

-- The simple refresh with 3 random words is not 3-SNI. The refresh with 6 random words is 3-SNI.
#guard [1, 2].all fun k => linLeaks (refreshMasks 4 k) 3
#guard [1, 2].all fun k => linSafe (fullRefresh 4 k) 3

end MaskingTest.Refresh4
