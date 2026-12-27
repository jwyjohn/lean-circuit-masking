/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.Refresh4.Checker

/-!
# Evaluation of the refresh gadgets

The checks agree with the theorem statements in `Masking.Explore.Refresh4`. A check with the
linear checker examines all sets of probes. These are evaluations, not proofs.
-/

namespace MaskingTest.Refresh4

open Masking Cslib.Circuits MaskingTest

/-! ### The gadget with 4 random words -/

#guard (ringRefresh 4 1).size == 8 && (ringRefresh 4 1).randCount == 4
#guard check1 (ringRefresh 4 8) xorL xorL 100
#guard [1, 2, 3, 4].all fun k => (linViolation (ringRefresh 4 k) 3).isNone
-- The distribution checker: all sets of at most 3 probes, all inputs, all random values.
#guard (distViolation (ringRefresh 4 1) 3).isNone
#guard [1, 2].all fun k => (linViolation (ringRefresh 5 k) 4).isNone

/-! ### The gadget with 3 random words -/

#guard (fourRefresh 2).size == 18 && (fourRefresh 2).randCount == 3
#guard [1, 2, 3, 8, 32].all fun k => check1 (fourRefresh k) xorL xorL 100
#guard [2, 3, 4, 5, 6, 7, 8].all fun k => (linViolation (fourRefresh k) 3).isNone
-- For one bit, the gadget is not 3-SNI. One probe and two output shares give two input shares.
#guard linViolation (fourRefresh 1) 3 == some ([18], [9, 24])
#guard distViolation (fourRefresh 1) 3 == some ([18], [9, 24])

/-- The distribution checker for the wires 18 to 23 of `fourRefresh 2` and the output shares. These
are all wires that are not a function of one share or of one output share. -/
def fourDist : Bool :=
  let T := valueTable (fourRefresh 2)
  (List.range 4).all fun p => (choose p [18, 19, 20, 21, 22, 23]).all fun P =>
    (choose (3 - p) [7, 8, 9, 24]).all fun O => (distDep 4 3 2 T (P ++ O)).length ≤ p

#guard fourDist

/-! ### The variant with masks that do not use the shares -/

#guard (wideRefresh 3).size == 43 && (wideRefresh 3).randCount == 3
#guard [1, 2, 3, 8, 32].all fun k => check1 (wideRefresh k) xorL xorL 100
#guard [3, 4, 5].all fun k => (linViolation (wideRefresh k) 3).isNone
#guard [1, 2].all fun k => (linViolation (wideRefresh k) 3).isSome

/-! ### Known gadgets of the library -/

-- The simple refresh with 3 random words is not 3-SNI. The refresh with 6 random words is 3-SNI.
#guard [1, 2].all fun k => (linViolation (refreshMasks 4 k) 3).isSome
#guard [1, 2].all fun k => (linViolation (fullRefresh 4 k) 3).isNone

end MaskingTest.Refresh4
