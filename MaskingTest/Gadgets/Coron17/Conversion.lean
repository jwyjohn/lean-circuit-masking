/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util
import Masking.Gadgets.Coron17.Program

/-!
# Checks of the conversion of Coron (CHES 2017)

The build flag, the gate count, the number of random values, and the outputs on pseudo-random
inputs. The module `MaskingTest.Gadgets.Coron17.Security` has the checks of the security notions.
-/

namespace MaskingTest.Coron17

open Masking Cslib.Circuits

/-! ### Build flags and costs -/

#guard (List.range 8).all fun n =>
  MaskedCircuit.buildOk 1 n n 1 (coronRand n) (coronB2ABody n 4) &&
    (coronB2A n 4).size == coronGates n + 1 && (coronB2A n 4).randCount == coronRand n

-- The relation between the gate count of the program `coronCM` and the operation count.
#guard (List.range 12).all fun n => coronGates n + coronRand n + coronSelect n == coronOps n

-- The same relation for the full circuit, which has one more gate.
#guard (List.range 8).all fun n =>
  (coronB2A n 4).size + coronRand n + coronSelect n == coronOps n + 1

-- The operation counts and the random counts of Tables 2 and 3 of Bettale, Coron and Zeitoun.
#guard [3, 4, 5, 6, 7, 9, 11, 13].map coronOps =
  [55, 155, 367, 803, 1687, 7039, 28519, 114511]
#guard [2, 3, 4, 5, 6, 7, 9, 11, 13].map coronRand =
  [2, 11, 32, 77, 170, 359, 1505, 6107, 24533]

/-! ### Outputs on pseudo-random inputs -/

#guard (List.range 7).all fun n => check1 (coronB2A n 5) xorL addL 25
#guard (List.range 6).all fun n => check1 (coronB2A n 1) xorL addL 25
#guard (List.range 6).all fun n => check1 (coronB2A n 8) xorL addL 25

end MaskingTest.Coron17
