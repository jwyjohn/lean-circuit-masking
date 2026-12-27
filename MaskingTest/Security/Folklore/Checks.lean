/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks of the statements in `Masking.Security.Folklore`

Each check uses the exhaustive decision procedure of a notion on a very small gadget.
The compiler evaluates each check. A check is not a proof in the kernel.
The checks do not use the theorems of `Masking.Security.Folklore`. They examine the definitions and
the statements. The file `MaskingTest.Security.Folklore.FanOut` has the checks of the fan-out.

This file is not a part of the default build. Use `lake build MaskingTest.Security.Folklore.Checks`.
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-! ### The intersection lemma -/

/-- A probe on share 0 of one input with `n + 1` shares on one bit. -/
def probe0 (n : Nat) : (Unit → Fin (n + 1) → BitVec 1) → Unit → BitVec 1 := fun x _ => x () 0

-- For the sharings of one fixed secret, the intersection lemma is false.
#guard decide (SimulatableOn (secretDomain (xorEncoding 2 1) fun _ => 0) (probe0 1) fun _ => {0})
#guard decide (SimulatableOn (secretDomain (xorEncoding 2 1) fun _ => 0) (probe0 1) fun _ => {1})
#guard !decide (SimulatableOn (secretDomain (xorEncoding 2 1) fun _ => 0) (probe0 1) fun _ => ∅)
#guard decide (SimulatableOn (secretDomain (xorEncoding 3 1) fun _ => 1) (probe0 2) fun _ => {0})
#guard decide
  (SimulatableOn (secretDomain (xorEncoding 3 1) fun _ => 1) (probe0 2) fun _ => {1, 2})
#guard !decide (SimulatableOn (secretDomain (xorEncoding 3 1) fun _ => 1) (probe0 2) fun _ => ∅)
-- On the full domain, the shares {1, 2} are not a simulation set.
#guard !decide (Simulatable (probe0 2) fun _ => {1, 2})
-- The observation depends on share 0 only.
#guard decide (DependsOnShare (probe0 2) () 0)
#guard !decide (DependsOnShare (probe0 2) () 1)

/-! ### The loose form and the tight form of non-interference -/

-- Three shares, one wire `x 0 ⊕ x 1`, no wires for the input shares.
#guard decide (IsLooseNI (partialXor ({0, 1} : Finset (Fin 3)) 1) 2)
#guard !decide (IsLooseNI (partialXor ({0, 1} : Finset (Fin 3)) 1) 1)
#guard !decide (IsNI (partialXor ({0, 1} : Finset (Fin 3)) 1) 2)
#guard !decide (partialXor ({0, 1} : Finset (Fin 3)) 1).InputsProbeable
-- With wires for the input shares, the loose form is false for the order two.
#guard decide (partialXor ({0, 1} : Finset (Fin 3)) 1).withInputs.InputsProbeable
#guard !decide (IsLooseNI (partialXor ({0, 1} : Finset (Fin 3)) 1).withInputs 2)
-- For the order `t = n`, the loose form is true and the tight form is false.
#guard decide (IsLooseNI (partialXor (Finset.univ : Finset (Fin 2)) 1).withInputs 2)
#guard !decide (IsNI (partialXor (Finset.univ : Finset (Fin 2)) 1).withInputs 2)

/-! ### The largest order -/

-- The full refresh with two shares is 1-SNI and not 2-SNI.
#guard decide (IsSNI (gadget 1 (fullRefresh 2 1)) 1)
#guard !decide (IsSNI (gadget 1 (fullRefresh 2 1)) 2)
-- The share-wise XOR with two shares is PINI for the orders 1 and 3.
#guard decide (IsPINI (gadget 1 (xorGadget 2 1)) 1)
#guard decide (IsPINI (gadget 1 (xorGadget 2 1)) 3)

/-! ### Separations -/

#guard decide (IsNI (permGadget Unit (Equiv.swap (0 : Fin 2) 1) (BitVec 1)) 2)
#guard !decide (IsPINI (permGadget Unit (Equiv.swap (0 : Fin 2) 1) (BitVec 1)) 1)
#guard !decide (IsSNI (permGadget Unit (Equiv.swap (0 : Fin 2) 1) (BitVec 1)) 1)
#guard decide (IsPINI (permGadget Unit (1 : Equiv.Perm (Fin 2)) (BitVec 1)) 2)
-- Two shares: probing secure for the order 1 only, and not NI.
#guard decide (IsProbingSecure (crossXor 0 1) (xorEncoding 2 1) 1)
#guard !decide (IsProbingSecure (crossXor 0 1) (xorEncoding 2 1) 2)
#guard !decide (IsNI (crossXor 0 1) 1)
-- Three shares: probing secure for the order 2 only.
#guard decide (IsProbingSecure (crossXor 1 1) (xorEncoding 3 1) 2)
#guard !decide (IsProbingSecure (crossXor 1 1) (xorEncoding 3 1) 3)

end MaskingTest
