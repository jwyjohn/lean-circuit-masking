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
#guard !decide (DependsOnShare (probe0 2) () 2)
-- The sets {0, 1} and {1, 2} contain all three shares, and no set contains the other. The
-- intersection lemma is false for these sets and one fixed secret.
#guard decide
  (SimulatableOn (secretDomain (xorEncoding 3 1) fun _ => 0) (probe0 2) fun _ => {0, 1})
#guard decide
  (SimulatableOn (secretDomain (xorEncoding 3 1) fun _ => 0) (probe0 2) fun _ => {1, 2})
#guard !decide (SimulatableOn (secretDomain (xorEncoding 3 1) fun _ => 0) (probe0 2) fun _ => {1})

/-- An encoding with three shares that is not solvable. The secret is `x 0 ⊕ x 1`. -/
def firstTwo : Encoding 3 (BitVec 1) := ⟨fun x => x 0 ^^^ x 1⟩

-- The intersection lemma needs a solvable encoding, also when share 2 is in neither set.
#guard !decide firstTwo.IsSolvable
#guard decide (SimulatableOn (secretDomain firstTwo fun _ => 0) (probe0 2) fun _ => {0})
#guard decide (SimulatableOn (secretDomain firstTwo fun _ => 0) (probe0 2) fun _ => {1})
#guard !decide (SimulatableOn (secretDomain firstTwo fun _ => 0) (probe0 2) fun _ => ∅)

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
-- The loose form does not give probing security for an encoding that is not private.
#guard decide (IsLooseNI (Gadget.wiring.{0, 0, 0} Unit 2 Bool) 1)
#guard !decide (IsProbingSecure (Gadget.wiring.{0, 0, 0} Unit 2 Bool) ⟨fun x => x 0⟩ 1)

/-! ### The largest order -/

-- The input wires of two Boolean shares are 1-probing secure and not 2-probing secure.
#guard decide (IsProbingSecure (Gadget.wiring.{0, 0, 0} Unit 2 (BitVec 1)) (xorEncoding 2 1) 1)
#guard !decide (IsProbingSecure (Gadget.wiring.{0, 0, 0} Unit 2 (BitVec 1)) (xorEncoding 2 1) 2)

-- The full refresh with two shares is 1-SNI and not 2-SNI.
#guard decide (IsSNI (gadget 1 (fullRefresh 2 1)) 1)
#guard !decide (IsSNI (gadget 1 (fullRefresh 2 1)) 2)

/-- An encoding with one share that decodes each share to `false`. -/
def alwaysFalse : Encoding 1 Bool := ⟨fun _ => false⟩

/-- A gadget with one input share and one output share. Its only wire has the value `false`. -/
def constFalse : Gadget Unit Unit 1 1 Bool Unit Unit := ⟨fun _ _ _ => false, fun _ _ => ()⟩

-- The bound on the order of SNI needs a sharing of each secret. With `alwaysFalse`, the gadget
-- `constFalse` computes the identity. It has one output share, and it is 1-SNI.
#guard decide (∀ x r, alwaysFalse.decode (constFalse.output x r ()) = alwaysFalse.decode (x ()))
#guard decide (IsSNI constFalse 1)
-- The share-wise XOR with two shares is PINI for the orders 1 and 3.
#guard decide (IsPINI (gadget 1 (xorGadget 2 1)) 1)
#guard decide (IsPINI (gadget 1 (xorGadget 2 1)) 3)

/-! ### Separations -/

#guard decide (IsNI (permGadget Unit (Equiv.swap (0 : Fin 2) 1) (BitVec 1)) 2)
#guard !decide (IsPINI (permGadget Unit (Equiv.swap (0 : Fin 2) 1) (BitVec 1)) 1)
#guard !decide (IsSNI (permGadget Unit (Equiv.swap (0 : Fin 2) 1) (BitVec 1)) 1)
#guard decide (IsPINI (permGadget Unit (1 : Equiv.Perm (Fin 2)) (BitVec 1)) 2)
-- Two shares: probing secure through the order 1, and not for the order 2. Not NI in the two forms.
#guard decide (IsProbingSecure (crossXor 0 1) (xorEncoding 2 1) 1)
#guard !decide (IsProbingSecure (crossXor 0 1) (xorEncoding 2 1) 2)
#guard !decide (IsNI (crossXor 0 1) 1)
#guard !decide (IsLooseNI (crossXor 0 1) 1)
-- Three shares: probing secure through the order 2, and not for the order 3.
#guard decide (IsProbingSecure (crossXor 1 1) (xorEncoding 3 1) 2)
#guard !decide (IsProbingSecure (crossXor 1 1) (xorEncoding 3 1) 3)

end MaskingTest
