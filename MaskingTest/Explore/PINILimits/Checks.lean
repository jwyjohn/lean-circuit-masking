/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.OneBit
import Masking.Explore.PINILimits.Relation
import Masking.Gadgets.Goubin

/-!
# Checks for the limits of PINI conversions

The `example` declarations instantiate kernel proofs for three shares.
The `#guard` commands evaluate decision procedures on small parameters.

The checks have three purposes.

* The gadgets of `Masking.Explore.PINILimits.Tight` and `Masking.Explore.PINILimits.OneBit` have the
  stated properties on small parameters.
* The conditions of the theorems are necessary on small parameters.
* The structure theorem `Masking.PINILimits.evenInvariant_outputs_b2a` holds for a PINI circuit of
  the tree and fails for a circuit of the tree that is not PINI.
-/

namespace MaskingTest.PINILimits

open Masking Masking.PINILimits Cslib.Circuits

/-! ### The conversions with even masks: two shares of two bits, two random values -/

#guard decide (Implements (evenMaskB2A 1 2) (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) fun s => s)
#guard decide (IsPINI (evenMaskB2A 1 2) 1)
#guard Fintype.card (Fin 1 → EvenWord 2) = 2

-- The conversion has less than `2 ^ k = 4` random values. Thus it is not 1-SNI.
#guard !decide (IsSNI (evenMaskB2A 1 2) 1)

#guard decide (Implements (evenMaskA2B 1 2) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) fun s => s)
#guard decide (IsPINI (evenMaskA2B 1 2) 1)
#guard !decide (IsSNI (evenMaskA2B 1 2) 1)

/-! ### Three shares of two bits, order two, four random values -/

#guard decide (Implements (evenMaskB2A 2 2) (xorEncoding 3 2) (addEncoding 3 (BitVec 2)) fun s => s)
example : IsPINI (evenMaskB2A 2 2) 2 := evenMaskB2A_isPINI 2 2 2
#guard decide (Implements (evenMaskA2B 2 2) (addEncoding 3 (BitVec 2)) (xorEncoding 3 2) fun s => s)
example : IsPINI (evenMaskA2B 2 2) 2 := evenMaskA2B_isPINI 2 2 2
#guard Fintype.card (Fin 2 → EvenWord 2) = 4

/-! ### One mask with three shares: order one, not order two -/

example : IsPINI (evenMaskB2AAt (show 1 ≤ 2 by decide) 2) 1 :=
  evenMaskB2AAt_isPINI (by decide) 2
#guard !decide (IsPINI (evenMaskB2AAt (show 1 ≤ 2 by decide) 2) 2)
example : IsPINI (evenMaskA2BAt (show 1 ≤ 2 by decide) 2) 1 :=
  evenMaskA2BAt_isPINI (by decide) 2
#guard !decide (IsPINI (evenMaskA2BAt (show 1 ≤ 2 by decide) 2) 2)

-- For an order `t < n` the structure theorem of the order `n` is false: the output share 2 is the
-- input share 2, and its distribution is not invariant under the addition of an even word.
#guard decide (∀ x r, (evenMaskB2AAt (show 1 ≤ 2 by decide) 2).output x r 0 2 = x 0 2)
#guard !decide (EvenInvariant fun r (l : Fin 2) =>
  (evenMaskB2AAt (show 1 ≤ 2 by decide) 2).output (fun _ _ => 0) r 0 l.succ)

/-! ### The arithmetic to Boolean conversion with one random bit -/

#guard decide (Implements (oneBitA2B 1 2) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) fun s => s)
#guard decide (IsPINI (oneBitA2B 1 2) 1)
#guard decide (Implements (oneBitA2B 2 3) (addEncoding 3 (BitVec 3)) (xorEncoding 3 3) fun s => s)
example : IsPINI (oneBitA2B 2 3) 1 := oneBitA2B_isPINI (by decide)

-- The condition `k ≤ n + 1` of `oneBitA2B_isPINI` is necessary for two shares of three bits.
#guard !decide (IsPINI (oneBitA2B 1 3) 1)

-- With three shares of two bits, order two needs at least four random values.
#guard !decide (IsPINI (oneBitA2B 2 2) 2)

/-! ### The structure theorem on circuits of the tree -/

-- The 1-SNI circuit with one random word is PINI. Its output share 1 is even-invariant.
#guard decide (EvenInvariant fun r (l : Fin 1) =>
  ((goubinB2AOneRand 2).toGadget (wordInterp 2)).output (fun _ _ => 1) r 0 l.succ)
#guard decide (EvenInvariant fun r (l : Fin 1) =>
  ((goubinA2BOneRand 2).toGadget (wordInterp 2)).output (fun _ _ => 1) r 0 l.succ)

-- The circuit of Goubin is not 1-PINI for two bits. Its output share 1 is the input share 1.
#guard !decide (EvenInvariant fun r (l : Fin 1) =>
  ((goubinB2A 2).toGadget (wordInterp 2)).output (fun _ _ => 1) r 0 l.succ)

-- An output share of a PINI conversion can be uniform on all words. Thus the lowest bit of an output
-- share is not always a function of the input share with the same index.
#guard decide (IsUniform fun r =>
  ((goubinB2AOneRand 2).toGadget (wordInterp 2)).output (fun _ _ => 0) r 0 1)

/-! ### PINI and SNI -/

#guard decide (OutputsFree ((goubinB2AOneRand 1).toGadget (wordInterp 1)) 1)
#guard !decide (OutputsFree (evenMaskB2A 1 2) 1)
#guard decide (IsSNI (freshOutputs 2 Bool) 2)
#guard !decide (ProbesAvoidOutputs (freshOutputs 2 Bool) 2)

end MaskingTest.PINILimits
