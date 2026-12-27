/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Instances of the results for concrete parameters

These examples are proofs. They show that the general theorems have instances for the usual
parameters. The axiom lists must contain `propext`, `Classical.choice`, and `Quot.sound` only.
-/

namespace MaskingTest.TableA2B

open Masking

/-- The conversion with the Kogge-Stone recursion for 32 bits. -/
example : IsProbingSecure ((ksA2B 32).toGadget (wordInterp 32)) (addEncoding 2 (BitVec 32)) 1 :=
  ksA2B_isProbingSecure 32

/-- The corrected method of Coron and Tchulkine for 32 bits, with 8 chunks of 4 bits. -/
example : IsProbingSecure ((ctA2B 4 8).toGadget (tableInterp (4 * 8) 4))
    (addEncoding 2 (BitVec (4 * 8))) 1 :=
  ctA2B_isProbingSecure 4 8

/-- The smallest instance of the flaw: two chunks of one bit. -/
example : ¬ IsProbingSecure ((debraizeA2B 1 2).toGadget (tableInterp (1 * 2) (1 + 1)))
    (addEncoding 2 (BitVec (1 * 2))) 1 :=
  debraizeA2B_not_isProbingSecure 1 2 (by decide) (by decide)

/-- The flaw for 32 bits, with 8 chunks of 4 bits. -/
example : ¬ IsProbingSecure ((debraizeA2B 4 8).toGadget (tableInterp (4 * 8) (4 + 1)))
    (addEncoding 2 (BitVec (4 * 8))) 1 :=
  debraizeA2B_not_isProbingSecure 4 8 (by decide) (by decide)

/-- The circuit with the flaw is a correct conversion. -/
example : Implements ((debraizeA2B 4 8).toGadget (tableInterp (4 * 8) (4 + 1)))
    (addEncoding 2 (BitVec (4 * 8))) (xorEncoding 2 (4 * 8)) (fun s => s) :=
  debraizeA2B_implements 4 8 (by decide) (by decide)

/-- info: 'Masking.ksA2B_isProbingSecure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ksA2B_isProbingSecure

/-- info: 'Masking.ctA2B_isProbingSecure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ctA2B_isProbingSecure

/--
info: 'Masking.debraizeA2B_not_isProbingSecure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms debraizeA2B_not_isProbingSecure

/-- info: 'Masking.debraizeA2B_implements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms debraizeA2B_implements

end MaskingTest.TableA2B
