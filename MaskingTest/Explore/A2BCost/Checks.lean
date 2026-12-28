/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# Checks of the A2B search and of the small A2B circuits

These are compiled evaluations. The input and secret tables use `(k,m) = (2,0), (2,1),
(2,2), (3,1), (4,0)`. The gate and security comparisons use `(1,1), (2,1), (3,1), (4,0)`.
They test one gate on the inputs. The security comparison also allows the secret as an
argument. The small searches check zero gates at widths zero and one, and four gates at
width two with one random word.
-/

namespace MaskingTest.A2BSearch

open Masking Cslib.Circuits

/-! ### The evaluator of the search -/

-- The tables from bit patterns agree with the tables computed point by point.
#guard Ctx.makeAgrees 2 0
#guard Ctx.makeAgrees 2 1
#guard Ctx.makeAgrees 2 2
#guard Ctx.makeAgrees 3 1
#guard Ctx.makeAgrees 4 0

-- On the circuit inputs, each candidate gate has the table that `Masking.wordInterp` gives.
#guard opsAgree 1 1
#guard opsAgree 2 1
#guard opsAgree 3 1
#guard opsAgree 4 0

-- The security comparison includes the secret as a possible argument.
#guard secureAgrees 1 1
#guard secureAgrees 2 1
#guard secureAgrees 3 1
#guard secureAgrees 4 0

/-! ### The circuits -/

-- The circuit of `Masking.Explore.A2BCost.Small` (there the kernel checks it).
#guard libCheck 2 a2bTwoBit
#guard !decide (Implements ((a2bTwoBit.circuit 3).toGadget (wordInterp 3))
  (addEncoding 2 (BitVec 3)) (xorEncoding 2 3) id)
#guard !decide (Implements ((a2bTwoBit.circuit 4).toGadget (wordInterp 4))
  (addEncoding 2 (BitVec 4)) (xorEncoding 2 4) id)

#guard (a2bTwoBitNoRand.circuit 2).size == 6
#guard libCheck 2 a2bTwoBitNoRand
#guard decide (IsProbingSecure ((a2bTwoBitNoRand.circuit 2).toGadget (wordInterp 2))
  (addEncoding 2 (BitVec 2)) 1)
#guard !decide (Implements ((a2bTwoBitNoRand.circuit 3).toGadget (wordInterp 3))
  (addEncoding 2 (BitVec 3)) (xorEncoding 2 3) id)

-- Direct input wires give a secure conversion for k ≤ 1.
#guard libCheck 0 ⟨0, [], (0, 1)⟩
#guard libCheck 1 ⟨0, [], (0, 1)⟩
#guard !decide (Implements ((a2bWires 2).toGadget (wordInterp 2))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) id)

-- An invalid instruction clears the flag even when the surviving gates are correct.
private def wrongArity : UniformA2B := { a2bTwoBit with gates := (.xor, [0]) :: a2bTwoBit.gates }
#guard !MaskedCircuit.buildOk 1 2 2 1 wrongArity.randCount (wrongArity.body 2)
#guard (wrongArity.circuit 2).size == 4
#guard decide (Implements ((wrongArity.circuit 2).toGadget (wordInterp 2))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) id)

-- The output sum and zero give correctness and fail the probing-security test.
private def sumZero : UniformA2B := ⟨0, [(.add, [0, 1]), (.const 0, [])], (2, 3)⟩
#guard decide (Implements ((sumZero.circuit 2).toGadget (wordInterp 2))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) id)
#guard decide (Implements ((sumZero.circuit 4).toGadget (wordInterp 4))
  (addEncoding 2 (BitVec 4)) (xorEncoding 2 4) id)
#guard !decide (IsProbingSecure ((sumZero.circuit 2).toGadget (wordInterp 2))
  (addEncoding 2 (BitVec 2)) 1)
#guard !decide (IsProbingSecure ((sumZero.circuit 4).toGadget (wordInterp 4))
  (addEncoding 2 (BitVec 4)) 1)

/-! ### The analogue of the B2A function of Goubin -/

-- The function `r ↦ (A + r) ⊕ r` is XOR-affine in `r` for `k = 2` and each `A`. For `k = 3`
-- and `k = 4` it is not XOR-affine for `A = 1`.
#guard decide (∀ a : BitVec 2, IsXorAffine (fun r : BitVec 2 => (a + r) ^^^ r))
#guard !decide (IsXorAffine (fun r : BitVec 3 => (1 + r) ^^^ r))
#guard !decide (IsXorAffine (fun r : BitVec 4 => (1 + r) ^^^ r))

/-! ### A small search -/

#eval expect 0 0 0 (some 0)
#eval expect 1 0 0 (some 0)
#eval expect 1 0 2 (some 0)
#eval expect 2 1 4 (some 4)

end MaskingTest.A2BSearch
