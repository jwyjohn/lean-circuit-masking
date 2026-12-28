/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search

/-!
# Checks of the A2B search and of the small A2B circuits

These are checks by compiled evaluation, not proofs. The run time is approximately half a
minute.

* The bit-plane evaluator of the search agrees with `Masking.wordInterp` and with a direct
  count of values.
* The circuits that the search found pass the decision procedures of the library.
* The search for `k = 2` with one random word finds four gates.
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

-- The security test agrees with a direct count of the values for each secret.
#guard secureAgrees 1 1
#guard secureAgrees 2 1
#guard secureAgrees 3 1
#guard secureAgrees 4 0

/-! ### The circuits -/

-- The circuit of `Masking.Explore.A2BCost.Small` (there the kernel checks it).
#guard libCheck 2 a2bTwoBit
#guard !libCheck 3 a2bTwoBit
#guard !libCheck 4 a2bTwoBit

/-- A first-order secure A2B for `k = 2` with six gates and no random word, found by the search:
`g₀ = A <<< 1`, `g₁ = A ||| g₀`, `g₂ = r <<< 1`, `g₃ = A ⊕ g₂`, `g₄ = g₀ &&& g₃`,
`g₅ = g₄ - g₁`. The output shares are `g₅` and `r`. -/
def a2bTwoBitNoRand : UniformA2B where
  randCount := 0
  gates := [(.shl 1, [0]), (.or, [0, 2]), (.shl 1, [1]), (.xor, [0, 4]), (.and, [2, 5]),
    (.sub, [6, 3])]
  out := (7, 1)

#guard (a2bTwoBitNoRand.circuit 2).size == 6
#guard libCheck 2 a2bTwoBitNoRand
#guard decide (IsProbingSecure ((a2bTwoBitNoRand.circuit 2).toGadget (wordInterp 2))
  (addEncoding 2 (BitVec 2)) 1)
#guard !libCheck 3 a2bTwoBitNoRand

-- Tests of `libCheck`: the program without gates with the outputs `A` and `r` is a secure A2B
-- for `k = 1` only.
#guard libCheck 1 ⟨0, [], (0, 1)⟩
#guard !libCheck 2 ⟨0, [], (0, 1)⟩
-- The program with the gates `A + r` and `0` is correct and not secure. Thus correctness alone
-- gives no lower bound that grows with `k`.
#guard !libCheck 2 ⟨0, [(.add, [0, 1]), (.const 0, [])], (2, 3)⟩
#guard decide (Implements ((UniformA2B.circuit ⟨0, [(.add, [0, 1]), (.const 0, [])], (2, 3)⟩ 2
  ).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) (fun s => s))
#guard decide (Implements ((UniformA2B.circuit ⟨0, [(.add, [0, 1]), (.const 0, [])], (2, 3)⟩ 4
  ).toGadget (wordInterp 4)) (addEncoding 2 (BitVec 4)) (xorEncoding 2 4) (fun s => s))

/-! ### The analogue of the B2A function of Goubin -/

-- The function `r ↦ (A + r) ⊕ r` is XOR-affine in `r` for `k = 2` and each `A`. For `k = 3`
-- and `k = 4` it is not XOR-affine for `A = 1`.
#guard decide (∀ a : BitVec 2, IsXorAffine (fun r : BitVec 2 => (a + r) ^^^ r))
#guard !decide (IsXorAffine (fun r : BitVec 3 => (1 + r) ^^^ r))
#guard !decide (IsXorAffine (fun r : BitVec 4 => (1 + r) ^^^ r))

/-! ### A small search -/

/-
Output:
  k=2 m=1: least number of gates = (some 4)
  randCount := 1, gates := [(xor, [0, 2]), (add, [0, 2]), (xor, [1, 3]), (sub, [5, 0])],
  out := (6, 4)
-/
#eval expect 2 1 4 (some 4)

end MaskingTest.A2BSearch
