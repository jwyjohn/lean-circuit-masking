/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Model

/-!
# Small first-order A2B circuits for two-bit words

The exhaustive search of `MaskingTest/Explore/A2BCost/Search.lean` found the circuits of this
file. Here the kernel checks their properties with `decide`.

* `Masking.a2bTwoBit`: four gates and one random word. The search (an evaluation, not a proof)
  finds no secure A2B for `k = 2` with three gates or fewer, for any number of random words.

Goubin's A2B (`Masking.goubinA2B`) has `5 k + 5 = 15` gates for `k = 2`.

The same program text is not a first-order secure A2B for `k = 3`
(`Masking.not_isSecureA2B_a2bTwoBit_three`). Thus it does not answer
`Masking.UniformA2BQuestion`.

## Main statements

* `Masking.isSecureA2B_a2bTwoBit`, `Masking.a2bGateComplexity_two_le`: the least number of gates
  for `k = 2` is at most `4`.
* `Masking.not_isSecureA2B_a2bTwoBit_three`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Four gates and one random word -/

/-- A first-order secure A2B for `k = 2` with four gates and one random word `ρ`:
`g₀ = A ⊕ ρ`, `g₁ = A + ρ`, `g₂ = r ⊕ g₀`, `g₃ = g₂ - A`. The output shares are `g₃` and `g₁`.
The wire identifiers are those of `Masking.UniformA2B`: `0` is `A`, `1` is `r`, `2` is `ρ`. -/
def a2bTwoBit : UniformA2B where
  randCount := 1
  gates := [(.xor, [0, 2]), (.add, [0, 2]), (.xor, [1, 3]), (.sub, [5, 0])]
  out := (6, 4)

/-- The program of `a2bTwoBit` passes the check of the builder. -/
theorem a2bTwoBit_buildOk :
    MaskedCircuit.buildOk 1 2 2 1 a2bTwoBit.randCount (a2bTwoBit.body 2) = true := by
  decide

/-- The circuit `a2bTwoBit` for `k = 2` has four gates. -/
theorem a2bTwoBit_size : (a2bTwoBit.circuit 2).size = 4 := by
  decide

/-- The circuit `a2bTwoBit` converts arithmetic shares of two-bit words to Boolean shares. -/
theorem a2bTwoBit_implements :
    Implements ((a2bTwoBit.circuit 2).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2))
      (xorEncoding 2 2) (fun s => s) := by
  decide

/-- The circuit `a2bTwoBit` for `k = 2` is first-order probing secure. -/
theorem a2bTwoBit_isProbingSecure :
    IsProbingSecure ((a2bTwoBit.circuit 2).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) 1 :=
  isProbingSecure_one_of_wire _ _ (by decide)

/-- The circuit `a2bTwoBit` is a first-order secure A2B for `k = 2`. -/
theorem isSecureA2B_a2bTwoBit : IsSecureA2B (a2bTwoBit.circuit 2) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ a2bTwoBit_buildOk, a2bTwoBit_implements,
    a2bTwoBit_isProbingSecure⟩

/-- For `k = 2` a first-order secure A2B with four gates exists. -/
theorem a2bGateComplexity_two_le : a2bGateComplexity 2 ≤ 4 :=
  (a2bGateComplexity_le_iff 2 4).mpr ⟨_, isSecureA2B_a2bTwoBit, a2bTwoBit_size.le⟩

/-- The program text of `a2bTwoBit` does not give a correct A2B for `k = 3`. A counterexample is
`A = 1`, `r = 1`, `ρ = 0`: the outputs are `7` and `1`, and `7 ⊕ 1 = 6 ≠ 2`. -/
theorem a2bTwoBit_not_implements_three :
    ¬ Implements ((a2bTwoBit.circuit 3).toGadget (wordInterp 3)) (addEncoding 2 (BitVec 3))
      (xorEncoding 2 3) (fun s => s) :=
  fun h => absurd (h (fun _ => ![1, 1]) (fun _ => 0) 0) (by decide)

/-- The program text of `a2bTwoBit` is not a secure A2B for `k = 3`. -/
theorem not_isSecureA2B_a2bTwoBit_three : ¬ IsSecureA2B (a2bTwoBit.circuit 3) :=
  fun h => a2bTwoBit_not_implements_three h.2.1

end Masking
