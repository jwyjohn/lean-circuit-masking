/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Three
public import Masking.Explore.A2BCost.Small
public import Masking.Tools.FastCheck.Decide
import Mathlib.Tactic.IntervalCases

/-!
# The number of gates of a two-share 1-PINI conversion

A circuit is `c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2` (the abbreviation
`Masking.A2BCircuit k`). Each statement has the three hypotheses of the interface form: the circuit
is well-formed, it implements the conversion, and its gadget is 1-PINI.

## Main statements

* `Masking.PINILimits.three_le_size_of_isPINI_a2b`: for `2 ≤ k`, a 1-PINI arithmetic to Boolean
  conversion has three or more gates. This is a corollary of
  `Masking.three_le_size_of_isSecureA2B`; the PINI notion gives no better bound in this file.
* `Masking.PINILimits.exists_isPINI_a2b_size_zero`, `Masking.PINILimits.exists_isPINI_b2a_size_zero`:
  for `k ≤ 1` the circuit without gates is a 1-PINI conversion in both directions. Thus the least
  number of gates is zero.
* `Masking.PINILimits.exists_isPINI_a2b_two`, `Masking.PINILimits.exists_isPINI_b2a_two`: for `k = 2`
  a 1-PINI conversion with four gates and one random word exists, in both directions. Thus the
  bound of seven gates for Boolean to arithmetic is not the least number for `k = 2`.

The lower bound of four gates for `k = 2` is not a theorem of this file. It is the result of an
exhaustive compiled search (`MaskingTest.Explore.PINILimits.SearchTwo`) and an argument on paper
in the report of this direction.
-/

@[expose] public section

namespace Masking

namespace PINILimits

open Cslib.Circuits

variable {k : ℕ}

/-! ### The lower bound from probing security -/

/-- A two-share 1-PINI arithmetic to Boolean circuit on words of two or more bits has three or more
gates. The input layout and the number of random words are arbitrary. -/
theorem three_le_size_of_isPINI_a2b (hk : 2 ≤ k) (c : A2BCircuit k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) 1) : 3 ≤ c.size :=
  three_le_size_of_isSecureA2B hk
    ⟨hw, hc, h.isNI.isProbingSecure (addEncoding_isPrivate 1 (BitVec k))⟩

/-! ### Word sizes zero and one -/

/-- The circuit without gates is 1-PINI for `k ≤ 1`. -/
theorem a2bWires_isPINI (hk : k ≤ 1) : IsPINI ((a2bWires k).toGadget (wordInterp k)) 1 := by
  interval_cases k
  · exact (fastIsPINI_iff (a2bWires 0) 1).mp (by decide +kernel)
  · exact (fastIsPINI_iff (a2bWires 1) 1).mp (by decide +kernel)

/-- The circuit without gates is a Boolean to arithmetic conversion for `k ≤ 1`. -/
theorem a2bWires_implements_b2a (hk : k ≤ 1) :
    Implements ((a2bWires k).toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      fun s => s := by
  intro x ρ i
  rw [Subsingleton.elim i 0, a2bWires_output]
  simp [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two, xor_eq_add_of_le_one hk]

/-- For `k ≤ 1` a two-share 1-PINI arithmetic to Boolean circuit without gates exists. -/
theorem exists_isPINI_a2b_size_zero (hk : k ≤ 1) :
    ∃ c : A2BCircuit k, c.WellFormed ∧
      Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
        (fun s => s) ∧
      IsPINI (c.toGadget (wordInterp k)) 1 ∧ c.size = 0 :=
  ⟨a2bWires k, (isSecureA2B_a2bWires hk).1, (isSecureA2B_a2bWires hk).2.1, a2bWires_isPINI hk,
    a2bWires_size k⟩

/-- For `k ≤ 1` a two-share 1-PINI Boolean to arithmetic circuit without gates exists. -/
theorem exists_isPINI_b2a_size_zero (hk : k ≤ 1) :
    ∃ c : A2BCircuit k, c.WellFormed ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
        (fun s => s) ∧
      IsPINI (c.toGadget (wordInterp k)) 1 ∧ c.size = 0 :=
  ⟨a2bWires k, (isSecureA2B_a2bWires hk).1, a2bWires_implements_b2a hk, a2bWires_isPINI hk,
    a2bWires_size k⟩

/-! ### Word size two: four gates -/

/-- The four-gate circuit `Masking.a2bTwoBit` is 1-PINI for `k = 2`. -/
theorem a2bTwoBit_isPINI : IsPINI ((a2bTwoBit.circuit 2).toGadget (wordInterp 2)) 1 :=
  (fastIsPINI_iff (a2bTwoBit.circuit 2) 1).mp (by decide +kernel)

/-- A Boolean to arithmetic conversion for `k = 2` with four gates and one random word `ρ`:
`g₀ = x₀ ⊕ ρ`, `g₁ = x₀ - ρ`, `g₂ = x₁ + g₀`, `g₃ = x₀ ⊕ g₂`. The output shares are `g₃` and `g₁`.
The wire identifiers are those of `Masking.UniformA2B`: `0` is `x₀`, `1` is `x₁`, `2` is `ρ`. -/
def b2aTwoBit : UniformA2B where
  randCount := 1
  gates := [(.xor, [0, 2]), (.sub, [0, 2]), (.add, [1, 3]), (.xor, [0, 5])]
  out := (6, 4)

/-- The program of `b2aTwoBit` passes the check of the builder. -/
theorem b2aTwoBit_buildOk :
    MaskedCircuit.buildOk 1 2 2 1 b2aTwoBit.randCount (b2aTwoBit.body 2) = true := by
  decide

/-- The circuit `b2aTwoBit` for `k = 2` has four gates. -/
theorem b2aTwoBit_size : (b2aTwoBit.circuit 2).size = 4 := by
  decide

/-- The circuit `b2aTwoBit` converts Boolean shares of two-bit words to arithmetic shares. -/
theorem b2aTwoBit_implements :
    Implements ((b2aTwoBit.circuit 2).toGadget (wordInterp 2)) (xorEncoding 2 2)
      (addEncoding 2 (BitVec 2)) (fun s => s) := by
  decide

/-- The circuit `b2aTwoBit` is 1-PINI for `k = 2`. -/
theorem b2aTwoBit_isPINI : IsPINI ((b2aTwoBit.circuit 2).toGadget (wordInterp 2)) 1 :=
  (fastIsPINI_iff (b2aTwoBit.circuit 2) 1).mp (by decide +kernel)

/-- For `k = 2` a two-share 1-PINI arithmetic to Boolean circuit with four gates and one random
word exists. -/
theorem exists_isPINI_a2b_two :
    ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2)
        (fun s => s) ∧
      IsPINI (c.toGadget (wordInterp 2)) 1 ∧ c.size = 4 ∧ c.randCount = 1 :=
  ⟨a2bTwoBit.circuit 2, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ a2bTwoBit_buildOk,
    a2bTwoBit_implements, a2bTwoBit_isPINI, a2bTwoBit_size, rfl⟩

/-- For `k = 2` a two-share 1-PINI Boolean to arithmetic circuit with four gates and one random
word exists. -/
theorem exists_isPINI_b2a_two :
    ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
        (fun s => s) ∧
      IsPINI (c.toGadget (wordInterp 2)) 1 ∧ c.size = 4 ∧ c.randCount = 1 :=
  ⟨b2aTwoBit.circuit 2, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ b2aTwoBit_buildOk,
    b2aTwoBit_implements, b2aTwoBit_isPINI, b2aTwoBit_size, rfl⟩

end PINILimits

end Masking
