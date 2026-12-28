/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Necessary
public import Masking.Explore.A2BCost.Degree
public import Masking.Explore.A2BCost.Short
public import Masking.Explore.A2BCost.Randomness

/-!
# Lower bounds for small first-order A2B circuits

This file combines the three necessary conditions of `Masking.Explore.A2BCost.Necessary` and
`Masking.Explore.A2BCost.Degree`. For each first-order secure A2B `c` on `k`-bit words:

1. for `k ≥ 2`, a gate is `neg`, `and`, `or`, `add`, or `sub`
   (`Masking.xorNonlinearCount_pos_of_implements`);
2. for `k ≥ 2`, a gate is `shr`, `xor`, `and`, or `or` (`Masking.addNonaffineCount_pos`);
3. if `2 ^ (number of gates) < k`, a gate is `neg`, `add`, or `sub`
   (`Masking.arithCount_pos_of_lt`).

Item 3 is a statement about the open question: a family of circuits with a bounded number of
gates must have arithmetic gates for all large word sizes.

Consequence: a first-order secure A2B on words of three or more bits has at least two gates
(`Masking.two_le_size_of_isSecureA2B`, `Masking.two_le_a2bGateComplexity`). One gate cannot
satisfy items 1 and 2 except a gate `and` or `or`. Then item 3 gives `k ≤ 2`.

The independent argument in `Masking.Explore.A2BCost.Three` gives at least three gates for
`k ≥ 2`. The shortened circuit in `Masking.Explore.A2BCost.Short` gives at most `5 * k + 3`
gates for `k ≥ 3`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits A2BCost

variable {k : ℕ}

/-- A correct A2B circuit with fewer than `log₂ k` gates has an arithmetic gate (`neg`, `add`,
or `sub`). -/
theorem arithCount_pos_of_lt (c : A2BCircuit k)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s))
    (hlt : 2 ^ c.size < k) : 0 < c.countOps (fun op => !WordOp.IsBitwise op) := by
  rcases Nat.eq_zero_or_pos (c.countOps (fun op => !WordOp.IsBitwise op)) with hb | hb
  · exfalso
    have h := le_two_pow_andOrCount c hc hb
    have hle : c.countOps WordOp.IsAndOr ≤ c.size := c.countOps_le_size _
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hle
    omega
  · exact hb

/-- The two operation counts and the arithmetic gate consequence of
`le_two_pow_andOrCount` when `2 ^ c.size < k`. -/
theorem IsSecureA2B.necessary (hk : 2 ≤ k) {c : A2BCircuit k} (hc : IsSecureA2B c) :
    0 < c.xorNonlinearCount ∧ 0 < c.countOps (fun op => !WordOp.IsAddAffineFn op) ∧
      (2 ^ c.size < k → 0 < c.countOps (fun op => !WordOp.IsBitwise op)) :=
  ⟨xorNonlinearCount_pos_of_implements hk c hc.2.1, addNonaffineCount_pos hk c hc.2.1 hc.2.2,
    arithCount_pos_of_lt c hc.2.1⟩

/-- For words of two or more bits, the least number of gates of a first-order secure A2B is at
least one. -/
theorem one_le_a2bGateComplexity (hk : 2 ≤ k) : 1 ≤ a2bGateComplexity k := by
  apply le_minCost_iff.mpr
  intro c hc
  have h₁ := (IsSecureA2B.necessary hk hc).1
  change 0 < c.countOps (fun op => !op.IsXorAffine) at h₁
  have h₂ := c.countOps_le_size (fun op => !op.IsXorAffine)
  exact_mod_cast (show 1 ≤ c.size by omega)

/-- A first-order secure A2B on words of three or more bits has at least two gates. -/
theorem two_le_size_of_isSecureA2B (hk : 3 ≤ k) {c : A2BCircuit k} (hc : IsSecureA2B c) :
    2 ≤ c.size := by
  obtain ⟨h₁, h₂, _⟩ := hc.necessary (by omega)
  by_contra hs
  have hs : c.size ≤ 1 := by omega
  change 0 < countOps c.program (fun op => !op.IsXorAffine) at h₁
  change 0 < countOps c.program (fun op => !WordOp.IsAddAffineFn op) at h₂
  -- Only AND and OR fail both tests.
  have h₃ := countOps_add_le_countOps_and c.program (fun op => !op.IsXorAffine)
    (fun op => !WordOp.IsAddAffineFn op)
  have h₄ : countOps c.program (fun op => (!op.IsXorAffine) && (!WordOp.IsAddAffineFn op)) ≤
      countOps c.program WordOp.IsAndOr := by
    apply countOps_mono
    intro op
    cases op <;> simp [WordOp.IsXorAffine, WordOp.IsAddAffineFn, WordOp.IsAndOr]
  -- No gate is arithmetic.
  have h₅ := countOps_add_le c.program (pred := fun op => !WordOp.IsBitwise op)
    (pred' := WordOp.IsAndOr) (by
      intro op
      cases op <;> simp [WordOp.IsBitwise, WordOp.IsAndOr])
  have hb : c.countOps (fun op => !WordOp.IsBitwise op) = 0 := by
    change countOps c.program _ = 0
    omega
  have h₆ := le_two_pow_andOrCount c hc.2.1 hb
  have h₇ : c.countOps WordOp.IsAndOr ≤ 1 := (c.countOps_le_size _).trans hs
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h₇
  omega

/-- For words of three or more bits, the least number of gates of a first-order secure A2B is
at least two. -/
theorem two_le_a2bGateComplexity (hk : 3 ≤ k) : 2 ≤ a2bGateComplexity k := by
  apply le_minCost_iff.mpr
  intro c hc
  exact_mod_cast two_le_size_of_isSecureA2B hk hc

end Masking
