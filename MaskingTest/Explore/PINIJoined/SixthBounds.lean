/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.SixthBounds

namespace Masking.PINIJoined

open PINIConv PINIModQ PINIMixed

example (k : ℕ) (hk : 3 ≤ k) :
    ∃ a, IsLeast (twoGates (IsPINIA2B (k := k))) a ∧
      1 ≤ (seedUpper false k : ℚ) / a ∧
      (seedUpper false k : ℚ) / a ≤ (seedUpper false k : ℚ) / 5 :=
  (seed_ratio_bounds k hk).1

example (n k t : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    ∃ a, IsLeast (regCosts n k t (addEncoding n (BitVec k))
      (xorEncoding n k) (·.regCount)) a := by
  obtain ⟨a,ha,_,_⟩ := (register_ratio_bounds n k t hn hk ht).1
  exact ⟨a,ha⟩

example :
    (piniA2BGateComplexity 0 = sniA2BGateComplexity 0 ∧
      piniB2AGateComplexity 0 = sniB2AGateComplexity 0) :=
  (seed_small_gap 0 (by norm_num)).1.mpr (Or.inl rfl)

example (n k m : ℕ) :
    CompiledMany (RegTree.carry.path .carry n k m) (RegTree.carry.total .carry n k m) :=
  (compiled_csa_paths n k m).1

end Masking.PINIJoined
