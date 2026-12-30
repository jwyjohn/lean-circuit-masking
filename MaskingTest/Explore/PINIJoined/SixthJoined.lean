/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.SixthJoined

namespace Masking.PINIJoined

open PINIConv PINILimits PINIModQ PINIMixed PINIMixed.Pipeline Prefix

example (k : ℕ) (hk : 3 ≤ k) :
    ∃ a, IsLeast (twoGates (IsSNIA2B (k := k))) a ∧
      1 ≤ (joinedSeedUpper true k : ℚ) / a := by
  obtain ⟨a,ha,h,_⟩ := (joined_two_share_ratios k hk).2.2.1
  exact ⟨a,ha,h⟩

example (k : ℕ) (hk : 3 ≤ k) :
    5 ≤ piniA2BGateComplexity k ∧ 5 ≤ sniA2BGateComplexity k :=
  ⟨(joined_two_share_gap k hk).1,(joined_two_share_gap k hk).2.1⟩

example (n k m : ℕ) :
    CompiledMany (RegTree.carry.path .carry n k m) (RegTree.carry.total .carry n k m) :=
  (compiled_csa_paths n k m).1

example (i j u v : RegTree) (n k m : ℕ) :
    let c := i.path j n k m
    let d := u.path v n k m
    (c.size < d.size ↔ RegTree.beats i j u v n k m Budget.gates) :=
  (joined_registered_comparisons i j u v n k m).1

example (n k q m : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k) :
    DecodesSum q ((decodeSum n k q m).toGadget (wordInterp k)) :=
  (joined_decode_correct n k q m hq hk).1

example (k q t : ℕ) (hq : 0 < q) (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    IsLeast (wordCostsQ 1 k q t) (smallA2BQ k q).randCount :=
  joined_modulus_two_minimum k q t hq hk ht

end Masking.PINIJoined
