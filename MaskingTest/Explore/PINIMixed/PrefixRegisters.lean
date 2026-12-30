/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.PrefixRegisters

/-! Counts of the final prefix computation on full rows. -/

namespace MaskingTest.PINIMixed.PrefixRegisters
open Masking Masking.PINIMixed Pipeline

#guard [2,3,4,5,6,7,8].all fun n => [0,1,2,3,4,8,32].all fun k =>
  let r := (Prefix.finish n k (ksRounds k-1)).stage.q
  r == prefixRegisters n k && (2*ksRounds k-1)*4*n^2 ≤ r &&
    r ≤ min (intervalRegs n k) (csaRegs n k)

example (n k : ℕ) :
    4*(n+2)^2 ≤ min (robustCsaA2B (n+2) k).regCount (robustRecA2B (n+2) k).regCount := by
  have a := (robustCsaA2B_prefixCircuit (n := n+2) (by omega) k).lower
  have b := (robustRecA2B_prefixCircuit (n := n+2) (by omega) k).lower
  exact a.1.trans (le_min a.2 b.2)

end MaskingTest.PINIMixed.PrefixRegisters
