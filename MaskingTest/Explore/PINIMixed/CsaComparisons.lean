/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustCsaA2B

/-! Strict savings at small share counts and widths. -/

namespace MaskingTest.PINIMixed.CsaComparisons
open Masking Masking.PINIMixed

#eval [1,4,6,10].map fun k =>
  let win (f g : ℕ → ℕ → ℕ) := (List.range 24).filter fun n => f n k < g n k
  (k,win csaGates intervalGates,win csaRegs intervalRegs,win csaWords intervalWords,
    win csaDepth treeDepth,win csaGates treeGates,win csaRegs treeRegs,win csaWords treeWords)

end MaskingTest.PINIMixed.CsaComparisons
