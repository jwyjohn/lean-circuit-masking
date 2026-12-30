/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.SumPathCosts

/-! Conversion counts with the equivalent indexed table of register marks. -/

namespace MaskingTest.PINIMixed.SumConversions
open Masking Masking.PINIMixed Pipeline

private def conversion {n k : ℕ} (c : RegisteredConversion n k) :=
  (c.size,c.regCount,c.randCount)

private def B (n k : ℕ) := (MaskedSum.conversion n k).indexedCircuit
private def A (n k : ℕ) := (Tree.convert n k (0 : Fin 1)).stage.indexedCircuit

example (n k : ℕ) : B n k = robustKsB2A n k := Stage.indexedCircuit_eq _
example (n k : ℕ) : A n k = robustKsA2B n k := Stage.indexedCircuit_eq _

#eval [2,3,4].map fun n =>
  (n,conversion (robustRecB2A n 32),conversion (B n 32),
    conversion (robustRecA2B n 32),conversion (A n 32),
    maskDepth n 32 + treeDepth n 32)

end MaskingTest.PINIMixed.SumConversions
