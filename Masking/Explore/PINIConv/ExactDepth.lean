/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectA2B
public import Masking.Explore.PINIConv.RefreshConversions
public import Masking.Complexity.Measures

/-!
# Evaluating both depths on a single program

Hold the vector of gate depths while taking the maximum. Every gate
participates, including the unused generate word at small widths.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

variable {n k : ℕ}

/-- Charge the four specified nonlinear word operations. -/
def nonlinearCost : WordOp k → ℕ
  | .and | .or | .add | .sub => 1
  | _ => 0

/-- Compute the table once and take the maximum in program order. -/
def tableDepth (c : Rec.Circuit n k) (w : WordOp k → ℕ) : ℕ :=
  let v := c.program.evalVector (depthInterpretation w) (fun _ => 0)
  (List.ofFn fun j : Fin c.size => v[j.val]).foldr max 0

/-- The table computes the depth in the library including all unused gates. -/
theorem tableDepth_eq (c : Rec.Circuit n k) (w : WordOp k → ℕ) :
    tableDepth c w = c.depth w := by
  change (List.ofFn (gateDepths c.program w)).foldr (· ⊔ ·) ⊥ = weightedDepth c.program w
  rw [List.foldr_sup_eq_sup_toFinset, weightedDepth]
  apply eq_of_forall_ge_iff
  intro a
  simp [Finset.sup_le_iff, List.mem_ofFn]

/-- The two depths of each program, in the order of the comparison. -/
def conversionDepths (n k : ℕ) : List (ℕ × ℕ) :=
  [recA2B n k, xorRecA2B n k, piniRecA2B n k, ksCgvA2B n k, cgvA2B n k].map fun c =>
    (tableDepth c (fun _ => 1), tableDepth c nonlinearCost)

/-- Both columns give the exact weighted depths of the five circuits. -/
theorem conversionDepths_eq (n k : ℕ) :
    conversionDepths n k =
      [recA2B n k, xorRecA2B n k, piniRecA2B n k, ksCgvA2B n k, cgvA2B n k].map
        fun c => (c.depth (fun _ => 1), c.depth nonlinearCost) := by
  simp only [conversionDepths, List.map_cons, List.map_nil, tableDepth_eq]

end Masking.PINIConv
