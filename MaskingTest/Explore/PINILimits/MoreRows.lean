import Masking.Explore.PINILimits.ThirteenRows
import Masking.Explore.PINILimits.SeparateArithmetic

/-! The two-question condition admits a conversion with mixed arithmetic. -/

open Masking Masking.PINILimits

example : HasRowBudget thirteen 2 ∧ ¬ SeparateArithmetic thirteen :=
  ⟨(thirteen_budget_iff 2).mpr le_rfl, fun h =>
    (by decide : ¬ 2 ≤ 1) ((thirteen_budget_iff 1).mp h.rows)⟩

#guard (List.range 17).all fun d => (List.range 33).all fun w =>
  decide (w ≤ 2 ^ d → Nat.clog 2 w ≤ d)

