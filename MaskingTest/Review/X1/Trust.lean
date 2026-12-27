/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking
import Audit

/-!
# X1. Compare the audit selection with all constants in imported Masking modules

This is an evaluation. The counts may change when other modules join the library.
-/

namespace MaskingTest.Review.X1

open Lean

private def inventory : CoreM Unit := do
  let env ← getEnv
  let mut total := 0
  let mut selected := 0
  let mut privateDecls := 0
  let mut privateTheorems := 0
  let mut otherDetails := 0
  let mut otherKinds := 0
  let mut instances := 0
  let mut skippedInstances := 0
  let mut violations := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx.toNat]!.getRoot != `Masking then continue
    total := total + 1
    if info.isUnsafe then IO.println s!"Unsafe flag on {name}"
    if isAudited `Masking env name info then
      selected := selected + 1
      if Meta.isInstanceCore env name then instances := instances + 1
    else
      if Meta.isInstanceCore env name then
        skippedInstances := skippedInstances + 1
        IO.println s!"Unselected instance {name}"
      match info with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        if isPrivateName name then
          privateDecls := privateDecls + 1
          if let .thmInfo _ := info then privateTheorems := privateTheorems + 1
        else
          otherDetails := otherDetails + 1
      | _ => otherKinds := otherKinds + 1
    let extra := (← collectAxioms name).filter fun a => !allowedAxioms.contains a
    unless extra.isEmpty do
      violations := violations + 1
      IO.println s!"{name} depends on {extra}"
  IO.println s!"All {total}, selected {selected}, private {privateDecls} including {privateTheorems} theorems"
  IO.println s!"Other internal details {otherDetails}, other kinds {otherKinds}"
  IO.println s!"Instances selected {instances}, instances skipped {skippedInstances}"
  IO.println s!"Constants with forbidden axioms {violations}"
  unless selected > 0 && total == selected + privateDecls + otherDetails + otherKinds do
    throwError "The inventory has an empty or inconsistent selection"
  unless violations == 0 do
    throwError "The full inventory contains a forbidden dependency"

#eval inventory

end MaskingTest.Review.X1
