/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Lean

/-!
# Axiom audit

This program reads the compiled library `Masking` and gives the axioms of each declaration.

The trust policy of the project permits these axioms only:
`propext`, `Classical.choice`, `Quot.sound`.

Usage:

* `lake exe audit`: print a summary. The exit code is 0 if each declaration obeys the policy.
* `lake exe audit --list`: print also each declaration that does not obey the policy.
* `lake exe audit --sorry`: print only the declarations that use `sorry`.
-/

open Lean

/-- The axioms that the trust policy permits. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The result of the audit for one declaration. -/
structure AuditEntry where
  name : Name
  usesSorry : Bool
  otherAxioms : Array Name

/-- A declaration that the audit examines: a theorem or a definition that is not internal. -/
def isAudited (root : Name) (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  let fromRoot :=
    match env.getModuleIdxFor? name with
    | some idx => (env.header.moduleNames[idx.toNat]?.map (·.getRoot == root)).getD false
    | none => false
  let kindOk :=
    match info with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => true
    | _ => false
  fromRoot && kindOk && !name.isInternalDetail

unsafe def main (args : List String) : IO UInt32 := do
  let root : Name := `Masking
  let list := args.contains "--list"
  let onlySorry := args.contains "--sorry"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024) (loadExts := true)
  let names : Array Name := env.constants.fold (init := #[]) fun acc name info =>
    if isAudited root env name info then acc.push name else acc
  let names := names.qsort Name.lt
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let state : Core.State := { env }
  let work : CoreM (Array AuditEntry) := do
    let mut out := #[]
    for name in names do
      let axioms ← collectAxioms name
      let usesSorry := axioms.contains ``sorryAx
      let other := axioms.filter fun a => a != ``sorryAx && !allowedAxioms.contains a
      out := out.push { name, usesSorry, otherAxioms := other }
    return out
  let (entries, _) ← work.toIO ctx state
  let withSorry := entries.filter (·.usesSorry)
  let withOther := entries.filter (!·.otherAxioms.isEmpty)
  if list || onlySorry then
    for e in withSorry do
      IO.println s!"sorry: {e.name}"
  if list && !onlySorry then
    for e in withOther do
      IO.println s!"axioms: {e.name} uses {e.otherAxioms.toList}"
  IO.println s!"declarations examined: {entries.size}"
  IO.println s!"declarations that use sorry: {withSorry.size}"
  IO.println s!"declarations that use other axioms: {withOther.size}"
  if withSorry.isEmpty && withOther.isEmpty then
    IO.println "result: the library obeys the trust policy"
    return 0
  else
    IO.println "result: the library does not obey the trust policy"
    return 1
