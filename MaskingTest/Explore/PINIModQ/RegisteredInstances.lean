/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredTree
import Masking.Explore.PINIModQ.RegisterIndex
import Masking.Explore.PINIMixed.IndexedMarks

/-! Direct counts from the two compiled register programs. -/

namespace MaskingTest.Explore.PINIModQ.RegisteredInstances
open Masking Masking.PINIModQ

example (n k q : ℕ) : indexedCircuit (RegSum.add n k q).stage = robustAddQ n k q :=
  indexedCircuit_eq _

example (n k q : ℕ) : indexedCircuit (RegTree.root n k q).box.stage = robustA2BQ n k q :=
  indexedCircuit_eq _

example (n k q : ℕ) : (RegSum.add n k q).stage.indexedCircuit = robustAddQ n k q :=
  PINIMixed.Pipeline.Stage.indexedCircuit_eq _

example (n k q : ℕ) : (RegTree.root n k q).box.stage.indexedCircuit = robustA2BQ n k q :=
  PINIMixed.Pipeline.Stage.indexedCircuit_eq _

/-- Read one row directly from both programs. -/
def row (k q n : ℕ) :=
  let a := (RegSum.add n k q).stage.indexedCircuit
  let b := (RegTree.root n k q).box.stage.indexedCircuit
  (n, (a.size,a.regCount,a.randCount), (b.size,b.regCount,b.randCount))

/-- Evaluate the three counts from the two circuits with shared register flags. -/
def measured (k q : ℕ) := [2,3,4,8].map (row k q)

#guard [2,3,4].map (row 13 3329) == [
  (2,(642,334,17),(644,334,17)),
  (3,(1422,705,51),(2916,1476,102)),
  (4,(2508,1212,102),(7536,3636,306))]

end MaskingTest.Explore.PINIModQ.RegisteredInstances
