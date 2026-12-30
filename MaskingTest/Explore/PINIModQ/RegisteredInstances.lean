/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredA2B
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

private theorem measured_eq (k q : ℕ) :
    measured k q = [2,3,4,8].map fun n =>
      let a := RegSum.size n k
      let b := RegSum.registers n k
      let c := RegSum.words n k
      let u := (2^Nat.clog 2 n-n)*(n*RegSum.depth k)
      (n, (a,b,c), (n*(n-1)+(n-1)*a+u,(n-1)*b+u,(n-1)*c)) := by
  apply List.map_congr_left
  intro n _
  obtain ⟨a,b,c,_⟩ := robustAddQ_cost n k q
  obtain ⟨d,e,f,_⟩ := robustA2BQ_cost n k q
  simp only [row, PINIMixed.Pipeline.Stage.indexedCircuit_eq]
  conv_rhs => rw [← d, ← e, ← f, ← a, ← b, ← c]

example : measured 13 3329 = [
    (2,(642,334,17),(644,334,17)),
    (3,(1422,705,51),(2916,1476,102)),
    (4,(2508,1212,102),(7536,3636,306)),
    (8,(9912,4600,476),(69440,32200,3332))] := by
  rw [measured_eq]
  decide

example : measured 24 8380417 = [
    (2,(786,410,21),(788,410,21)),
    (3,(1746,867,63),(3576,1812,126)),
    (4,(3084,1492,126),(9264,4476,378)),
    (8,(12216,5672,588),(85568,39704,4116))] := by
  rw [measured_eq]
  decide

#guard [2,3,4].map (row 13 3329) == [
  (2,(642,334,17),(644,334,17)),
  (3,(1422,705,51),(2916,1476,102)),
  (4,(2508,1212,102),(7536,3636,306))]

end MaskingTest.Explore.PINIModQ.RegisteredInstances
