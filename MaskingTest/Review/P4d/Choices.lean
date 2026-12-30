/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.StrongGates
import Masking.Explore.PINIJoined.GeneralWidths
import Masking.Explore.PINIJoined.RegisteredPaths
import Masking.Explore.PINIJoined.Modulus

/-! # Separate gate and word witnesses, widths, lengths and registered paths -/

namespace MaskingTest.Review.P4d
open Masking Masking.PINIJoined Masking.PINIMixed Masking.PINIConv Masking.PINIModQ

example (k : ℕ) (h : 2 ≤ k) :
    (goubinA2B k).size = (goubinA2BOneRand k).size ∧
    ¬ IsPINIA2B (goubinA2B k) ∧ IsSNIA2B (goubinA2BOneRand k) := by
  rw [goubinA2B_size k (by omega), goubinA2BOneRand_size k (by omega)]
  exact ⟨rfl, fun c => goubinA2B_not_isPINI k 1 h le_rfl c.2.2,
    (isPINIA2B_goubinA2BOneRand k).1, goubinA2BOneRand_implements k, goubinA2BOneRand_isSNI k⟩

private def via (b a : ConvCircuit 2 8) :=
  (2*b.size+(addGadget 2 8).size+a.size,2*b.randCount+a.randCount)

example (b a : ConvCircuit 2 8) :
  let N := convAdder (Conv.ofCircuit b) (Conv.ofCircuit a)
  (N.gates,N.rands) = via b a := by
  simp only [via, convAdder_gates, convAdder_rands, addGadget_size]

private def refreshed := seqCircuit (A2BCostAlt.reuse 8) (addRefreshTwo 8)
  (addRefreshTwo_wellFormed 8)

#guard via (oneWordB2A 8) refreshed == (59,4)
#guard via (oneWordB2A 8) (goubinA2BOneRand 8) == (61,3)
#guard via (prefixB 2 8) (sparseRecA2B 2 8) == (98,13)
#guard ((compactAdd 2 8).size,(compactAdd 2 8).randCount) == (76,9)

#guard
  let bs := [bczB2A 2 8,coronB2A 2 8,ksB2A 2 8,recB2A 2 8,xorRecB2A 2 8,
    piniRecB2A 2 8,oneWordB2A 8,goubinB2AOneRand 8,evenB2A 8]
  let as := [recA2B 2 8,xorRecA2B 2 8,ksCgvA2B 2 8,piniRecA2B 2 8,
    sparseRecA2B 2 8,strongSparseA2B 2 8,goubinA2BOneRand 8,evenA2B 8,logA2B 8,
    cgvA2B 2 8,refreshed]
  bs.all fun b => as.all fun a =>
    let c := via b a
    59 ≤ c.1 && 3 ≤ c.2 && c != (59,3)

#guard [2,3,4,8].map (fun n =>
  (gateStart n (min (bczGates n) (coronGates n) + 1),wordStart n (bczRand n),
    generalGateLength n 32,generalWordLength n 32,generalGateWidth n 2,generalWordWidth n 2,
    gateMatch n 2,wordMatch n 2)) ==
  [(2,2,2,2,4,6,4,4),(2,2,2,2,10,10,10,10),(2,4,2,2,18,18,18,18),
    (18,18,17,23,8796093022210,2147483650,8796093022210,2147483650)]

#guard [2,3,4,8].all fun n =>
  let g := generalGateLength n 32
  let w := generalWordLength n 32
  let c := compactAdd n 32
  [g-1,g,w-1,w].all fun m =>
    decide (generalGates n 32 m < m*c.size ↔ g ≤ m) &&
    decide (generalWords n 32 m < m*c.randCount ↔ w ≤ m)

#guard generalWords 2 4 2 == 2*(compactAdd 2 4).randCount &&
  generalWords 2 6 2 < 2*(compactAdd 2 6).randCount
#guard generalGateLength 2 1 == 1 && generalWordLength 2 1 == 1 &&
  generalGates 2 1 1 > (compactAdd 2 1).size && generalWords 2 1 1 > 0
#guard (pathGates 1 8 1,pathWords 1 8 1) == (generalGates 1 8 1,generalWords 1 8 1)

#guard [0,1,2,3].all fun n => [0,1,2,3].all fun k =>
  let c := robustKsAdd n k
  [robustRecB2A n k,robustKsB2A n k].all fun b =>
    [robustRecA2B n k,robustKsA2B n k].all fun a =>
      decide (c.size < 2*b.size+n+a.size ↔ 0 < n) &&
      decide (c.regCount < 2*b.regCount+a.regCount ↔ 0 < n) &&
      decide (c.randCount < 2*b.randCount+a.randCount ↔ 2 ≤ n)

/-- All four general choices have the same serial budget, counting the input pair once. -/
theorem serial_budget {n k : ℕ} {b a : RegisteredConversion n k}
    (hb : b = robustRecB2A n k ∨ b = robustKsB2A n k)
    (ha : a = robustRecA2B n k ∨ a = robustKsA2B n k) :
    (registeredBudget b a).stages =
      if n = 0 then 0 else (2*Nat.clog 2 n+1)*Pipeline.Prefix.addDepth k+1 := by
  have x : b.depth regCost = if n = 0 then 0 else maskDepth n k := by
    rcases hb with rfl | rfl
    · exact (robustRecB2A_cost n k).2.2.2
    · exact (robustKsB2A_cost n k).2.2.2
  have y : a.depth regCost = treeDepth n k := by
    rcases ha with rfl | rfl
    · exact (robustRecA2B_cost n k).2.2.2
    · exact (robustKsA2B_cost n k).2.2.2
  simp only [registeredBudget,x,y,maskDepth,treeDepth]
  split
  · subst n; simp
  · ring

#guard [0,1,2,3].all fun n => [1,2,3].all fun k =>
  let a := (RegTree.root n k 3).box.stage.indexedCircuit
  let c := (RegSum.add n k 3).stage.indexedCircuit
  let u := (2^Nat.clog 2 n-n)*(n*RegSum.depth k)
  let m := 2*(n-1)+1
  2*a.size+c.size == 2*(n*(n-1)+u)+m*RegSum.size n k &&
    2*a.regCount+c.regCount == 2*u+m*RegSum.registers n k &&
    2*a.randCount+c.randCount == m*RegSum.words n k

end MaskingTest.Review.P4d
