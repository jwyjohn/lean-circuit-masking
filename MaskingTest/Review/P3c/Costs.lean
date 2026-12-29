/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.BooleanTree
import Masking.Explore.PINIMixed.RegisterMin

/-! # Measured costs and strict comparisons of the registered circuits -/

namespace MaskingTest.Review.P3c

open Masking Masking.PINIMixed Pipeline.Prefix Masking.PINIJoined

private def counts {k n m : ℕ}
    (c : RegisterCircuit (regSignature (wordSignature k)) (Fin m) (Fin 1) n n) :=
  (c.size, c.regCount, c.randCount)

private def four {k n m : ℕ}
    (c : RegisterCircuit (regSignature (wordSignature k)) (Fin m) (Fin 1) n n) :=
  (counts c, c.depth regCost)

#guard four (hpc2Word 0 0) == ((0, 0, 0), 0)
#guard four (hpc2Word 1 0) == ((5, 3, 0), 2)
#guard four (hpc2Word 4 5) == ((128, 60, 6), 2)
#guard four (robustKsAdd 1 1) == ((21, 12, 0), 4)
#guard four (robustKsA2B 1 0) == ((0, 0, 0), 0)
#guard four (robustKsB2A 1 0) == ((23, 13, 0), 5)
#guard four (robustKsAdd 2 10) == ((288, 148, 8), 10)
#guard four (robustKsA2B 2 10) == ((290, 148, 8), 10)
#guard counts (robustKsA2B 4 32) == (4320, 2064, 180)
#guard counts (robustKsB2A 4 32) == (5992, 2963, 249)
#guard four (oneRandRobustA2B 3) == ((114, 19, 1), 2)
#guard four (singleStageA2B 3) == ((184, 9, 9), 1)
#guard four (singleStageB2A 3) == ((184, 9, 9), 1)

private def widths := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 17, 18, 29, 30, 31, 32, 33, 34, 35,
  36, 37, 38, 39, 40, 65, 66, 83, 84, 85, 86, 87, 129, 130]

#guard widths.all fun k =>
  let a := registeredAdderCost k
  let b := robustA2B k
  let g := addGates 2 k
  let l := addRegs 2 k
  let w := addWords 2 k
  let d := addDepth k
  decide ((g < a.1 ↔ (30 ≤ k ∧ k ≤ 33) ∨ 37 ≤ k) ∧
    (l < a.2.1 ↔ 84 ≤ k) ∧ (w < a.2.2 ↔ k ≤ 9) ∧
    (d < (if k ≤ 1 then 2 else 2*k+1) ↔ 2 ≤ k) ∧
    (treeGates 2 k < b.size ↔ k = 33 ∨ 39 ≤ k) ∧
    (treeRegs 2 k < b.regCount ↔ 86 ≤ k) ∧
    (treeWords 2 k < b.randCount ↔ 2 ≤ k ∧ k ≤ 3) ∧
    (treeDepth 2 k < (if k ≤ 1 then 0 else 2*k-1) ↔ 3 ≤ k))

#guard [0, 1, 2, 3].all fun n => [0, 1, 2, 3, 4, 9, 10].all fun k =>
  let a := compactAdd n k
  let c := robustKsAdd n k
  if n < 2 ∨ k < 2 then
    a.size == n && a.randCount == 0 && c.randCount == addWords n k
  else
    c.size == a.size + c.regCount + ksRounds k * (3*n^2 - n) &&
      a.randCount == c.randCount + ksRounds k * (n*(n-1)/2)

end MaskingTest.Review.P3c
