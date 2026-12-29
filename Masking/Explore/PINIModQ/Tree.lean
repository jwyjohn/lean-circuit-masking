/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecProgram
public import Masking.Explore.PINIModQ.Conversion

/-!
# Balanced conversion of arithmetic residues

Both children expand to the parent share count. Each expansion refreshes
its padded sharing. The parent adds the two results and reduces once.
-/

@[expose] public section

namespace Masking.PINIModQ

open PINIConv

/-- The modular merge uses the same zero wire for padding and subtraction. -/
def treeAdder (k q : ℕ) : Rec.Adder k where
  size n := prefixGates n k + reduceGates n k
  add _ base z := combineM base z q

/-- Two pairwise refreshes, two prefix calls and the selection at one split. -/
def treeWords (k n : ℕ) : ℕ :=
  2 * (n * (n - 1) / 2) + (prefixRand n k + reduceRand n k)

/-- Gate count for the balanced conversion, including a zero at each split. -/
def recA2BQGates (n k : ℕ) : ℕ := Rec.treeSum (treeAdder k 0).nodeGates n

/-- Tape length for the balanced conversion. -/
def recA2BQRand (n k : ℕ) : ℕ := Rec.treeSum (treeWords k) n

/-- Recurse on two disjoint blocks. Empty and singleton blocks pass through. -/
def recA2BQBody (n k q : ℕ) :
    BuildM (wordSignature k) (1 * n + recA2BQRand n k) (List (List WireId)) :=
  if _h : 2 ≤ n then
    (treeAdder k q).node n
      (MaskedCircuit.build 1 (n / 2) (n / 2) 1 (recA2BQRand (n / 2) k)
        (recA2BQBody (n / 2) k q))
      (MaskedCircuit.build 1 (n - n / 2) (n - n / 2) 1 (recA2BQRand (n - n / 2) k)
        (recA2BQBody (n - n / 2) k q))
  else pure [shareIds n 0]
termination_by n
decreasing_by all_goals omega

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, convert shares below `q` to Boolean shares by recursion. -/
def recA2BQ (n k q : ℕ) : Rec.Circuit n k :=
  MaskedCircuit.build 1 n n 1 (recA2BQRand n k) (recA2BQBody n k q)

end Masking.PINIModQ
