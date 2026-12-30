/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.StrongGates
import Masking.Explore.PINILimits.GateTransfer
import Masking.Explore.PINILimits.Seven
import Masking.Explore.PINIConv.StrongPair
import Masking.Explore.PINIJoined.ArithmeticClass
import MaskingTest.Review.P1c.Rows

namespace Masking.PINIJoined
open PINIConv PINILimits A2BCostAlt

example : ¬ BinaryWord fifteen ∧ ¬ SeparateArithmetic fifteen ∧ ¬ HasRowBudget fifteen 1 := by
  have h : ¬ HasRowBudget fifteen 1 := fun e =>
    absurd (MaskingTest.Review.P1c.fifteen_budget_lower e) (by decide)
  exact ⟨fun e => absurd e.2 (by decide +kernel),fun e => h e.rows,h⟩

private theorem sub_low : ∀ a a' b : BitVec 2, a.getLsbD 0 = a'.getLsbD 0 →
    (b ^^^ (a ^^^ 0)) - a = (b ^^^ (a' ^^^ 0)) - a' := by decide +kernel

example : BinaryWord (a2bTwoBit.circuit 2) ∧ ¬ SeparateArithmetic (a2bTwoBit.circuit 2) ∧
    HasRowBudget (a2bTwoBit.circuit 2) 1 := by
  refine ⟨⟨rfl,rfl⟩,?_,fun _ _ => 0,⟨⟨⟨⟨trivial,?_⟩,?_⟩,?_⟩,?_⟩⟩
  · intro h
    rcases (h (fun _ => 0)).2 rfl with ha | hb
    · exact (by decide : (1 : BitVec 2) ≠ 0) (ha 0 1)
    · exact (by decide : (3 : BitVec 2) ≠ 1) (hb 1 1)
  · intro h; contradiction
  · intro _ i
    refine ⟨{fun a => a.getLsbD i}, by simp, fun a a' b he => ?_⟩
    change (a + 0).getLsbD i = (a' + 0).getLsbD i
    simpa using he _ (Finset.mem_singleton_self _)
  · intro h; contradiction
  · intro _ i
    refine ⟨{fun a => a.getLsbD 0}, by simp, fun a a' b he => ?_⟩
    exact congrArg (fun x : BitVec 2 => x.getLsbD i)
      (sub_low a a' b (he _ (Finset.mem_singleton_self _)))

#guard (seqCircuit thirteen (addRefreshTwo 3) (addRefreshTwo_wellFormed 3)).size == 15
#guard twentyThree.size == 23
#guard (List.range 15).all fun i =>
  let k := i+2
  let u := Reuse.gates k + 2
  u < (cgvA2B 2 k).size && u < (ksA2B k).size &&
    decide (u < (fast k).size ↔ k = 2 ∨ 10 ≤ k) &&
    decide (u < (fast k).size+2 ↔ k = 2 ∨ 8 ≤ k) &&
    decide (u < (goubinA2BOneRand k).size ↔ k = 2 ∨ 8 ≤ k) &&
    (k == 2 || decide (u < (shortA2B k).size ↔ 10 ≤ k))
#guard (List.range 15).all fun i =>
  let k := i+3
  let u := Reuse.gates k + 2
  let candidates := [goubinA2BOneRand k, evenA2B k, cgvA2B 2 k,
    ksCgvA2B 2 k, recA2B 2 k, xorRecA2B 2 k, piniRecA2B 2 k, sparseRecA2B 2 k,
    strongSparseA2B 2 k, pairRecA2B 2 k, strongPairA2B 2 k]
  (logA2B k).countOps arithmetic == 2 && u < (logA2B k).size &&
  candidates.all (fun c => c.countOps outsideBinary > 0 && c.countOps arithmetic == 0 &&
    (u < c.size || (c.size == 5*k+5 && k ≤ 7)))

#eval (List.range 7).map fun i =>
  let k := i+3
  (k, Reuse.gates k+2,(evenA2B k).size,(goubinA2BOneRand k).size,
    (logA2B k).size,(sparseRecA2B 2 k).size)

end Masking.PINIJoined
