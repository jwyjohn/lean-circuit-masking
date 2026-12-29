/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.RecGrowth
import Masking.Explore.PINIConv.RefreshProgram
import Masking.LowerBounds.Refresh.Uniformity
import Masking.Tools.FastCheck.Decide

/-!
# Decision theorems and cost comparisons for the recursive conversions
-/

namespace Masking.PINIConv

private def emptyCheck (k : ℕ) (c : Rec.Circuit 0 k) (i o : Encoding 0 (BitVec k)) : Bool :=
  fastIsProbingSecure c i 0 &&
    decide (HasUniformOutput (c.toGadget (wordInterp k)) (fun _ _ => 0) 0 o 0)

#guard [0, 1, 2].all fun k =>
  let b := xorEncoding 0 k
  let a := addEncoding 0 (BitVec k)
  emptyCheck k (recA2B 0 k) a b && emptyCheck k (recB2A 0 k) b a &&
  emptyCheck k (xorRecA2B 0 k) a b && emptyCheck k (xorRecB2A 0 k) b a

example (n k : ℕ) :
    fastIsNI (recB2A n k) (n - 1) = true ∧ fastIsSNI (recB2A n k) (n - 1) = true ∧
    fastIsPINI (recB2A n k) (n - 1) = true :=
  ⟨(fastIsNI_iff _ _).mpr (recB2A_isNI n k), (fastIsSNI_iff _ _).mpr (recB2A_isSNI n k),
    (fastIsPINI_iff _ _).mpr (recB2A_isPINI n k _)⟩

#guard (List.range 24).all fun n => (List.range 70).all fun k =>
  let t := ksRounds k * n ^ 2
  recB2AGates n k ≤ 27 * t && recB2ARand n k ≤ 6 * t &&
  decide (recA2BGates n k < ksCgvGates n k + 1) == decide (n ≠ 2) &&
  decide (recA2BRand n k < ksCgvRand n k) == decide (3 ≤ n) &&
  decide (recA2BGates n k < cgvA2BGates n k + 1) ==
    decide (n ≤ 1 ∨ n = 2 ∧ (k = 3 ∨ k = 5 ∨ 8 ≤ k) ∨ 3 ≤ n ∧ 2 ≤ k ∨ 5 ≤ n) &&
  decide (recA2BRand n k < cgvA2BRand n k) ==
    decide (n = 2 ∧ (k = 3 ∨ k = 9 ∨ 12 ≤ k) ∨ 3 ≤ n ∧ 2 ≤ k ∨ 6 ≤ n) &&
  decide (recB2AGates n k < ksB2AGates n k + 1) == decide (n ≤ 1 ∨ 4 ≤ n) &&
  decide (recB2ARand n k < ksB2ARand n k) == decide (4 ≤ n)

private def fits (initial step limit k : ℕ) : Bool :=
  letI : Decidable (B2A.WidthFits initial step limit k) := by unfold B2A.WidthFits; infer_instance
  decide (B2A.WidthFits initial step limit k)

#guard (List.range 14).all fun n => (List.range 100).all fun k =>
  let g := fits (recB2AGates n 1) (Rec.gateStep n)
  let r := fits (recB2ARand n 1) (Rec.randStep n)
  g (bczGates n + 1) k == decide (recB2AGates n k < bczGates n + 1) &&
  g (coronGates n + 1) k == decide (recB2AGates n k < coronGates n + 1) &&
  r (bczRand n) k == decide (recB2ARand n k < bczRand n) &&
  r (coronRand n) k == decide (recB2ARand n k < coronRand n)

#eval [32, 64].map fun k =>
  let ns := (List.range 24).drop 2
  (k, ns.find? (fun n => recB2AGates n k < bczGates n + 1),
      ns.find? (fun n => recB2AGates n k < coronGates n + 1),
      ns.find? (fun n => recB2ARand n k < bczRand n),
      ns.find? (fun n => recB2ARand n k < coronRand n))

end Masking.PINIConv
