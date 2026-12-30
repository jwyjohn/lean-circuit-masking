/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.StrongPair
import Masking.Explore.PINIConv.Joint
import Masking.Explore.PINIConv.SplitMinima
import Masking.Explore.PINIConv.DepthGrowth
import Masking.Tools.FastCheck.Decide

/-! Check the order, cost and depth boundaries of the direct trees. -/

namespace MaskingTest.Review.P2f

open Masking Masking.PINIConv

private theorem trivial_inputs {n k : ℕ} (c : Rec.Circuit n k) (t : ℕ)
    (h : n = 0 ∨ k = 0) : IsSNI (c.toGadget (wordInterp k)) t := by
  intro P O _
  refine ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_of_pointwise ?_⟩
  intro x y _ _
  have e : x = y := by
    funext i j
    rcases h with rfl | rfl
    · exact j.elim0
    exact (by decide : ∀ a b : BitVec 0, a = b) _ _
  rw [e]

private theorem single {k : ℕ} (c : Rec.Circuit 1 k)
    (h : Implements (c.toGadget (wordInterp k)) (addEncoding 1 (BitVec k))
      (xorEncoding 1 k) (fun s => s)) (hk : k ≠ 0) :
    ¬ IsSNI (c.toGadget (wordInterp k)) 1 := by
  intro hs
  have out := ((isSNI_one_iff_wire _).mp hs).2 0 0
  obtain ⟨e, he⟩ := (out (fun _ _ => 0) (fun _ _ => 1) (by simp [AgreeOn])).exists_equiv
  have val (x : BitVec k) (r : Fin c.randCount → BitVec k) :
      (c.toGadget (wordInterp k)).output (fun _ _ => x) r 0 0 = x := by
    simpa [xorEncoding, addEncoding, xorSum_succ, xorSum_zero] using h (fun _ _ => x) r 0
  have eq : (1 : BitVec k) = 0 := (val 1 (e (fun _ => 0))).symm.trans
    ((he (fun _ => 0)).trans (val 0 (fun _ => 0)))
  have := congrArg BitVec.toNat eq
  simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow hk)] at this

/-- At order one the only exception for either direct tree is one share of positive width. -/
theorem direct_one (n k : ℕ) :
    (IsSNI ((piniRecA2B n k).toGadget (wordInterp k)) 1 ↔ n ≠ 1 ∨ k = 0) ∧
    (IsSNI ((sparseRecA2B n k).toGadget (wordInterp k)) 1 ↔ n ≠ 1 ∨ k = 0) := by
  by_cases h : n = 0 ∨ k = 0
  · exact ⟨iff_of_true (trivial_inputs _ _ h) (by omega),
      iff_of_true (trivial_inputs _ _ h) (by omega)⟩
  by_cases hn : 2 ≤ n
  · exact ⟨iff_of_true (piniRecA2B_isSNI_one n k hn) (by omega),
      iff_of_true (sparseRecA2B_isSNI_one n k hn) (by omega)⟩
  have : n = 1 := by omega
  subst n
  exact ⟨iff_of_false (single _ (piniRecA2B_implements 1 k) (by omega)) (by omega),
    iff_of_false (single _ (sparseRecA2B_implements 1 k) (by omega)) (by omega)⟩

example : Direct.Early 1 ({0} : Finset (Fin 3)) ∧
    ¬ Direct.Early 1 ({1} : Finset (Fin 3)) ∧
    ¬ Direct.Early 0 ({2} : Finset (Fin 3)) := by
  simp [Direct.Early]

example (n k : ℕ) : pairRecA2B n k = eraseRegisters (PINIMixed.robustRecA2B n k) := rfl

example (b k : ℕ) (c : Rec.Circuit 0 k) : Depth.Cert c 1 b := by
  intro x h
  simp [Depth.peak] at h

private def charge (n : ℕ) : ℕ := if n ≤ 2 then 1 else 4

/-- A nondecreasing size charge allows a cheaper split of six into four and two. -/
theorem split_example :
    Monotone charge ∧ Rec.treeSum charge 6 = 14 ∧
    Split.Attains (fun a b => charge (a+b)) 6 11 := by
  let g := fun a b => charge (a+b)
  have l : Split.Attains g 1 0 := .leaf (by decide)
  have p : Split.Attains g 2 1 := .node (a := 1) (b := 1) (by decide) (by decide) l l
  have q : Split.Attains g 4 6 := .node (a := 2) (b := 2) (by decide) (by decide) p p
  refine ⟨?_, ?_, Split.Attains.node (a := 4) (b := 2) (by decide) (by decide) q p⟩
  · intro a b h
    unfold charge
    split_ifs <;> omega
  norm_num [Rec.treeSum, charge]

#guard (cgvA2B 2 1).size == 17 && (strongSparseA2B 2 1).size == 30
#guard !fastIsSNI (pairRecA2B 2 2) 1
#guard (List.range 3).all fun k =>
  fastIsSNI (piniRecA2B 1 k) 1 == (k == 0) && fastIsSNI (sparseRecA2B 1 k) 1 == (k == 0)

end MaskingTest.Review.P2f
