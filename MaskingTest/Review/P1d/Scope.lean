/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.DirectWords
import Masking.Explore.PINILimits.PrefixTape
import Masking.Explore.PINILimits.SeparateArithmetic
import Masking.Explore.PINILimits.ThirteenRows
import Masking.Explore.PINILimits.TwentyThree
import Masking.Explore.PINIConv.WordSaving
import Masking.Tools.FastCheck.Decide

/-! Check row membership, real prefix wires and the joint word interval. -/

namespace MaskingTest.Review.P1d

open Masking Masking.PINILimits Masking.PINIConv Masking.PINIConv.Direct Masking.A2BCostAlt

variable {n k : ℕ}

private def plain : A2BCircuit 2 := MaskedCircuit.build 1 2 2 1 0 do
  let p ← Word.xor 0 1
  let c ← Word.shl (← Word.and 0 1) 1
  pure [[p,c]]

example : SeparateArithmetic plain ∧ plain.size = 3 ∧
    Implements (plain.toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) id ∧
    ¬ IsPINI (plain.toGadget (wordInterp 2)) 1 := by
  have h : Implements (plain.toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2))
      (xorEncoding 2 2) id := by
    have e : ∀ a b : BitVec 2, (a ^^^ b) ^^^ ((a &&& b) <<< 1) = a + b := by decide
    intro x r i
    rw [Subsingleton.elim i 0]
    change xorSum _ = ∑ j, x 0 j
    rw [xorSum_two,Fin.sum_univ_two]
    exact e _ _
  exact ⟨separateArithmetic_of_zero _ rfl,rfl,h,fun hp =>
    (by decide : ¬ 1 ≤ 0) (one_le_randCount_of_isPINI_a2b (by decide) plain h hp)⟩

example : ¬ SeparateArithmetic thirteen :=
  fun h => (by decide : ¬ 2 ≤ 1) ((thirteen_budget_iff 1).mp h.rows)

#guard twentyThree.countOps arithmetic == 0

example (k : ℕ) : SeparateArithmetic (reuse k) :=
  separateArithmetic_of_zero _ (reuse_spec k).2.2.2.1

#guard !fastIsSNI thirteen 1
#guard [2,3].all fun k => !fastIsPINI (reuse k) 1

private def row (k : ℕ) :=
  (2 * Nat.clog 2 k - 1, (goubinA2BOneRand k).size, (reuse k).size + 2,
    (piniRecA2B 2 k).size)

#guard [0,1,2,3,4,8,16,32,64].map row ==
  [(0,10,2,29), (0,10,2,29), (1,15,11,29), (3,20,20,29), (3,25,25,53),
   (5,45,43,77), (7,85,63,101), (9,165,80,125), (11,325,96,149)]

#guard [0,1,2,3,4,8,16,32,64].all fun k =>
  [goubinA2BOneRand k, reuse k, piniRecA2B 2 k].all fun c => c.countOps arithmetic == 0

#guard [(3,32),(4,32),(8,2),(8,32),(16,32)].map (fun (n,k) =>
  (directB n k,directA n k)) == [(7,60),(18,120),(215,132),(374,660),(4662,3120)]

/-- A complete two-share conversion can use the first input and the zero wire for row zero. -/
theorem two_prefixes (c : A2BCircuit k) (hw : c.Complete) (h : IsPINIA2B c) :
    PrefixTape.StoresPrefixes (c.toGadget (wordInterp k)) := by
  obtain ⟨u,hu⟩ := hw (.inl (0,0))
  let G := c.toGadget (wordInterp k)
  let w := fun i j : Fin 2 => if j = 0 then (if i = 0 then some (.input u) else none)
    else c.out 0 i
  have raw (x : Fin 2 → BitVec k) (r) :
      G.wire (w 0 0) (fun _ => x) r = x 0 :=
    c.toGadget_wire_input_share _ _ _ _ _ hu
  have zero (x : Fin 2 → BitVec k) (r) :
      G.wire (w 1 0) (fun _ => x) r = 0 := rfl
  refine ⟨w,fun _ => rfl,?_,?_⟩
  · intro i x y hxy r
    let S := Finset.univ.erase i
    have hs : S.card ≤ 1 := by simp [S,Finset.card_erase_of_mem]
    obtain ⟨e,he⟩ := (simulatable_outputs_of_isPINI h.2.2 S hs (fun _ => x)
      (fun _ => y) (fun _ l hl => hxy l (Finset.mem_erase.mp hl).1)).exists_equiv
    refine ⟨e r,fun l hl => funext fun j => ?_⟩
    fin_cases j
    · fin_cases l
      · exact (raw y _).trans ((hxy 0 hl).symm.trans (raw x _).symm)
      · exact (zero y _).trans (zero x _).symm
    · exact congrFun (he r) (0,⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩⟩)
  · intro x r j
    fin_cases j
    · change xorSum (fun i => G.wire (w i 0) (fun _ => x) r) = PrefixTape.total x 0
      rw [xorSum_two, raw, zero]
      simp [PrefixTape.total,Fin.sum_univ_two]
    · have he : PrefixTape.total x 1 = ∑ i, x i := by
        simp [PrefixTape.total,Fin.sum_univ_two]
      exact (h.2.1 (fun _ => x) r 0).trans he.symm

example (k : ℕ) :
    PrefixTape.StoresPrefixes ((goubinA2BOneRand k).toGadget (wordInterp k)) :=
  two_prefixes _ (MaskedCircuit.complete_build 1 2 2 1 1 (goubinA2BOneRandBody k))
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinA2BOneRand_buildOk k),
      goubinA2BOneRand_implements k,goubinA2BOneRand_isPINI k 1⟩

/-- The circuit with two random words per pair satisfies the four interval premises. -/
theorem pair_a2b_interval (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ m, IsLeast (wordCosts n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k)) m ∧
      n - n / k ≤ m ∧ m ≤ 2 * ksRounds k * pairCount (n+1) ∧
      2 * ksRounds k * pairCount (n+1) < directA (n+1) k :=
  two_per_pair_interval hn hk (pairRecA2B (n+1) k) (pairRecA2B_valid _ _).1
    (pairRecA2B_implements _ _) (pairRecA2B_isPINI _ _ _) (pairRecA2B_cost _ _).2

end MaskingTest.Review.P1d
