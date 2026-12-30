/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisteredCosts
public import Masking.Explore.PINIMixed.BitRegisters
public import Masking.Explore.PINIMixed.RobustRecB2A

/-!
# Addition through registered conversion cells

The two input conversions run in parallel. The middle cell adds shares
without registers. The stage budget adds the depths of the two serial
conversions. The network probes cross both cell boundaries.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed Pipeline Prefix

variable {n k : ℕ}

/-- Costs of a network with registered input and output conversions. -/
structure Budget where
  /-- Gates, including registers. -/
  gates : ℕ
  /-- Explicit registers. -/
  regs : ℕ
  /-- Independent random words. -/
  words : ℕ
  /-- Serial stage budget with independent input conversions in parallel. -/
  stages : ℕ
  deriving DecidableEq

/-- The cost of two copies of B, one share-wise addition and one A. -/
def registeredBudget (B A : RegisteredConversion n k) : Budget :=
  ⟨2 * B.size + (addGadget n k).size + A.size,
   2 * B.regCount + (addGadget n k).combinational.regCount + A.regCount,
   2 * B.randCount + (addGadget n k).randCount + A.randCount,
   B.depth regCost + A.depth regCost⟩

/-- Correctness on every tape and robust PINI at every order for the
actual composition of the four gadgets with their interface maps. -/
def RegisteredSum (B A : RegisteredConversion n k) : Prop :=
  let I := regInterp (wordInterp k)
  let C := addGadget n k
  let D := robustAdder (B.toGadget I) (C.toGadget (wordInterp k)) (A.toGadget I)
  let E := robustAdderExt (B.toGadget I) (C.toGadget (wordInterp k))
    B.glitchExt C.combinational.glitchExt A.glitchExt C.combinational.inputSrc A.inputSrc
  Implements D (xorEncoding n k) (xorEncoding n k) (fun s _ => s (.inl 0) + s (.inr 0)) ∧
    ∀ t, IsRobustPINI D E t

private theorem sum_of_cells {B A : RegisteredConversion n k}
    (cb : Implements (B.toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s))
    (ca : Implements (A.toGadget (regInterp (wordInterp k)))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s))
    (pb : ∀ t, IsRobustPINI (B.toGadget (regInterp (wordInterp k))) B.glitchExt t)
    (pa : ∀ t, IsRobustPINI (A.toGadget (regInterp (wordInterp k))) A.glitchExt t) :
    RegisteredSum B A :=
  ⟨robustAdder_implements cb (addGadget_implements n k) ca, fun t =>
    robustAdder_isRobustPINI (pb t) (addGadget_isRobustPINI n k t (fun _ => false)) (pa t)
      (B.isExtension_glitchExt _) ((addGadget n k).combinational.isExtension_glitchExt _)
      ((addGadget n k).combinational.isInputMap_inputSrc _) (A.isInputMap_inputSrc _)⟩

/-- Exact saving conditions for the direct registered adder. Zero shares
give four ties and one share gives a tie only in the word count. -/
def DirectSavings (n k : ℕ) (p : Budget) : Prop :=
  let c := robustKsAdd n k
  (c.size < p.gates ↔ 0 < n) ∧ (c.regCount < p.regs ↔ 0 < n) ∧
  (c.randCount < p.words ↔ 2 ≤ n) ∧ (c.depth regCost < p.stages ↔ 0 < n) ∧
  (n = 0 → p = ⟨0,0,0,0⟩) ∧ (n ≤ 1 → p.words = 0)

private theorem counts (B A : RegisteredConversion n k) :
    registeredBudget B A =
      ⟨2*B.size+n+A.size,2*B.regCount+A.regCount,2*B.randCount+A.randCount,
        B.depth regCost+A.depth regCost⟩ := by
  have hr : (addGadget n k).combinational.regCount = 0 := by
    simp [RegisterCircuit.regCount, MaskedCircuit.combinational]
  rw [registeredBudget, addGadget_size, hr, Nat.add_zero,
    show (addGadget n k).randCount = 0 from rfl, Nat.add_zero]

private theorem compare_counts (n k g r w a b v : ℕ)
    (hz : n = 0 → g = 0 ∧ r = 0 ∧ a = 0 ∧ b = 0)
    (hw : n ≤ 1 → w = 0 ∧ v = 0) :
    DirectSavings n k
      ⟨2*(n+(n-1)+(n*treeDepth n k + g + addGates n k)+(n*n+(n-1))+
          (n-1)*(1+maskDepth n k))+n+a,
       2*(n*treeDepth n k + r + addRegs n k + n + (n-1)*maskDepth n k)+b,
       2*((n-1)+(w+addWords n k+Product.pairs n))+v,
       (if n = 0 then 0 else maskDepth n k)+treeDepth n k⟩ := by
  obtain ⟨dg,dr,dw,dd⟩ := robustKsAdd_cost n k
  unfold DirectSavings
  dsimp only
  rw [dg,dr,dw,dd]
  by_cases hn : n = 0
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := hz hn
    obtain ⟨rfl,rfl⟩ := hw (by omega)
    subst n
    simp [treeDepth,addGates,addRegs,addWords,Product.pairs,gates,regs]
  rw [ite_eq_right hn, ite_eq_right hn, maskDepth]
  by_cases h : n ≤ 1
  · obtain ⟨rfl,rfl⟩ := hw h
    have hp : Product.pairs n = 0 := by rw [show n = 1 by omega]; rfl
    rw [addWords,hp,mul_zero]
    omega
  omega

/-- All four choices of a recursive or full-width prefix tree in each
direction give secure networks with the same strict comparison sets. -/
theorem registered_paths {B A : RegisteredConversion n k}
    (hb : B = robustRecB2A n k ∨ B = robustKsB2A n k)
    (ha : A = robustRecA2B n k ∨ A = robustKsA2B n k) :
    RegisteredSum B A ∧ DirectSavings n k (registeredBudget B A) := by
  constructor
  · apply sum_of_cells
    · rcases hb with rfl | rfl
      · exact robustRecB2A_implements n k
      · exact robustKsB2A_implements n k
    · rcases ha with rfl | rfl
      · exact robustRecA2B_implements n k
      · exact robustKsA2B_implements n k
    · rcases hb with rfl | rfl
      · exact robustRecB2A_isRobustPINI n k
      · exact robustKsB2A_isRobustPINI n k
    · rcases ha with rfl | rfl
      · exact robustRecA2B_isRobustPINI n k
      · exact robustKsA2B_isRobustPINI n k
  have l (h : n ≤ 1) : intervalWords n k = 0 ∧ treeWords n k = 0 := by
    simp [intervalWords,PINIConv.Rec.treeSum_leaf _ (show n < 2 by omega),treeWords,
      show n-1 = 0 by omega]
  have z (h : n = 0) : intervalGates n k = 0 ∧ intervalRegs n k = 0 ∧
      treeGates n k = 0 ∧ treeRegs n k = 0 := by
    subst n
    simp [intervalGates,intervalRegs,Interval.count,Interval.waitCost,
      PINIConv.Rec.treeSum_leaf _ (show 0 < 2 by decide),treeGates,treeRegs,Tree.count]
  rw [counts]
  rcases hb with rfl | rfl
  · obtain ⟨g,r,w,d⟩ := robustRecB2A_cost n k
    rw [g,r,w,d,intervalMaskGates,intervalMaskRegs,intervalMaskWords]
    rcases ha with rfl | rfl
    · obtain ⟨i,j,u,v⟩ := robustRecA2B_cost n k
      rw [i,j,u,v]
      exact compare_counts _ _ _ _ _ _ _ _ (fun h => by have := z h; tauto)
        (fun h => by have := l h; tauto)
    · obtain ⟨i,j,u,v⟩ := robustKsA2B_cost n k
      rw [i,j,u,v]
      exact compare_counts _ _ _ _ _ _ _ _ z l
  · obtain ⟨g,r,w,d⟩ := robustKsB2A_cost n k
    rw [g,r,w,d,maskGates,maskRegs,maskWords]
    rcases ha with rfl | rfl
    · obtain ⟨i,j,u,v⟩ := robustRecA2B_cost n k
      rw [i,j,u,v]
      exact compare_counts _ _ _ _ _ _ _ _ (fun h => by have := z h; tauto)
        (fun h => (l h).symm)
    · obtain ⟨i,j,u,v⟩ := robustKsA2B_cost n k
      rw [i,j,u,v]
      exact compare_counts _ _ _ _ _ _ _ _ (fun h => by have := z h; tauto)
        (fun h => by have := l h; tauto)

/-- The two registered paths with the serial return use two or one
random words in each input conversion. -/
theorem two_registered_costs (k : ℕ) :
    RegisteredSum (robustB2A k) (robustA2B k) ∧
    RegisteredSum (oneRandRobustB2A k) (robustA2B k) ∧
    registeredBudget (robustB2A k) (robustA2B k) =
      ⟨(registeredAdderCost k).1,(registeredAdderCost k).2.1,(registeredAdderCost k).2.2,
        registeredAdderStages k⟩ ∧
    registeredBudget (oneRandRobustB2A k) (robustA2B k) =
      if k ≤ 1 then ⟨30,8,2,3⟩ else ⟨27*k+18,9*k+2,6,2*k+2⟩ := by
  refine ⟨⟨registeredAdder_implements k,registeredAdder_isRobustPINI k⟩,
    sum_of_cells (oneRandRobustB2A_implements k) (robustA2B_implements k)
      (oneRandRobustB2A_isRobustPINI k) (robustA2B_isRobustPINI k),rfl,?_⟩
  obtain ⟨g,r,d,w⟩ := oneRandRobustB2A_cost k
  rw [counts,g,r,w,← latency,← latency,d]
  split
  next hk =>
    obtain ⟨i,j,u,v⟩ := robustA2B_cost_small k hk
    rw [i,j,u,v,show k-1 = 0 by omega]
  next hk =>
    obtain ⟨i,j,u,v⟩ := robustA2B_cost k (by omega)
    rw [i,j,u,v]
    congr 1 <;> omega

/-- Strict savings over the path with one random word per B2A.
For the two-word path use `PINIMixed.robustKsAdd_vs_registeredAdder`. -/
theorem registered_one_word_comparison (k : ℕ) :
    let c := robustKsAdd 2 k
    let p := registeredBudget (oneRandRobustB2A k) (robustA2B k)
    (c.size < p.gates ↔ k = 3 ∨ k = 5 ∨ k = 8 ∨ k = 9 ∨ 11 ≤ k) ∧
    (c.regCount < p.regs ↔ k = 17 ∨ 21 ≤ k) ∧
    (c.randCount < p.words ↔ 2 ≤ k ∧ k ≤ 5) ∧
    (c.depth regCost < p.stages ↔ 2 ≤ k) := by
  dsimp only
  obtain ⟨g,r,w,d⟩ := robustKsAdd_two k
  rw [g,r,w,d,(two_registered_costs k).2.2.2]
  generalize h : ksRounds k = j
  have hj := (prefix_interval k j).mp h
  by_cases hu : 8 ≤ j
  · have := width_large_rounds k j h hu
    rw [ite_eq_right (show ¬k ≤ 1 by omega)]
    dsimp only
    omega
  interval_cases j <;> norm_num at hj <;> split <;> dsimp only <;> omega

end Masking.PINIJoined
