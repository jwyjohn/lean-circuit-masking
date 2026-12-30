/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.SumPaths

/-!
# Many operands through either registered conversion tree

Each input conversion already contains a complete prefix addition at
positive share count. The conversion path has a depth independent of
the operand count. The carry-save sum has even depth and the path has
odd depth at positive share count.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix SumRows PINIJoined
variable {n k : ℕ} {B A : RegisteredConversion n k}

/-- The four choices of conversion stages realize the full budget for every length. -/
theorem compiled_totals (hb : B = robustRecB2A n k ∨ B = robustKsB2A n k)
    (ha : A = robustRecA2B n k ∨ A = robustKsA2B n k) (m : ℕ) :
    ∃ c : RegisteredTotal n k m, TotalSpec c (xorEncoding n k) (totalBudget B A m) := by
  obtain ⟨F,ef,hf⟩ : ∃ F : Stage n k (Fin 1) (Fin 1), B = F.circuit ∧
      Implements (F.circuit.toGadget (regInterp (wordInterp k)))
        (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s) := by
    rcases hb with rfl | rfl
    · refine ⟨MaskedSum.intervalConversion n k,Stage.indexedCircuit_eq _,?_⟩
      rw [← Stage.indexedCircuit_eq]
      exact robustRecB2A_implements n k
    exact ⟨MaskedSum.conversion n k,rfl,robustKsB2A_implements n k⟩
  obtain ⟨H,eh,hh⟩ : ∃ H : Stage n k (Fin 1) (Fin 1), A = H.circuit ∧
      Implements (H.circuit.toGadget (regInterp (wordInterp k)))
        (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s) := by
    rcases ha with rfl | rfl
    · refine ⟨(Interval.convert n k (0 : Fin 1)).box.stage,Stage.indexedCircuit_eq _,?_⟩
      rw [← Stage.indexedCircuit_eq]
      exact robustRecA2B_implements n k
    exact ⟨(Tree.convert n k (0 : Fin 1)).stage,rfl,robustKsA2B_implements n k⟩
  rw [ef,eh]
  exact ⟨_,TotalPath.spec F _ hf H hh m⟩

namespace Pipeline.SumRows

private theorem input_bounds (hb : B = robustRecB2A n k ∨ B = robustKsB2A n k) :
    addGates n k+n ≤ B.size ∧ addRegs n k+n ≤ B.regCount ∧
    addWords n k+(n-1) ≤ B.randCount ∧
    B.depth regCost = if n = 0 then 0 else maskDepth n k := by
  rcases hb with rfl | rfl
  · obtain ⟨g,r,w,d⟩ := robustRecB2A_cost n k
    rw [g,r,w,d,intervalMaskGates,intervalMaskRegs,intervalMaskWords]
    omega
  obtain ⟨g,r,w,d⟩ := robustKsB2A_cost n k
  rw [g,r,w,d,maskGates,maskRegs,maskWords]
  omega

/-- The depth comparison uses only the operand count, share count and width. -/
def pathCut (n k m : ℕ) := CSA.levels (m+1) ≤ 2*treeDepth n k

private theorem path_depth (hn : 0 < n) (m : ℕ) :
    (sumDepth n k m < maskDepth n k + treeDepth n k ↔ pathCut n k m) ∧
    (maskDepth n k + treeDepth n k < sumDepth n k m ↔ ¬ pathCut n k m) := by
  rw [sumDepth,ite_eq_right (by omega),maskDepth,pathCut,csaDepth]
  split
  · have h : treeDepth n k = 2*(Nat.clog 2 n * (ksRounds k+1)) := by
      unfold treeDepth addDepth
      ring
    rw [CSA.levels,h]
    omega
  · obtain rfl : m = 0 := by omega
    rw [show CSA.levels (0+1) = 0 by decide]
    omega

private theorem more (b a s u m : ℕ) (hu : u ≤ m*a) (h : a+s ≤ b) :
    u+s ≤ (m+1)*b := by
  have := Nat.mul_le_mul_left m (show a ≤ b by omega)
  rw [Nat.succ_mul]
  omega

end Pipeline.SumRows

/-- Strict conditions for all four conversion paths. The first three
resources never increase. The two depths tie only at zero shares. -/
theorem robustCsaSum_vs_path (hb : B = robustRecB2A n k ∨ B = robustKsB2A n k)
    (ha : A = robustRecA2B n k ∨ A = robustKsA2B n k) (m : ℕ) :
    let c := robustCsaSum n k m
    let p := totalBudget B A m
    c.size ≤ p.gates ∧ c.regCount ≤ p.regs ∧ c.randCount ≤ p.words ∧
    (c.size < p.gates ↔ 0 < n) ∧ (c.regCount < p.regs ↔ 0 < n) ∧
    (c.randCount < p.words ↔ 2 ≤ n) ∧
    (c.depth regCost < p.stages ↔ 0 < n ∧ pathCut n k m) ∧
    (p.stages < c.depth regCost ↔ 0 < n ∧ ¬ pathCut n k m) := by
  dsimp only [totalBudget]
  obtain ⟨g,q,w,d⟩ := robustCsaSum_cost n k m
  obtain ⟨a,b,c,_⟩ := counts n k m
  obtain ⟨i,j,u,v⟩ := input_bounds hb
  have e : A.depth regCost = treeDepth n k :=
    ha.elim (fun h => h ▸ (robustRecA2B_cost n k).2.2.2) (fun h => h ▸ (robustKsA2B_cost n k).2.2.2)
  rw [g,q,w,d,v,e]
  have xg := more _ _ _ _ _ a i
  have xr := more _ _ _ _ _ b j
  have xw := more _ _ _ _ _ c u
  obtain ⟨_,_,_,_,hz,hw⟩ := (registered_paths hb ha).2
  rw [← totalBudget_one] at hz hw
  by_cases hn : 0 < n
  · rw [ite_eq_right (by omega), (path_depth hn m).1,(path_depth hn m).2]
    simp only [hn,true_and,iff_self,and_true]
    have sg : sumGates n k m < (m+1)*B.size + m*n + A.size := by omega
    have sr : sumRegs n k m < (m+1)*B.regCount + A.regCount := by omega
    by_cases h : 2 ≤ n
    · have sw : sumWords n k m < (m+1)*B.randCount + A.randCount := by omega
      simp [sg,sr,sw,sg.le,sr.le,sw.le,h]
    have z := hw (by omega)
    simp only [totalBudget] at z
    rw [show B.randCount = 0 by omega, Nat.mul_zero,show A.randCount = 0 by omega]
    rw [show addWords n k = 0 by omega,Nat.mul_zero] at c
    simp [sg,sr,sg.le,sr.le,show sumWords n k m = 0 by omega,h]
  obtain rfl : n = 0 := by omega
  specialize hz rfl
  simp only [totalBudget,Budget.mk.injEq] at hz
  rw [show B.size = 0 by omega,show B.regCount = 0 by omega,show B.randCount = 0 by omega]
  simp [sumDepth,treeDepth,sumGates,sumRegs,sumWords,charge,SumRows.count,addGates,
    addRegs,addWords,gates,regs,Product.pairs,show A.size = 0 by omega,
    show A.regCount = 0 by omega,show A.randCount = 0 by omega]

end Masking.PINIMixed
