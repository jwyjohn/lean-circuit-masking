/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredA2B
public import Masking.Explore.PINIModQ.RegisteredCosts
public import Masking.Explore.PINIModQ.TreeBounds
public import Masking.Explore.PINIModQ.Levels

/-!
# Comparisons for the registered residue tree

Each internal node uses the full share count. The additional latency
also applies to the delay lines on the short branches.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline Prefix PINIConv

/-- The extra cost of the modulus over the registered tree for word addition. -/
theorem robustA2BQ_difference (n k q : ℕ) :
    let a := robustKsA2B n k
    let c := robustA2BQ n k q
    let h := Nat.clog 2 n
    let u := (2^h-n)*(n*(addDepth k+2))
    c.size = a.size + ((n-1)*(addGates n k + gates n + (addDepth k+9)*n) + u) ∧
    c.regCount = a.regCount + ((n-1)*(addRegs n k + regs n + (addDepth k+2)*n) + u) ∧
    c.randCount = a.randCount + (n-1)*((2*ksRounds k+1)*Product.pairs n) ∧
    c.depth regCost = a.depth regCost + h*(addDepth k+2) := by
  dsimp only
  obtain ⟨a,b,c,d⟩ := robustA2BQ_cost n k q
  obtain ⟨g,r,w,e⟩ := robustKsA2B_cost n k
  rw [a,b,c,d,g,r,w,e,treeGates,treeRegs,PINIMixed.treeWords,treeDepth,
    Tree.count,Tree.count,RegSum.size,RegSum.registers,RegSum.words,RegSum.depth,addWords]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- All four costs strictly increase at two or more shares. -/
theorem robustA2BQ_vs_robustKsA2B (n k q : ℕ) :
    let c := robustA2BQ n k q
    let a := robustKsA2B n k
    (a.size < c.size ↔ 2 ≤ n) ∧ (a.regCount < c.regCount ↔ 2 ≤ n) ∧
    (a.randCount < c.randCount ↔ 2 ≤ n) ∧ (a.depth regCost < c.depth regCost ↔ 2 ≤ n) := by
  dsimp only
  obtain ⟨g,r,w,d⟩ := robustA2BQ_difference n k q
  rw [g,r,w,d]
  by_cases hn : 2 ≤ n
  · have hd := Nat.clog_pos (b := 2) (by decide) hn
    have hn' : 0 < n-1 := by omega
    have hp : 0 < Product.pairs n := by
      unfold Product.pairs
      have := Nat.mul_le_mul hn hn'
      omega
    simp only [lt_add_iff_pos_right,iff_true_intro hn,iff_true]
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp

/-- A finite sum of local charges gives both signed differences from the ordinary tree. -/
theorem robustA2BQ_vs_recA2BQ_difference (n k q : ℕ) :
    let h := Nat.clog 2 n
    let c := robustA2BQ n k q
    let a := recA2BQ n k q
    (c.size : ℤ) - a.size =
      ↑(n*(n-1)+(n-1)*RegSum.size n k+(2^h-n)*(n*RegSum.depth k)) -
        (byLevel (treeAdder k 0).nodeGates n : ℤ) ∧
    (c.randCount : ℤ) - a.randCount =
      ↑((n-1)*RegSum.words n k) - (byLevel (PINIModQ.treeWords k) n : ℤ) := by
  dsimp only
  rw [(robustA2BQ_cost n k q).1,(robustA2BQ_cost n k q).2.2.1,
    (recA2BQ_cost n k q).1,(recA2BQ_cost n k q).2,recA2BQGates,recA2BQRand,
    treeSum_byLevel,treeSum_byLevel]
  exact ⟨rfl,rfl⟩

private theorem gates_lt (n k q : ℕ) (hn : 2 ≤ n) :
    (recA2BQ n k q).size < (n-1)*RegSum.size n k := by
  rw [(RegSum.polynomial n k).1]
  have hj := one_le_ksRounds k
  by_cases two : n = 2
  · subst n
    rw [(recA2BQ_cost 2 k q).1]
    norm_num [recA2BQGates,Rec.treeSum,treeGates_eq]
    omega
  refine lt_of_le_of_lt ((recA2BQ_bounds q).1.upper n k) ?_
  have hm := Nat.mul_le_mul_right ((36*ksRounds k+9)*n^2+15*n) (show 2 ≤ n-1 by omega)
  apply lt_of_lt_of_le _ hm
  ring_nf
  have : 0 < ksRounds k * n^2 := by positivity
  omega

private theorem tape_lt (n k q : ℕ) (hn : 4 ≤ n) :
    (recA2BQ n k q).randCount < (n-1)*RegSum.words n k := by
  have hj := one_le_ksRounds k
  unfold RegSum.words Product.pairs
  by_cases small : n < 6
  · rw [(recA2BQ_cost n k q).2]
    rcases show n = 4 ∨ n = 5 by omega with rfl | rfl <;>
      norm_num [recA2BQRand,Rec.treeSum,treeWords_eq] <;> omega
  let p := n*(n-1)/2
  have hp : 8*n^2 < 20*p := by
    have h := Nat.mul_le_mul_right n (show 6 ≤ n by omega)
    rw [← pow_two] at h
    have := Rec.pairs n
    unfold p
    omega
  calc
    _ ≤ 8*ksRounds k*n^2 := (recA2BQ_bounds q).2.upper n k
    _ = ksRounds k*(8*n^2) := by ring
    _ < ksRounds k*(20*p) := Nat.mul_lt_mul_of_pos_left hp hj
    _ = 5*(4*ksRounds k*p) := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right p (by omega))

/-- The registered tree saves random words at exactly two and three shares.
The ordinary recursive tree saves gates at every nontrivial share count. -/
theorem robustA2BQ_vs_recA2BQ (n k q : ℕ) :
    let c := robustA2BQ n k q
    let a := recA2BQ n k q
    (a.size < c.size ↔ 2 ≤ n) ∧ a.size ≤ c.size ∧
    (c.randCount < a.randCount ↔ n = 2 ∨ n = 3) ∧ (a.randCount < c.randCount ↔ 4 ≤ n) := by
  dsimp only
  rw [(robustA2BQ_cost n k q).1,(robustA2BQ_cost n k q).2.2.1]
  by_cases hn : 2 ≤ n
  · have g := gates_lt n k q hn
    refine ⟨by omega,by omega,?_⟩
    by_cases big : 4 ≤ n
    · have := tape_lt n k q big
      omega
    rw [(recA2BQ_cost n k q).2]
    have := one_le_ksRounds k
    rcases show n = 2 ∨ n = 3 by omega with rfl | rfl <;>
      norm_num [recA2BQRand,Rec.treeSum,treeWords_eq,RegSum.words,Product.pairs] <;> omega
  rw [(recA2BQ_cost n k q).1,(recA2BQ_cost n k q).2]
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;>
    simp [recA2BQGates,recA2BQRand,Rec.treeSum]

end Masking.PINIModQ
