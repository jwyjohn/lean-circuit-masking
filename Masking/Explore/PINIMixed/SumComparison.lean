/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.SumBounds
public import Masking.Explore.PINIJoined.RegisteredPaths

/-!
# Chain and balanced prefix budgets for many operands

Count all adders and the registers on the shorter paths. The same
strict count comparisons hold if all external waits are omitted.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Prefix SumRows PINIJoined

namespace Pipeline.SumRows

/-- Budget for m additions, h serial levels and u single-register waits. -/
def direct (n k m h u : ℕ) : Budget :=
  ⟨m*addGates n k+u,m*addRegs n k+u,m*addWords n k,if n = 0 then 0 else h*addDepth k⟩

/-- The chain delays successive operands by zero through m-1 adder latencies. -/
def chain (n k m : ℕ) : Budget := direct n k m m (m*(m-1)/2*n*addDepth k)

/-- Each short leaf needs one adder latency in the balanced tree. -/
def balanced (n k m : ℕ) : Budget :=
  let h := Nat.clog 2 (m+1)
  direct n k m h ((2^h-(m+1))*n*addDepth k)

/-- Non-strict bounds and all strict comparisons, including ties. -/
def Comparison {n k m : ℕ} (c : RegisteredTotal n k m) (b : Budget)
    (g w d : Prop) : Prop :=
  c.size ≤ b.gates ∧ c.regCount ≤ b.regs ∧ c.randCount ≤ b.words ∧
  c.depth regCost ≤ b.stages ∧ (c.size < b.gates ↔ g) ∧
  (c.regCount < b.regs ↔ g) ∧ (c.randCount < b.words ↔ w) ∧ (c.depth regCost < b.stages ↔ d)

/-- Counts compare the same way for any external wait charge vanishing
at zero shares and at fewer than three operands. -/
theorem direct_comparison (n k m h u : ℕ) (hu : n = 0 ∨ m ≤ 1 → u = 0)
    (hd : csaDepth (m+1) k ≤ h*addDepth k) {d : Prop}
    (he : csaDepth (m+1) k < h*addDepth k ↔ d) :
    Comparison (robustCsaSum n k m) (direct n k m h u)
      (0 < n ∧ 2 ≤ m) (2 ≤ n ∧ 2 ≤ m) (0 < n ∧ d) := by
  obtain ⟨g,q,w,e⟩ := robustCsaSum_cost n k m
  have hc := counts n k m
  simp only [Comparison,direct,g,q,w,e,sumDepth]
  rw [← he]
  by_cases hz : n = 0 ∨ m ≤ 1
  · rw [hu hz]
    split <;> omega
  split <;> omega

end Pipeline.SumRows

/-- From three operands on the chain has greater depth and more gates
and registers for n positive. The word saving requires at least two shares. -/
theorem robustCsaSum_vs_chain (n k m : ℕ) :
    Comparison (robustCsaSum n k m) (chain n k m)
      (0 < n ∧ 2 ≤ m) (2 ≤ n ∧ 2 ≤ m) (0 < n ∧ 2 ≤ m) := by
  apply direct_comparison _ _ _ _ _ _ (chain_depth k m).1 (chain_depth k m).2
  rintro (rfl|h)
  · simp
  interval_cases m <;> simp

/-- Against the balanced tree only the depth saving depends on the width. -/
theorem robustCsaSum_vs_balanced (n k m : ℕ) :
    Comparison (robustCsaSum n k m) (balanced n k m)
      (0 < n ∧ 2 ≤ m) (2 ≤ n ∧ 2 ≤ m) (0 < n ∧ CSA.shorter (m+1) k) := by
  apply direct_comparison _ _ _ _ _ _ (CSA.depth_le (m+1) k) (CSA.depth_lt (m+1) k)
  rintro (rfl|h)
  · simp
  interval_cases m <;> simp [show Nat.clog 2 2 = 1 by decide]

end Masking.PINIMixed
