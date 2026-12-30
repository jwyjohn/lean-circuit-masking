/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Windows

/-!
# Cost thresholds for two compression designs

Each nonzero label contributes one interval. Its two comparisons use
the biased sums of `robustGeConst`. The last XOR tree costs one fewer
XOR per share than the number of labels. The widths of the two designs
can differ. Compare both word counts and numbers of random bits.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv PINIMixed PINIMixed.Pipeline Prefix

namespace Windows

/-- One residue tree followed by the parallel interval tests for `d ≥ 1`. -/
def stage (n k q d : ℕ) :=
  (RegInterval.root n k q).box.seq (parallel n k q d (2^d-2))

/-- The fixed gate count includes the residue tree. Add this many gates
per label and subtract one final XOR per share. -/
def stepG (n k : ℕ) := 2*addGates n k + 12*n

/-- Register cost per label. -/
def stepR (n k : ℕ) := 2*addRegs n k

/-- Random words per label. -/
def stepW (n k : ℕ) := 2*addWords n k

/-- The strict threshold for a fixed cost plus `2^d-1` equal increments. -/
def cheaper (cost base step d : ℕ) : Prop :=
  cost < base ∨ (0 < step ∧ (cost-base)/step < 2^d-1)

/-- This threshold includes the cases of zero increments and ties. -/
theorem cheaper_iff (cost base step d : ℕ) :
    cheaper cost base step d ↔ cost < base + (2^d-1)*step := by
  unfold cheaper
  by_cases h : 0 < step
  · rw [Nat.div_lt_iff_lt_mul h]
    by_cases e : 2^d-1 = 0
    · simp [e]
    have : 0 < (2^d-1)*step := Nat.mul_pos (by omega) h
    omega
  simp [show step = 0 by omega]

end Windows
open Windows

/-- Reference circuit for positive precision. All intervals run in parallel. -/
abbrev windowCompressQ (n k q d : ℕ) : RegisteredConversion n k :=
  (Windows.stage n k q d).stage.indexedCircuit

/-- Every nonzero code has one interval. Each input and output meets
the stated range when the modulus and the code fit. -/
theorem windowCompressQ_correct (n k q d : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (hd : 0 < d) (hw : d ≤ k) :
    CorrectCompression q d ((windowCompressQ n k q d).toGadget (regInterp (wordInterp k))) := by
  intro x r i hx
  by_cases hn : n = 0
  · subst n
    have e := Nat.div_lt_self hq (by decide : 1 < 2)
    simp [compressValue,Nat.div_eq_of_lt e]
  let a := Windows.stage n k q d
  have v := (congrArg xorSum (a.stage.output x r i)).trans (a.correct x r i)
  have e := treeValue_represents q (List.ofFn (x 0)) hq hk (by
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact hx j)
  rw [List.map_ofFn,List.sum_ofFn] at e
  exact (congrArg BitVec.toNat v).trans ((combine_eq (Nat.pos_of_ne_zero hn) hk hd hw _
    (e.trans_lt (Nat.mod_lt _ hq))).trans (congrArg (compressValue q d) e))

/-- The reference has complete ports, correct marks and robust PINI at every order. -/
theorem windowCompressQ_spec (n k q d t : ℕ) :
    let c := windowCompressQ n k q d
    c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program ∧
      IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t := by
  let a := (Windows.stage n k q d).stage
  refine ⟨a.valid.1,a.valid.2,Stage.indexMarks_eq _,?_⟩
  rw [windowCompressQ,Stage.indexedCircuit_eq]
  exact a.secure t

/-- Count the emitted gates, registers, random words and common depth. -/
theorem windowCompressQ_cost (n k q d : ℕ) (hd : 0 < d) :
    let c := windowCompressQ n k q d
    c.size + n = intervalQGates n k + (2^d-1)*stepG n k ∧
    c.regCount = intervalQRegs n k + (2^d-1)*stepR n k ∧
    c.randCount = intervalQWords n k + (2^d-1)*stepW n k ∧
    c.depth regCost = if n = 0 then 0 else Nat.clog 2 n * RegSum.depth k + addDepth k := by
  rw [windowCompressQ,Stage.indexedCircuit_eq]
  have h := (Windows.stage n k q d).cost (by decide) (by
    rintro rfl
    simp [RegInterval.count, RegInterval.wait,Rec.treeSum_leaf _ (by decide : 0 < 2),
      addGates,gates])
  obtain ⟨a,b,c,e⟩ := h
  have u : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  dsimp only
  rw [show 2^d-1 = 2^d-2+1 by omega]
  refine ⟨?_,b,c,e⟩
  rw [a,stepG]
  unfold intervalQGates
  ring

/-- Exact break-even tests for arbitrary widths `k` (reciprocal) and
`w` (intervals). The last comparison counts random bits. -/
theorem compression_prices (n k w q d : ℕ) (hd : 0 < d) :
    let a := robustCompressQ n k q d
    let b := windowCompressQ n w q d
    let g := Compress.prepGates n k q + csaGates n k + 2*n
    (a.size < b.size ↔ cheaper g (intervalQGates n w) (stepG n w) d) ∧
    (a.regCount < b.regCount ↔ cheaper (csaRegs n k) (intervalQRegs n w) (stepR n w) d) ∧
    (a.randCount < b.randCount ↔ cheaper (csaWords n k) (intervalQWords n w) (stepW n w) d) ∧
    (a.depth regCost < b.depth regCost ↔
      0 < n ∧ csaDepth n k < Nat.clog 2 n*RegSum.depth w + addDepth w) ∧
    (k*a.randCount < w*b.randCount ↔
      cheaper (k*csaWords n k) (w*intervalQWords n w) (w*stepW n w) d) := by
  obtain ⟨g,r,u,e⟩ := robustCompressQ_cost n k q d
  obtain ⟨G,R,U,E⟩ := windowCompressQ_cost n w q d hd
  dsimp only
  simp only [cheaper_iff,g,r,u,e,R,U,E,Nat.mul_add w,Nat.mul_left_comm w (2^d-1)]
  refine ⟨by omega,trivial,trivial,?_,trivial⟩
  split <;> omega

/-- Gate threshold after erasure. Erasure preserves both word counts. -/
theorem compression_erased_price (n k w q d : ℕ) (hd : 0 < d) :
    let a := compressQ n k q d
    let b := eraseRegisters (windowCompressQ n w q d)
    (a.size < b.size ↔ cheaper (a.size+n+intervalQRegs n w)
      (intervalQGates n w) (stepG n w-stepR n w) d) ∧
    (a.randCount < b.randCount ↔ cheaper (csaWords n k) (intervalQWords n w) (stepW n w) d) := by
  obtain ⟨g,r,u,_⟩ := windowCompressQ_cost n w q d hd
  obtain ⟨h,t⟩ := eraseRegisters_cost _ (windowCompressQ_spec n w q d 0).2.2.1
  have hr : (robustKsAdd n w).regCount ≤ (robustKsAdd n w).size :=
    (Finset.card_filter_le _ _).trans (by simp)
  rw [(robustKsAdd_cost n w).2.1,(robustKsAdd_cost n w).1] at hr
  have he : (2^d-1)*stepR n w ≤ (2^d-1)*stepG n w :=
    Nat.mul_le_mul_left _ (by unfold stepR stepG; omega)
  dsimp only
  rw [cheaper_iff,cheaper_iff,Nat.mul_sub,t,u,(compressQ_cost n k q d).2]
  exact ⟨by omega,Iff.rfl⟩

end Masking.PINIModQ
