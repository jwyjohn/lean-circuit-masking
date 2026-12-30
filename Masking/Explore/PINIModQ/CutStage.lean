/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ParallelCuts
public import Masking.Explore.PINIMixed.RobustCsaA2B

/-!
# Registered parallel threshold corrections

The first threshold selects between the delayed input and its difference
with q. All further thresholds run alongside it at the same depth.
Each one forms two differences, selects one and computes the XOR change.
-/

@[expose] public section

namespace Masking.PINIModQ.Cuts
open PINIMixed PINIMixed.Pipeline Prefix
open PINIConv.Rec (treeSum)

/-- Gates per additional threshold, including the final XOR. -/
def stepG (n k : ℕ) := 2*addGates n k + gates n + 16*n

/-- Registers per additional threshold. -/
def stepR (n k : ℕ) := 2*addRegs n k + regs n + 4*n

/-- Gates for the first conditional subtraction. -/
def firstG (n k : ℕ) := addGates n k + gates n + (addDepth k+9)*n

/-- Registers for the first conditional subtraction. -/
def firstR (n k : ℕ) := addRegs n k + regs n + (addDepth k+2)*n

/-- One prefix addition forms a candidate with a public subtrahend. -/
def difference (n k q i : ℕ) (hn : 0 < n) : Op n k 1 1
    (fun x _ => candidate q (x 0) i)
    (addGates n k + 3*n) (addRegs n k) (addWords n k) (addDepth k) := by
  let c := RegSum.constant n k (-BitVec.ofNat k (i*q))
  let a := ((Box.delay n k (0 : Fin 1) 0).pair c).seq (adder n k)
  refine a.change ?_ (by ring) (by ring) (by omega) (by omega)
  intro x j
  change dec x 0 + (if n = 0 then 0 else -BitVec.ofNat k (i*q)) = _
  simp [candidate,hn.ne',sub_eq_add_neg]

/-- Compute the first selection directly, then XOR the other changes. -/
@[irreducible] def parallel (n k q : ℕ) (hn : 0 < n) (m : ℕ) :
    Op n k 1 1 (fun x _ => reduce q (x 0) (m+1))
      (firstG n k + m*stepG n k) (firstR n k + m*stepR n k)
      (addWords n k + Product.pairs n + m*RegSum.words n k) (addDepth k+2) := by
  induction m with
  | zero =>
    let a := (Box.delay n k (0 : Fin 1) (addDepth k)).pair (difference n k q 1 hn)
    refine (a.seq (RegSum.choose n k)).change ?_ (by unfold firstG; ring)
      (by unfold firstR; ring) (by ring) rfl
    intro x i
    change (if (candidate q (dec x 0) 1).msb then dec x 0 else candidate q (dec x 0) 1) = _
    simp [reduce,changeAt,candidate,← BitVec.xor_assoc]
  | succ m ih =>
    let p := (difference n k q (m+1) hn).pair (difference n k q (m+2) hn)
    let t : Op n k 2 1 (fun x _ => x 0 ^^^ (if (x 1).msb then x 0 else x 1))
        (gates n + 9*n) (regs n + 4*n) (Product.pairs n) 2 :=
      (((Box.delay n k (0 : Fin 2) 2).pair (RegSum.choose n k)).seq (Box.xor n k)).change
        (fun _ _ => rfl) (by ring) (by ring) (by ring) rfl
    exact ((ih.pair (p.seq t)).seq (Box.xor n k)).change (fun _ _ => rfl)
      (by unfold stepG; ring) (by unfold stepR; ring) (by unfold RegSum.words addWords; ring) rfl

/-- Cost of the carry-save layers, one modular addition and the additional tests. -/
def count (step : ℕ → ℕ) (base inc n : ℕ) :=
  if 2 ≤ n then treeSum step n + base + (n-2)*inc else 0

/-- The carry-save tree and the parallel correction use one prefix adder each
on a longest path. -/
def depth (n k : ℕ) := if 2 ≤ n then CSA.levels n + RegSum.depth k else 0

/-- One registered program with every test driven by the same carry-save sum. -/
@[irreducible] def program (n k q : ℕ) :
    Box n k 1 1 (fun x _ => reduce q (∑ j, x 0 j) (n-1))
      (count CSA.gateStep (RegSum.size n k) (stepG n k) n)
      (count CSA.regStep (RegSum.registers n k) (stepR n k) n)
      (count CSA.wordStep (RegSum.words n k) (RegSum.words n k) n)
      (depth n k) := by
  let c := CSA.convert n k (0 : Fin 1)
  unfold count depth
  split
  · rename_i hn
    refine (c.seq (parallel n k q (by omega) (n-2))).change ?_ ?_ ?_ ?_ ?_
    · intro x i
      rw [show n-2+1 = n-1 by omega]
    · rw [csaGates,ite_eq_left hn,RegSum.size,firstG]; ring
    · rw [csaRegs,ite_eq_left hn,RegSum.registers,firstR]; ring
    · rw [csaWords,ite_eq_left hn,RegSum.words,addWords]; ring
    · rw [csaDepth,ite_eq_left hn,RegSum.depth]; ring
  · rename_i hn
    exact c.change (by intro x i; rw [show n-1 = 0 by omega]; rfl)
      (ite_eq_right hn) (ite_eq_right hn) (ite_eq_right hn) (ite_eq_right hn)

end Masking.PINIModQ.Cuts
