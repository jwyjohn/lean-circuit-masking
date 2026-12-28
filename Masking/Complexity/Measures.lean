/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Masked
public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Computability.Circuit.Depth
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Cost measures for circuits

This file defines the cost measures of a straight-line program and of a masked circuit.

## Time

* `Masking.countOps p pred`: the number of gates whose operation satisfies `pred`.
* `Masking.weightedSize p cost`: the sum of the costs of all gates.
  With the cost one for each gate, this is the gate count.
* `Masking.weightedDepth p cost`: the maximum weighted depth over all gates, including
  unused gates. Charging only AND gates in the Boolean basis gives AND depth.
* `Masking.evalTimed`: evaluation in the cost monad `TimeM` of CSLib.
  Its time is `weightedSize` (`Masking.evalTimed_time`).

## Space

* `Masking.IsLiveAt p outs t w`: the wire `w` has a value before step `t`. An output or
  a gate at step `t` or later uses this value.
* `Masking.width p outs`: the peak number of live wires at step boundaries in this
  program order, including the boundary after the last gate.

## Randomness

* `Masking.MaskedCircuit.randCount`: the number of declared random values, including
  unused ones. A uniform word supplies `k` random bits at width `k`. The count excludes
  randomness used to share the inputs.

The gate count `MaskedCircuit.size` includes constants and unused gates.
Inputs, allocation, wire aliases and output selection cost no gates.

The same measures are available for a masked circuit in the namespace `Masking.MaskedCircuit`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits
open Cslib.Algorithms.Lean

section Program

variable {σ : Signature.{0}} {n g : ℕ}

/-- The number of gates whose operation satisfies `pred`. -/
def countOps (p : Program σ n g) (pred : σ.Op → Bool) : ℕ :=
  p.foldl (fun acc line => if pred line.op then acc + 1 else acc) 0

/-- The sum of the costs of all gates. -/
def weightedSize (p : Program σ n g) (cost : σ.Op → ℕ) : ℕ :=
  p.foldl (fun acc line => acc + cost line.op) 0

/-- The weighted depth of each gate. The inputs have the depth zero. -/
def gateDepths (p : Program σ n g) (cost : σ.Op → ℕ) : Fin g → ℕ :=
  p.eval (depthInterpretation cost) (fun _ => 0)

/-- The largest weighted depth of a gate. -/
def weightedDepth (p : Program σ n g) (cost : σ.Op → ℕ) : ℕ :=
  Finset.univ.sup (gateDepths p cost)

/-- The gate `j` reads the wire `w`. -/
def Reads (p : Program σ n g) (j : Fin g) (w : Wire n g) : Prop :=
  ∃ i, (p.lines j).wires i = w

instance Reads.decidable (p : Program σ n g) (j : Fin g) (w : Wire n g) :
    Decidable (Reads p j w) := by
  unfold Reads
  infer_instance

/-- The wire `w` has a value before step `t`. Step `t` computes gate `t`. -/
def IsAvailableAt (t : ℕ) : Wire n g → Prop
  | .input _ => True
  | .gate j => j.val < t

instance IsAvailableAt.decidable (t : ℕ) (w : Wire n g) : Decidable (IsAvailableAt t w) := by
  cases w <;> unfold IsAvailableAt <;> infer_instance

/-- The wire `w` is live at step `t`: it has a value before step `t`, and an output or a gate
at step `t` or later uses this value. -/
def IsLiveAt (p : Program σ n g) (outs : Finset (Wire n g)) (t : ℕ) (w : Wire n g) : Prop :=
  IsAvailableAt t w ∧ (w ∈ outs ∨ ∃ j : Fin g, t ≤ j.val ∧ Reads p j w)

instance IsLiveAt.decidable (p : Program σ n g) (outs : Finset (Wire n g)) (t : ℕ)
    (w : Wire n g) : Decidable (IsLiveAt p outs t w) := by
  unfold IsLiveAt
  infer_instance

/-- The number of live wires at step `t`. -/
def liveCount (p : Program σ n g) (outs : Finset (Wire n g)) (t : ℕ) : ℕ :=
  (Finset.univ.filter (IsLiveAt p outs t)).card

/-- The peak number of live wires at the `g + 1` boundaries of this program. -/
def width (p : Program σ n g) (outs : Finset (Wire n g)) : ℕ :=
  (Finset.range (g + 1)).sup (liveCount p outs)

/-- Evaluate a program in the cost monad. Each gate adds its cost to the time. -/
def evalTimed {U : Type} (I : Interpretation σ U) (cost : σ.Op → ℕ) (x : Fin n → U) :
    {g : ℕ} → Program σ n g → TimeM ℕ (Fin g → U)
  | _, .empty => pure Fin.elim0
  | _, .gate q line => do
      let gates ← evalTimed I cost x q
      TimeM.tick (cost line.op)
      pure (Fin.snoc gates (line.eval I x gates))

/-! ### Statements about time -/

@[simp]
theorem countOps_empty (pred : σ.Op → Bool) : countOps (.empty : Program σ n 0) pred = 0 := rfl

theorem countOps_gate (q : Program σ n g) (line : Line σ n g) (pred : σ.Op → Bool) :
    countOps (q.gate line) pred = countOps q pred + if pred line.op then 1 else 0 := by
  simp only [countOps, Program.foldl_gate]
  split <;> rfl

@[simp]
theorem weightedSize_empty (cost : σ.Op → ℕ) : weightedSize (.empty : Program σ n 0) cost = 0 :=
  rfl

theorem weightedSize_gate (q : Program σ n g) (line : Line σ n g) (cost : σ.Op → ℕ) :
    weightedSize (q.gate line) cost = weightedSize q cost + cost line.op := rfl

theorem countOps_le (p : Program σ n g) (pred : σ.Op → Bool) : countOps p pred ≤ g := by
  induction p with
  | empty => exact le_rfl
  | gate q line ih =>
    rw [countOps_gate]
    exact Nat.add_le_add ih (by split <;> decide)

/-- A predicate and its complement count all gates. -/
theorem countOps_add_countOps_not (p : Program σ n g) (pred : σ.Op → Bool) :
    countOps p pred + countOps p (fun op => !pred op) = g := by
  induction p with
  | empty => rfl
  | gate q line ih =>
    rw [countOps_gate, countOps_gate]
    cases pred line.op <;> simp <;> omega

/-- With the cost one for each gate, the weighted size is the gate count. -/
theorem weightedSize_one (p : Program σ n g) : weightedSize p (fun _ => 1) = g := by
  induction p with
  | empty => rfl
  | gate q line ih => rw [weightedSize_gate, ih]

theorem weightedSize_indicator (p : Program σ n g) (pred : σ.Op → Bool) :
    weightedSize p (fun op => if pred op then 1 else 0) = countOps p pred := by
  induction p with
  | empty => rfl
  | gate q line ih => rw [weightedSize_gate, countOps_gate, ih]

theorem weightedSize_mono (p : Program σ n g) {cost cost' : σ.Op → ℕ}
    (h : ∀ op, cost op ≤ cost' op) : weightedSize p cost ≤ weightedSize p cost' := by
  induction p with
  | empty => exact le_rfl
  | gate q line ih =>
    rw [weightedSize_gate, weightedSize_gate]
    exact Nat.add_le_add ih (h _)

/-- The parallel time is at most the sequential time. -/
theorem weightedDepth_le_weightedSize (p : Program σ n g) (cost : σ.Op → ℕ) :
    weightedDepth p cost ≤ weightedSize p cost := by
  simp only [weightedDepth, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  induction p with
  | empty => exact fun i => Fin.elim0 i
  | gate q line ih =>
    intro i
    rw [weightedSize_gate]
    induction i using Fin.lastCases with
    | cast j =>
      rw [gateDepths, Program.eval_gate_castSucc]
      exact (ih j).trans (Nat.le_add_right _ _)
    | last =>
      let d := Wire.elim (fun _ : Fin n => 0) (gateDepths q cost)
      have hd : ∀ w, d w ≤ weightedSize q cost := by
        intro w
        cases w with
        | input _ => exact Nat.zero_le _
        | gate j => exact ih j
      have h := (line.depth_le_add_one_iff d).mpr (fun j => hd (line.wires j))
      rw [gateDepths, Program.eval_gate_last]
      exact Nat.add_le_add_right (Nat.le_of_succ_le_succ h) _

/-- The timed evaluation gives the value of each gate. -/
theorem evalTimed_ret {U : Type} (I : Interpretation σ U) (cost : σ.Op → ℕ) (x : Fin n → U)
    (p : Program σ n g) : (evalTimed I cost x p).ret = p.eval I x := by
  induction p with
  | empty => funext i; exact Fin.elim0 i
  | gate q line ih =>
    simp only [evalTimed, TimeM.ret_bind, TimeM.ret_pure, ih]
    funext i
    induction i using Fin.lastCases <;> simp

/-- The time of the timed evaluation is the weighted size. -/
theorem evalTimed_time {U : Type} (I : Interpretation σ U) (cost : σ.Op → ℕ) (x : Fin n → U)
    (p : Program σ n g) : (evalTimed I cost x p).time = weightedSize p cost := by
  induction p with
  | empty => rfl
  | gate q line ih => simp [evalTimed, weightedSize_gate, ih]

/-! ### Statements about space -/

theorem liveCount_le (p : Program σ n g) (outs : Finset (Wire n g)) (t : ℕ) :
    liveCount p outs t ≤ n + g := by
  simpa [liveCount] using Finset.card_filter_le (Finset.univ : Finset (Wire n g)) (IsLiveAt p outs t)

/-- The width is at most the number of wires. -/
theorem width_le (p : Program σ n g) (outs : Finset (Wire n g)) : width p outs ≤ n + g := by
  exact Finset.sup_le fun t _ => liveCount_le p outs t

/-- After the last step, the live wires are the outputs. -/
theorem liveCount_last (p : Program σ n g) (outs : Finset (Wire n g)) :
    liveCount p outs g = outs.card := by
  unfold liveCount
  congr 1
  ext w
  have ha : IsAvailableAt g w := by
    cases w with
    | input _ => trivial
    | gate j => exact j.isLt
  simp [IsLiveAt, ha, show ∀ j : Fin g, ¬ g ≤ j.val from fun j => Nat.not_le.mpr j.isLt]

/-- The width is at least the number of output wires. -/
theorem card_le_width (p : Program σ n g) (outs : Finset (Wire n g)) :
    outs.card ≤ width p outs := by
  rw [← liveCount_last p outs]
  exact Finset.le_sup (f := liveCount p outs) (Finset.mem_range.mpr (Nat.lt_succ_self g))

/-- More outputs do not decrease the width. -/
theorem width_mono (p : Program σ n g) {outs outs' : Finset (Wire n g)} (h : outs ⊆ outs') :
    width p outs ≤ width p outs' := by
  refine Finset.sup_le fun t ht => le_trans ?_ (Finset.le_sup (f := liveCount p outs') ht)
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hw', ha, hu⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hw', ha, hu.imp_left (fun hmem => h hmem)⟩

end Program

/-! ### Measures of a masked circuit -/

namespace MaskedCircuit

variable {σ : Signature.{0}} {ι κ : Type*} {nI nO : ℕ}

/-- The number of gates whose operation satisfies `pred`. -/
def countOps (c : MaskedCircuit σ ι κ nI nO) (pred : σ.Op → Bool) : ℕ :=
  Masking.countOps c.program pred

/-- The sum of the costs of all gates. -/
def weightedSize (c : MaskedCircuit σ ι κ nI nO) (cost : σ.Op → ℕ) : ℕ :=
  Masking.weightedSize c.program cost

/-- The largest weighted depth of a gate. -/
def depth (c : MaskedCircuit σ ι κ nI nO) (cost : σ.Op → ℕ) : ℕ :=
  Masking.weightedDepth c.program cost

/-- The set of the output wires. -/
def outSet [Fintype κ] (c : MaskedCircuit σ ι κ nI nO) : Finset (Wire c.inputCount c.size) :=
  Finset.eraseNone ((Finset.univ : Finset (κ × Fin nO)).image fun p => c.out p.1 p.2)

/-- The peak number of live wires at step boundaries in the given program order. -/
def width [Fintype κ] (c : MaskedCircuit σ ι κ nI nO) : ℕ :=
  Masking.width c.program c.outSet

theorem countOps_le_size (c : MaskedCircuit σ ι κ nI nO) (pred : σ.Op → Bool) :
    c.countOps pred ≤ c.size := by
  exact Masking.countOps_le c.program pred

theorem width_le [Fintype κ] (c : MaskedCircuit σ ι κ nI nO) :
    c.width ≤ c.inputCount + c.size := by
  exact Masking.width_le c.program c.outSet

end MaskedCircuit

/-! ### Standard cost functions for the word-level basis -/

/-- Charge one gate per operation symbol outside the fixed list `WordOp.IsXorAffine`. -/
def MaskedCircuit.xorNonlinearCount {ι κ : Type*} {nI nO k : ℕ}
    (c : MaskedCircuit (wordSignature k) ι κ nI nO) : ℕ :=
  c.countOps fun op => !op.IsXorAffine

/-- Charge one gate per operation symbol outside the fixed list `WordOp.IsAddAffine`. -/
def MaskedCircuit.addNonlinearCount {ι κ : Type*} {nI nO k : ℕ}
    (c : MaskedCircuit (wordSignature k) ι κ nI nO) : ℕ :=
  c.countOps fun op => !op.IsAddAffine

/-- The number of AND gates in this Boolean program. -/
def MaskedCircuit.andCount {ι κ : Type*} {nI nO : ℕ}
    (c : MaskedCircuit boolSignature ι κ nI nO) : ℕ :=
  c.countOps fun op => !op.IsXorAffine

end Masking
