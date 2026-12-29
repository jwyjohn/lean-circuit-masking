/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.MaskedCircuit

/-!
# Registered Boolean to arithmetic conversion

The circuit converts a vector of arithmetic masks, adds it to the
Boolean input and registers every refreshed share before recombination.
-/

@[expose] public section

namespace Masking.PINIMixed

open Pipeline Prefix
open Product (pairs)
namespace Pipeline.MaskedSum

/-- The zero-share instance has no gates. -/
def conversion (n k : ℕ) : Stage n k (Fin 1) (Fin 1) :=
  match n with
  | 0 => (Box.delay 0 k (0 : Fin 1) 0).stage
  | m+1 => stage (core (m+1) k).stage (fun x a => (core (m+1) k).correct x a 0)

end Pipeline.MaskedSum

open MaskedSum

/-- One register circuit for the conversion, with explicit output delay lines. -/
abbrev robustKsB2A (n k : ℕ) : RegisteredConversion n k :=
  (conversion n k).circuit

/-- Every output exists and all declared inputs occur. -/
theorem robustKsB2A_valid (n k : ℕ) :
    (robustKsB2A n k).WellFormed ∧ (robustKsB2A n k).Complete :=
  (conversion n k).valid

/-- The arithmetic output decodes to the XOR of the input shares. -/
theorem robustKsB2A_implements (n k : ℕ) :
    Implements ((robustKsB2A n k).toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s) := by
  intro x a i
  rw [Subsingleton.elim i 0]
  refine (congrArg (fun v => ∑ j, v j) ((conversion n k).output x a 0)).trans ?_
  cases n with
  | zero => exact Finset.sum_empty
  | succ m =>
    let F := core (m+1) k
    exact correct F.stage (fun x a => F.correct x a 0) x (unpack F.stage a)

/-- Every order uses the circuit's actual glitch extensions. -/
theorem robustKsB2A_isRobustPINI (n k t : ℕ) :
    IsRobustPINI ((robustKsB2A n k).toGadget (regInterp (wordInterp k)))
      (robustKsB2A n k).glitchExt t :=
  (conversion n k).secure t

/-- A positive share count gives security against fewer probes than shares. -/
theorem robustKsB2A_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure ((robustKsB2A (n+1) k).toGadget (regInterp (wordInterp k)))
      (robustKsB2A (n+1) k).glitchExt (xorEncoding (n+1) k) n :=
  (robustKsB2A_isRobustPINI (n+1) k n).isRobustProbingSecure (xorEncoding_isPrivate n k)

/-- Duration of the tree, the last addition and the refresh register. -/
def maskDepth (n k : ℕ) := treeDepth n k + addDepth k + 1

/-- Gate count with local zeros, mask inputs, recombination and output delays. -/
def maskGates (n k : ℕ) := n + (n-1) + (n*treeDepth n k + treeGates n k + addGates n k) +
  (n*n+(n-1)) + (n-1)*(1+maskDepth n k)

/-- Register count with delays on the original shares and the negative masks. -/
def maskRegs (n k : ℕ) := n*treeDepth n k + treeRegs n k + addRegs n k + n + (n-1)*maskDepth n k

/-- Independent words for masks, the tree, the final addition and the refresh. -/
def maskWords (n k : ℕ) := (n-1) + (treeWords n k + addWords n k + pairs n)

/-- Exact costs, including the empty instance. -/
theorem robustKsB2A_cost (n k : ℕ) :
    (robustKsB2A n k).size = maskGates n k ∧
    (robustKsB2A n k).regCount = maskRegs n k ∧
    (robustKsB2A n k).randCount = maskWords n k ∧
    (robustKsB2A n k).depth regCost = if n = 0 then 0 else maskDepth n k := by
  have h := (conversion n k).cost (by rintro rfl; rfl)
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  cases n with
  | zero =>
    simp [conversion, Box.delay, localStage, localModel, maskGates, maskRegs, maskWords,
      treeGates, treeRegs, treeWords, Tree.count, addGates, addRegs, addWords, pairs, gates, regs]
  | succ m =>
    let F := core (m+1) k
    change (model F.stage).g = _ ∧ (model F.stage).q = _ ∧ (model F.stage).r = _ ∧
      (model F.stage).d = maskDepth (m+1) k
    simp only [model,F.gates,F.regs,F.words,F.depth,maskGates,maskRegs,maskWords,maskDepth,
      Nat.zero_add,Nat.add_sub_cancel_right,and_self]

/-- Depth bound at width at least two. -/
theorem robustKsB2A_depth_le (n k : ℕ) (hk : 2 ≤ k) :
    (robustKsB2A n k).depth regCost ≤ (Nat.clog 2 n + 1) * (4 * Nat.clog 2 k) + 1 := by
  have h := robustKsAdd_depth_le 1 k hk
  rw [(robustKsAdd_cost 1 k).2.2.2,ite_eq_right (by decide)] at h
  rw [(robustKsB2A_cost n k).2.2.2]
  split
  · exact Nat.zero_le _
  · rw [maskDepth,treeDepth,← Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

end Masking.PINIMixed
