/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.IntervalTree

/-!
# A registered conversion of arithmetic residues to Boolean shares

The interval compiler gives one register program. Its actual cones
protect arbitrary input words. Correctness of the natural remainder
uses the sign test at each node on canonical arithmetic shares.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline PINIConv.Rec BCZ

/-- The marks used for the extension are exactly the register instructions. -/
theorem robustRecA2BQ_marks (n k q : ℕ) :
    (robustRecA2BQ n k q).isReg = isRegGate (robustRecA2BQ n k q).program :=
  Stage.indexMarks_eq _

/-- The circuit has valid output wires and covers every declared port. -/
theorem robustRecA2BQ_valid (n k q : ℕ) :
    (robustRecA2BQ n k q).WellFormed ∧ (robustRecA2BQ n k q).Complete :=
  (RegInterval.root n k q).box.stage.valid

/-- The output XOR is the balanced word computation on every input and tape. -/
theorem robustRecA2BQ_raw (n k q : ℕ) (x : Fin 1 → Words n k)
    (ρ : Words (robustRecA2BQ n k q).randCount k) (i : Fin 1) :
    xorSum (((robustRecA2BQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i) =
      treeValue q (List.ofFn (x 0)) := by
  let a := (RegInterval.root n k q).box
  exact (congrArg xorSum (a.stage.output x ρ i)).trans (a.correct x ρ i)

/-- For `0 < q`, `2*q ≤ 2^k` and every share below `q`, each tape gives
the canonical remainder as the natural value of the output XOR. -/
theorem robustRecA2BQ_toNat (n k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (x : Fin 1 → Words n k) (ρ : Words (robustRecA2BQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorSum (((robustRecA2BQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i)).toNat =
      (∑ j, (x 0 j).toNat) % q := by
  rw [robustRecA2BQ_raw]
  have e := treeValue_represents q (List.ofFn (x 0)) hq hk (by
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact hx j)
  rwa [List.map_ofFn, List.sum_ofFn] at e

/-- The XOR and residue decoders agree for canonical inputs with one extra bit. -/
theorem robustRecA2BQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (x : Fin 1 → Words n k) (ρ : Words (robustRecA2BQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorEncoding n k).decode
      (((robustRecA2BQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i) =
      (residueEncoding n k q).decode (x 0) := by
  change xorSum _ = BitVec.ofNat k _
  simp [← robustRecA2BQ_toNat n k q hq hk x ρ i hx]

/-- Robust PINI on the program's own glitch extension, at each order. -/
theorem robustRecA2BQ_isRobustPINI (n k q t : ℕ) :
    IsRobustPINI ((robustRecA2BQ n k q).toGadget (regInterp (wordInterp k)))
      (robustRecA2BQ n k q).glitchExt t := by
  rw [robustRecA2BQ, Stage.indexedCircuit_eq]
  exact (RegInterval.root n k q).box.stage.secure t

/-- For `0 < q ≤ 2^k`, uniform canonical shares protect against fewer
extended probes than shares. -/
theorem robustRecA2BQ_isRobustProbingSecure (n k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    RobustCanonicalProbing q ((robustRecA2BQ (n+1) k q).toGadget (regInterp (wordInterp k)))
      (robustRecA2BQ (n+1) k q).glitchExt n :=
  robustCanonical_of_ni hk (robustRecA2BQ_isRobustPINI (n+1) k q n).isRobustNI

/-- Exact full-order criterion for uniform unrestricted input fibres at fitting moduli. -/
theorem robustRecA2BQ_probing_iff (n k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    IsRobustProbingSecure ((robustRecA2BQ (n+2) k q).toGadget (regInterp (wordInterp k)))
      (robustRecA2BQ (n+2) k q).glitchExt (residueEncoding (n+2) k q) (n+1) ↔ q ∣ 2^k := by
  rw [← residueEncoding_private_iff n hk]
  exact ⟨fun h => private_of_probing ((robustRecA2BQ_valid (n+2) k q).2.inputsProbeable _)
    (h.isProbingSecure ((robustRecA2BQ (n+2) k q).isExtension_glitchExt _)),
    (robustRecA2BQ_isRobustPINI (n+2) k q (n+1)).isRobustProbingSecure⟩

/-- Gates of all modular merges and leaf delays. -/
def intervalQGates (n k : ℕ) :=
  RegInterval.count (RegInterval.gateStep k) n k (Nat.clog 2 n)

/-- Registers of all modular merges and leaf delays. -/
def intervalQRegs (n k : ℕ) :=
  RegInterval.count (RegInterval.regStep k) n k (Nat.clog 2 n)

/-- All pair masks, one independent tape segment per merge. -/
def intervalQWords (n k : ℕ) := treeSum (RegInterval.wordStep k) n

/-- The exact program counts and latency also cover the empty tree. -/
theorem robustRecA2BQ_cost (n k q : ℕ) :
    (robustRecA2BQ n k q).size = intervalQGates n k ∧
    (robustRecA2BQ n k q).regCount = intervalQRegs n k ∧
    (robustRecA2BQ n k q).randCount = intervalQWords n k ∧
    (robustRecA2BQ n k q).depth regCost = Nat.clog 2 n * RegSum.depth k := by
  rw [robustRecA2BQ, Stage.indexedCircuit_eq]
  have e := (RegInterval.root n k q).box.cost (by decide) (by
    rintro rfl
    simp [RegInterval.count, RegInterval.wait, treeSum_leaf _ (by decide : 0 < 2)])
  refine ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.trans ?_⟩
  split
  · subst n
    simp
  · rfl

/-- For `2 ≤ k` the register depth is at most `10 * Nat.clog 2 n * Nat.clog 2 k`. -/
theorem robustRecA2BQ_depth_le (n k q : ℕ) (hk : 2 ≤ k) :
    (robustRecA2BQ n k q).depth regCost ≤ Nat.clog 2 n * (10 * Nat.clog 2 k) := by
  rw [(robustRecA2BQ_cost n k q).2.2.2, ← (robustA2BQ_cost n k q).2.2.2]
  exact robustA2BQ_depth_le n k q hk

end Masking.PINIModQ
