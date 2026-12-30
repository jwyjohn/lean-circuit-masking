/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.IntervalCosts
public import Masking.Explore.PINIModQ.TreeWidth
public import Masking.Explore.PINIMixed.IntervalMaskBounds

/-!
# Registered conversion from residue shares to word addition

The residue and mask trees share an internal Boolean interface.
Sequential compilation gives one program with consecutive tape segments.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIMixed PINIMixed.Pipeline

/-- Convert the residue shares on their own intervals and convert the resulting
Boolean sharing to arithmetic shares modulo `2^k`. -/
abbrev robustToWord (n k q : ℕ) : RegisteredConversion n k :=
  ((RegInterval.root n k q).box.stage.seq (MaskedSum.intervalConversion n k)).indexedCircuit

/-- The register marks match the explicit register operations. -/
theorem robustToWord_marks (n k q : ℕ) :
    (robustToWord n k q).isReg = isRegGate (robustToWord n k q).program :=
  Stage.indexMarks_eq _

/-- All output wires exist and every declared port occurs. -/
theorem robustToWord_valid (n k q : ℕ) :
    (robustToWord n k q).WellFormed ∧ (robustToWord n k q).Complete :=
  ((RegInterval.root n k q).box.stage.seq (MaskedSum.intervalConversion n k)).valid

/-- On every input and tape the sum of the output words is the balanced word result. -/
theorem robustToWord_raw (n k q : ℕ) (x : Fin 1 → Words n k)
    (r : Words (robustToWord n k q).randCount k) (i : Fin 1) :
    (∑ j, ((robustToWord n k q).toGadget (regInterp (wordInterp k))).output x r i j) =
      treeValue q (List.ofFn (x 0)) := by
  rw [Subsingleton.elim i 0]
  let a := (RegInterval.root n k q).box
  let b := MaskedSum.intervalConversion n k
  let t := splitTape a.stage.r b.r r
  let y := a.stage.run x t.1
  have first := a.correct x t.1 0
  have last : (∑ j, b.run y t.2 0 j) = xorSum (y 0) :=
    (congrArg (fun v : Words n k => ∑ j, v j) (b.output y t.2 0)).symm.trans
      (robustRecB2A_implements n k y t.2 0)
  exact (congrArg (fun v : Words n k => ∑ j, v j) ((a.stage.seq b).output x r 0)).trans
    (last.trans first)

/-- The exact domain of natural remainder correctness for the combined program. -/
theorem robustToWord_width_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (r : Words (robustToWord n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (∑ j, ((robustToWord n k q).toGadget (regInterp (wordInterp k))).output x r i j).toNat =
        (∑ j, (x 0 j).toNat) % q) ↔
      n ≤ 1 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k := by
  simpa only [robustToWord_raw, robustRecA2BQ_raw, forall_const] using
    robustRecA2BQ_width_iff n k q hq

/-- For `0 < q`, `2*q ≤ 2^k` and every share below `q`, the word sum
of the outputs gives the canonical remainder on every tape. -/
theorem robustToWord_toNat (n k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (x : Fin 1 → Words n k) (r : Words (robustToWord n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (∑ j, ((robustToWord n k q).toGadget (regInterp (wordInterp k))).output x r i j).toNat =
      (∑ j, (x 0 j).toNat) % q :=
  (robustToWord_width_iff n k q hq).mpr (by omega) x r i hx

/-- The word addition decoder and the input residue decoder agree on this exact domain. -/
theorem robustToWord_decode_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (r : Words (robustToWord n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (addEncoding n (BitVec k)).decode
        (((robustToWord n k q).toGadget (regInterp (wordInterp k))).output x r i) =
        (residueEncoding n k q).decode (x 0)) ↔
      n ≤ 1 ∨ 2*q ≤ 2^k ∨ 2^k ∣ q := by
  simpa only [addEncoding, xorEncoding, robustToWord_raw, robustRecA2BQ_raw, forall_const] using
    robustRecA2BQ_decode_iff n k q hq

/-- The single program protects all words under its own glitch extension at each order. -/
theorem robustToWord_isRobustPINI (n k q t : ℕ) :
    IsRobustPINI ((robustToWord n k q).toGadget (regInterp (wordInterp k)))
      (robustToWord n k q).glitchExt t := by
  rw [robustToWord, Stage.indexedCircuit_eq]
  exact ((RegInterval.root n k q).box.stage.seq (MaskedSum.intervalConversion n k)).secure t

/-- For `0 < q ≤ 2^k`, uniform canonical shares protect against fewer
extended probes than shares. -/
theorem robustToWord_isRobustProbingSecure (n k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    RobustCanonicalProbing q ((robustToWord (n+1) k q).toGadget (regInterp (wordInterp k)))
      (robustToWord (n+1) k q).glitchExt n :=
  robustCanonical_of_ni hk (robustToWord_isRobustPINI (n+1) k q n).isRobustNI

private theorem seq_counts {n k : ℕ} (a b : Stage n k (Fin 1) (Fin 1))
    (ha : n = 0 → a.g = 0) (hb : n = 0 → b.g = 0) :
    let c := (a.seq b).indexedCircuit
    let x := a.indexedCircuit
    let y := b.indexedCircuit
    c.size = x.size + y.size ∧ c.regCount = x.regCount + y.regCount ∧
    c.randCount = x.randCount + y.randCount ∧
    c.depth regCost = x.depth regCost + y.depth regCost := by
  have h : n = 0 → (a.seq b).g = 0 := fun e => show a.g + b.g = 0 by rw [ha e, hb e]
  obtain ⟨ag, aq, ar, ad⟩ := a.cost ha
  obtain ⟨bg, bq, br, bd⟩ := b.cost hb
  obtain ⟨cg, cq, cr, cd⟩ := (a.seq b).cost h
  simp only [Stage.indexedCircuit_eq, ag, aq, ar, ad, bg, bq, br, bd, cg, cq, cr, cd]
  exact ⟨rfl, rfl, rfl, by split <;> rfl⟩

/-- Each cost adds across the internal Boolean interface, including the register depth. -/
theorem robustToWord_cost (n k q : ℕ) :
    (robustToWord n k q).size = intervalQGates n k + intervalMaskGates n k ∧
    (robustToWord n k q).regCount = intervalQRegs n k + intervalMaskRegs n k ∧
    (robustToWord n k q).randCount = intervalQWords n k + intervalMaskWords n k ∧
    (robustToWord n k q).depth regCost =
      Nat.clog 2 n * RegSum.depth k + (if n = 0 then 0 else maskDepth n k) := by
  obtain ⟨ag, aq, ar, ad⟩ := robustRecA2BQ_cost n k q
  obtain ⟨bg, bq, br, bd⟩ := robustRecB2A_cost n k
  rw [← ag, ← aq, ← ar, ← ad, ← bg, ← bq, ← br, ← bd]
  refine seq_counts (RegInterval.root n k q).box.stage (MaskedSum.intervalConversion n k)
    ?_ (by rintro rfl; rfl)
  rintro rfl
  rw [(RegInterval.root 0 k q).box.gates]
  simp [RegInterval.count, RegInterval.wait, PINIConv.Rec.treeSum_leaf _ (by decide : 0 < 2)]

/-- Uniform quadratic bounds for gates, registers and fresh random words. -/
theorem robustToWord_le (n k q : ℕ) :
    let c := robustToWord n k q
    c.size ≤ 184*n^2*(Nat.clog 2 k+1) ∧ c.regCount ≤ 103*n^2*(Nat.clog 2 k+1) ∧
    c.randCount ≤ 10*n^2*(Nat.clog 2 k+1) := by
  obtain ⟨g, s, w, _⟩ := robustToWord_cost n k q
  obtain ⟨ag, aq, ar, _⟩ := robustRecA2BQ_cost n k q
  obtain ⟨bg, bq, br, _⟩ := robustRecB2A_cost n k
  obtain ⟨ga, sa, wa⟩ := robustRecA2BQ_le n k q
  obtain ⟨gb, sb, wb⟩ := robustRecB2A_le n k
  dsimp only
  rw [g, s, w, ← ag, ← aq, ← ar, ← bg, ← bq, ← br]
  exact ⟨(Nat.add_le_add ga gb).trans_eq (by ring), (Nat.add_le_add sa sb).trans_eq (by ring),
    (Nat.add_le_add wa wb).trans_eq (by ring)⟩

end Masking.PINIModQ
