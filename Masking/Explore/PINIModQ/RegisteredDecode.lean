/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredBit

/-!
# Registered comparison and rounding

Each circuit has the register tags of the emitted program.
The security proofs use the corresponding glitch extension.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIMixed PINIMixed.Pipeline Prefix

private theorem indexed_value {n k g r w d : ℕ}
    {F : Data n k (Fin 1) → Fin 1 → BitVec k}
    (a : Box n k 1 1 F g r w d) (x : Fin 1 → Words n k)
    (ρ : Words a.stage.indexedCircuit.randCount k) (i : Fin 1) :
    xorSum ((a.stage.indexedCircuit.toGadget (regInterp (wordInterp k))).output x ρ i) =
      F x i := by
  revert ρ
  rw [Stage.indexedCircuit_eq]
  intro ρ
  exact (congrArg xorSum (a.stage.output x ρ i)).trans (a.correct x ρ i)

/-- The comparison uses the register instructions as its marks. -/
theorem robustGeConst_marks (n k c : ℕ) :
    (robustGeConst n k c).isReg = isRegGate (robustGeConst n k c).program :=
  Stage.indexMarks_eq _

/-- The comparison has valid output wires and complete ports. -/
theorem robustGeConst_valid (n k c : ℕ) :
    (robustGeConst n k c).WellFormed ∧ (robustGeConst n k c).Complete := by
  rw [robustGeConst, Stage.indexedCircuit_eq]
  exact (RegBit.compare n k c).stage.valid

/-- The registered comparison has the same exact domain at positive
width and share count for thresholds up to half the alphabet size. -/
theorem robustGeConst_correct_iff (n k c : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hc : c ≤ 2^(k-1)) (x : Fin 1 → Words n k)
    (ρ : Words (robustGeConst n k c).randCount k) (i : Fin 1) :
    (xorSum (((robustGeConst n k c).toGadget (regInterp (wordInterp k))).output x ρ i)).toNat =
      (if c ≤ (xorSum (x 0)).toNat then 1 else 0) ↔ (xorSum (x 0)).toNat < 2^(k-1)+c := by
  rw [indexed_value (RegBit.compare n k c) x ρ i, ite_eq_right hn.ne']
  exact high_bias_iff hk hc _

/-- Registered comparison protects arbitrary inputs at every order. -/
theorem robustGeConst_isRobustPINI (n k c t : ℕ) :
    IsRobustPINI ((robustGeConst n k c).toGadget (regInterp (wordInterp k)))
      (robustGeConst n k c).glitchExt t := by
  rw [robustGeConst, Stage.indexedCircuit_eq]
  exact (RegBit.compare n k c).stage.secure t

/-- Uniform Boolean inputs protect against fewer extended probes than shares. -/
theorem robustGeConst_isRobustProbingSecure (n k c : ℕ) :
    IsRobustProbingSecure ((robustGeConst (n+1) k c).toGadget (regInterp (wordInterp k)))
      (robustGeConst (n+1) k c).glitchExt (xorEncoding (n+1) k) n :=
  (robustGeConst_isRobustPINI (n+1) k c n).isRobustProbingSecure (xorEncoding_isPrivate n k)

/-- The comparison costs one registered word addition and four local gates per share. -/
theorem robustGeConst_cost (n k c : ℕ) :
    let a := robustGeConst n k c
    a.size = addGates n k + 4*n ∧ a.regCount = addRegs n k ∧
    a.randCount = addWords n k ∧ a.depth regCost = if n = 0 then 0 else addDepth k := by
  rw [robustGeConst, Stage.indexedCircuit_eq]
  exact (RegBit.compare n k c).cost (by decide) (by rintro rfl; simp [addGates,gates])

/-- The decoder uses exactly the explicit registers of its program. -/
theorem robustDecodeQ_marks (n k q : ℕ) :
    (robustDecodeQ n k q).isReg = isRegGate (robustDecodeQ n k q).program :=
  Stage.indexMarks_eq _

/-- The combined program has valid outputs and complete ports. -/
theorem robustDecodeQ_valid (n k q : ℕ) :
    (robustDecodeQ n k q).WellFormed ∧ (robustDecodeQ n k q).Complete := by
  rw [robustDecodeQ, Stage.indexedCircuit_eq]
  exact (RegBit.decoder n k q).stage.valid

/-- Every tape gives the rounded bit of the sum of canonical shares
for a positive modulus with one spare bit. -/
theorem robustDecodeQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (x : Fin 1 → Words n k) (ρ : Words (robustDecodeQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorSum (((robustDecodeQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i)).toNat =
      decodeBit q ((∑ j, (x 0 j).toNat) % q) := by
  rw [indexed_value (RegBit.decoder n k q) x ρ i]
  by_cases hn : n = 0
  · subst n
    simp [decodeBit_eq hq, lo, show ¬ (q+3)/4 ≤ 0 by omega]
  have e := treeValue_represents q (List.ofFn (x 0)) hq hk (by
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact hx j)
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def] at e
  rw [ite_eq_right hn, intervalWord_toNat hk _ (e.trans_lt (Nat.mod_lt _ hq)), e]

/-- Robust PINI for every order and every word tuple on the actual extension. -/
theorem robustDecodeQ_isRobustPINI (n k q t : ℕ) :
    IsRobustPINI ((robustDecodeQ n k q).toGadget (regInterp (wordInterp k)))
      (robustDecodeQ n k q).glitchExt t := by
  rw [robustDecodeQ, Stage.indexedCircuit_eq]
  exact (RegBit.decoder n k q).stage.secure t

/-- Uniform canonical sharings of a fitting positive modulus protect n probes
on n+1 shares, including all the wires in each probe's glitch extension. -/
theorem robustDecodeQ_isRobustProbingSecure (n k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    RobustCanonicalProbing q ((robustDecodeQ (n+1) k q).toGadget (regInterp (wordInterp k)))
      (robustDecodeQ (n+1) k q).glitchExt n :=
  robustCanonical_of_ni hk (robustDecodeQ_isRobustPINI (n+1) k q n).isRobustNI

/-- Exact counts of the single program. The two comparisons run at equal depth. -/
theorem robustDecodeQ_cost (n k q : ℕ) :
    let c := robustDecodeQ n k q
    c.size = intervalQGates n k + (2*addGates n k + 8*n) ∧
    c.regCount = intervalQRegs n k + 2*addRegs n k ∧
    c.randCount = intervalQWords n k + 2*addWords n k ∧
    c.depth regCost = if n = 0 then 0 else Nat.clog 2 n * RegSum.depth k + addDepth k := by
  rw [robustDecodeQ, Stage.indexedCircuit_eq]
  exact (RegBit.decoder n k q).cost (by decide) (by
    rintro rfl
    simp [(RegInterval.small 0 k (by decide)).1,addGates,gates])

end Masking.PINIModQ
