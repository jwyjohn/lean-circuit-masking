/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Robust.FirstOrder
public import Masking.Robust.MultDefs

/-!
# First-order AND gadgets in the glitch-robust probing model

The probes of this file are glitch-extended probes (`Masking.RegisterCircuit.glitchExt`).
The encoding is Boolean masking with two shares.

## Main statements

The DOM AND without registers:

* `Masking.domAnd_glitchExt_out`: the glitch-extended probe on the output share `0` observes the
  wires `a₀`, `b₀`, `b₁`, and `z`. Thus it observes the two shares of the secret `b`.
* `Masking.domAnd_not_isRobustProbingSecure`: the gadget is not glitch-robust 1-probing secure.
  It is 1-probing secure in the standard model (`Masking.domAnd_isProbingSecure`).

The DOM AND with registers on the resharing terms:

* `Masking.domAndReg_isRobustNI` and `Masking.domAndReg_isRobustProbingSecure`: the gadget is
  glitch-robust NI for each order, and glitch-robust 1-probing secure.
* `Masking.domAndReg_not_isRobustSNI` and `Masking.domAndReg_not_isRobustPINI`: the gadget is not
  glitch-robust 1-SNI and not glitch-robust 1-PINI.

The DOM AND with registers on the resharing terms and on the output shares:

* `Masking.domAndRegOut_isRobustSNI`: the gadget is glitch-robust 1-SNI.
* `Masking.domAndRegOut_not_isRobustPINI`: the gadget is not glitch-robust 1-PINI.

The gadget HPC2 with two shares:

* `Masking.hpc2_isRobustPINI`: the gadget is glitch-robust PINI for each order.
* `Masking.hpc2_isRobustProbingSecure`: the gadget is glitch-robust 1-probing secure.
* `Masking.hpc2_not_isRobustSNI`: the gadget is not glitch-robust 1-SNI.

Each gadget computes the AND of the secrets: `Masking.domAndReg_implements`,
`Masking.domAndRegOut_implements`, `Masking.hpc2_implements`.

## Method

Each gadget has one random bit. Thus `Masking.FirstOrder.simulatable_iff` changes each condition
into a finite check on the formulas of the wires. The kernel evaluates this check.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits FirstOrder

/-! ### Tables -/

/-- A function on the wires of a circuit from a list for the inputs and a list for the gates. -/
def wireTable {α : Type*} {n g : ℕ} (d : α) (inputs gates : List α) : Option (Wire n g) → α
  | none => d
  | some (.input a) => inputs.getD a.val d
  | some (.gate j) => gates.getD j.val d

/-- One share index for each of the two inputs. -/
def sharePair (p : Fin 2 × Fin 2) : Fin 2 → Finset (Fin 2) := fun l =>
  {if l = 0 then p.1 else p.2}

theorem sharePair_card (p : Fin 2 × Fin 2) (l : Fin 2) : (sharePair p l).card ≤ 1 := by
  simp [sharePair]

/-! ### The DOM AND without registers -/

/-- The glitch-extended probe on the output share `0` of the DOM AND without registers. The wires
are `a₀`, `b₀`, `b₁`, and the random bit. -/
theorem domAnd_glitchExt_out :
    domAnd.combinational.glitchExt (domAnd.out 0 0) =
      {some (.input (0 : Fin 5)), some (.input (2 : Fin 5)), some (.input (3 : Fin 5)),
        some (.input (4 : Fin 5))} := by
  decide +kernel

/-- Two constant functions with different values do not have the same distribution. -/
private theorem not_sameDist_const {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {f : α → Bool} {g : β → Bool} (hf : ∀ x, f x = false) (hg : ∀ x, g x = true) :
    ¬ SameDist f g := by
  intro h
  have e := h true
  have h₀ : count f true = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ => by simp [hf x])
  have h₁ : count g true = Fintype.card β :=
    congrArg Finset.card (Finset.filter_eq_self.mpr fun x _ => hg x)
  rw [h₀, h₁, Nat.zero_mul] at e
  exact absurd e.symm (Nat.mul_pos Fintype.card_pos Fintype.card_pos).ne'

/-- The DOM AND without registers is not glitch-robust 1-probing secure. One probe on the output
share `0` is sufficient: it observes the two shares of the secret `b`. -/
theorem domAnd_not_isRobustProbingSecure :
    ¬ IsRobustProbingSecure (domAnd.combinational.toGadget boolInterp)
      domAnd.combinational.glitchExt (boolEncoding 2) 1 := by
  intro h
  have h₁ := isRobustProbingSecure_one_iff.mp h (domAnd.out 0 0) (fun _ => false) (fun _ => true)
  have m₀ : some (.input (2 : Fin 5)) ∈ domAnd.combinational.glitchExt (domAnd.out 0 0) :=
    domAnd_glitchExt_out ▸ by simp
  have m₁ : some (.input (3 : Fin 5)) ∈ domAnd.combinational.glitchExt (domAnd.out 0 0) :=
    domAnd_glitchExt_out ▸ by simp
  have hdec {s : Bool} (y : (boolEncoding 2).Sharing s) : (y.1 0 ^^ y.1 1) = s := by
    simpa [boolEncoding] using y.2
  have : Nonempty ((boolEncoding 2).Sharing false) := ⟨⟨fun _ => false, rfl⟩⟩
  have : Nonempty ((boolEncoding 2).Sharing true) := ⟨⟨fun j => decide (j = 0), rfl⟩⟩
  have w₀ (x r) : (domAnd.combinational.toGadget boolInterp).wire (some (.input (2 : Fin 5))) x r =
      x 1 0 := rfl
  have w₁ (x r) : (domAnd.combinational.toGadget boolInterp).wire (some (.input (3 : Fin 5))) x r =
      x 1 1 := rfl
  refine not_sameDist_const ?_ ?_ (h₁.comp fun v => v ⟨_, m₀⟩ ^^ v ⟨_, m₁⟩)
  · intro p
    simp only [Function.comp_apply, Gadget.obs_apply, w₀, w₁]
    exact hdec (p.1 1)
  · intro p
    simp only [Function.comp_apply, Gadget.obs_apply, w₀, w₁]
    exact hdec (p.1 1)

/-! ### The DOM AND with registers on the resharing terms -/

theorem domAndReg_buildOk : MaskedCircuit.buildOk 2 2 2 1 1 domAndRegBody = true := by
  decide +kernel

theorem domAndReg_size : domAndReg.size = 10 := by
  decide +kernel

theorem domAndReg_regCount : domAndReg.regCount = 2 := by
  decide +kernel

/-- The formulas of the wires of `domAndReg`. -/
def domAndRegVal : Val (Option (Wire domAndReg.inputCount domAndReg.size)) :=
  fun w a₀ a₁ b₀ b₁ z => wireTable false [a₀, a₁, b₀, b₁, z]
    [a₀ && b₀, a₀ && b₁, a₁ && b₀, a₁ && b₁, (a₀ && b₁) ^^ z, (a₁ && b₀) ^^ z,
      (a₀ && b₁) ^^ z, (a₁ && b₀) ^^ z, (a₀ && b₀) ^^ ((a₀ && b₁) ^^ z),
      (a₁ && b₁) ^^ ((a₁ && b₀) ^^ z)] w

theorem domAndReg_isVal : IsVal (domAndReg.toGadget (regInterp boolInterp)) domAndRegVal :=
  @of_decide_eq_true _ (IsVal.decidable _ _) (by decide +kernel)

/-- Correctness: the gadget computes the AND of the secrets. -/
theorem domAndReg_implements :
    Implements (domAndReg.toGadget (regInterp boolInterp)) (boolEncoding 2) (boolEncoding 2)
      (fun s _ => s 0 && s 1) :=
  implements_and domAndReg_isVal (by decide +kernel)

/-- The share indices for the simulation of each extended probe of `domAndReg`. -/
def domAndRegIndex : Option (Wire domAndReg.inputCount domAndReg.size) → Fin 2 × Fin 2 :=
  wireTable (0, 0) [(0, 0), (1, 0), (0, 0), (0, 1), (0, 0)]
    [(0, 0), (0, 1), (1, 0), (1, 1), (0, 1), (1, 0), (0, 0), (0, 0), (0, 0), (1, 1)]

/-- The gadget is glitch-robust NI for each order. -/
theorem domAndReg_isRobustNI (t : ℕ) :
    IsRobustNI (domAndReg.toGadget (regInterp boolInterp)) domAndReg.glitchExt t := by
  have hc : ∀ w, ShiftCheck domAndRegVal (domAndReg.glitchExt w)
      (sharePair (domAndRegIndex w)) := by
    decide +kernel
  refine IsRobustNI.all_orders (isRobustNI_one_iff.mpr fun w => ?_) t
  exact ⟨_, sharePair_card (domAndRegIndex w), (simulatable_iff domAndReg_isVal _ _).mpr (hc w)⟩

/-- The gadget is glitch-robust 1-probing secure. -/
theorem domAndReg_isRobustProbingSecure :
    IsRobustProbingSecure (domAndReg.toGadget (regInterp boolInterp)) domAndReg.glitchExt
      (boolEncoding 2) 1 :=
  (domAndReg_isRobustNI 1).isRobustProbingSecure (boolEncoding_isPrivate 1)

/-- The gadget is not glitch-robust 1-SNI. The extended probe on the output share `0` observes
`a₀` and `b₀`. -/
theorem domAndReg_not_isRobustSNI :
    ¬ IsRobustSNI (domAndReg.toGadget (regInterp boolInterp)) domAndReg.glitchExt 1 := by
  intro h
  have hs := (simulatable_iff domAndReg_isVal _ _).mp ((isRobustSNI_one_iff.mp h).2 0 0)
  revert hs
  decide +kernel

/-- The gadget is not glitch-robust 1-PINI. The extended probe on the product `a₀ ∧ b₁` observes
shares with two different indices. -/
theorem domAndReg_not_isRobustPINI :
    ¬ IsRobustPINI (domAndReg.toGadget (regInterp boolInterp)) domAndReg.glitchExt 1 := by
  intro h
  obtain ⟨B, hB, hs⟩ := (isRobustPINI_one_iff.mp h).1 (some (.gate (1 : Fin 10)))
  have hs := (simulatable_iff domAndReg_isVal _ _).mp hs
  revert B
  decide +kernel

/-! ### The DOM AND with registers on the resharing terms and on the output shares -/

theorem domAndRegOut_buildOk : MaskedCircuit.buildOk 2 2 2 1 1 domAndRegOutBody = true := by
  decide +kernel

theorem domAndRegOut_size : domAndRegOut.size = 12 := by
  decide +kernel

theorem domAndRegOut_regCount : domAndRegOut.regCount = 4 := by
  decide +kernel

/-- The formulas of the wires of `domAndRegOut`. -/
def domAndRegOutVal : Val (Option (Wire domAndRegOut.inputCount domAndRegOut.size)) :=
  fun w a₀ a₁ b₀ b₁ z => wireTable false [a₀, a₁, b₀, b₁, z]
    [a₀ && b₀, a₀ && b₁, a₁ && b₀, a₁ && b₁, (a₀ && b₁) ^^ z, (a₁ && b₀) ^^ z,
      (a₀ && b₁) ^^ z, (a₁ && b₀) ^^ z, (a₀ && b₀) ^^ ((a₀ && b₁) ^^ z),
      (a₁ && b₁) ^^ ((a₁ && b₀) ^^ z), (a₀ && b₀) ^^ ((a₀ && b₁) ^^ z),
      (a₁ && b₁) ^^ ((a₁ && b₀) ^^ z)] w

theorem domAndRegOut_isVal :
    IsVal (domAndRegOut.toGadget (regInterp boolInterp)) domAndRegOutVal :=
  @of_decide_eq_true _ (IsVal.decidable _ _) (by decide +kernel)

/-- Correctness: the gadget computes the AND of the secrets. -/
theorem domAndRegOut_implements :
    Implements (domAndRegOut.toGadget (regInterp boolInterp)) (boolEncoding 2) (boolEncoding 2)
      (fun s _ => s 0 && s 1) :=
  implements_and domAndRegOut_isVal (by decide +kernel)

/-- The share indices for the simulation of each extended probe of `domAndRegOut`. -/
def domAndRegOutIndex :
    Option (Wire domAndRegOut.inputCount domAndRegOut.size) → Fin 2 × Fin 2 :=
  wireTable (0, 0) [(0, 0), (1, 0), (0, 0), (0, 1), (0, 0)]
    [(0, 0), (0, 1), (1, 0), (1, 1), (0, 1), (1, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0),
      (0, 0)]

/-- The gadget is glitch-robust 1-SNI. Thus the registers on the two output shares are sufficient
to change `domAndReg`, which is not glitch-robust 1-SNI (`domAndReg_not_isRobustSNI`), into a
glitch-robust 1-SNI gadget. The two theorems are about two fixed circuits. They do not say which
registers are necessary. -/
theorem domAndRegOut_isRobustSNI :
    IsRobustSNI (domAndRegOut.toGadget (regInterp boolInterp)) domAndRegOut.glitchExt 1 := by
  have hc : ∀ w, ShiftCheck domAndRegOutVal (domAndRegOut.glitchExt w)
      (sharePair (domAndRegOutIndex w)) := by
    decide +kernel
  have ho : ∀ k j, ShiftCheck domAndRegOutVal (domAndRegOut.glitchExt (domAndRegOut.out k j))
      (fun _ => ∅) := by
    decide +kernel
  exact isRobustSNI_one_iff.mpr
    ⟨fun w => ⟨_, sharePair_card (domAndRegOutIndex w),
      (simulatable_iff domAndRegOut_isVal _ _).mpr (hc w)⟩,
    fun k j => (simulatable_iff domAndRegOut_isVal _ _).mpr (ho k j)⟩

/-- The gadget is glitch-robust 1-probing secure. -/
theorem domAndRegOut_isRobustProbingSecure :
    IsRobustProbingSecure (domAndRegOut.toGadget (regInterp boolInterp)) domAndRegOut.glitchExt
      (boolEncoding 2) 1 :=
  domAndRegOut_isRobustSNI.isRobustProbingSecure (boolEncoding_isPrivate 1)

/-- The gadget is not glitch-robust 1-PINI. The extended probe on the product `a₀ ∧ b₁` observes
shares with two different indices. -/
theorem domAndRegOut_not_isRobustPINI :
    ¬ IsRobustPINI (domAndRegOut.toGadget (regInterp boolInterp)) domAndRegOut.glitchExt 1 := by
  intro h
  obtain ⟨B, hB, hs⟩ := (isRobustPINI_one_iff.mp h).1 (some (.gate (1 : Fin 12)))
  have hs := (simulatable_iff domAndRegOut_isVal _ _).mp hs
  revert B
  decide +kernel

/-! ### The gadget HPC2 with two shares -/

theorem hpc2_buildOk : MaskedCircuit.buildOk 2 2 2 1 1 hpc2Body = true := by
  decide +kernel

theorem hpc2_size : hpc2.size = 26 := by
  decide +kernel

theorem hpc2_regCount : hpc2.regCount = 12 := by
  decide +kernel

/-- The formulas of the wires of `hpc2`. -/
def hpc2Val : Val (Option (Wire hpc2.inputCount hpc2.size)) :=
  fun w a₀ a₁ b₀ b₁ r => wireTable false [a₀, a₁, b₀, b₁, r]
    [b₀, a₀ && b₀, a₀ && b₀, !a₀, r, !a₀ && r, !a₀ && r, b₁ ^^ r, b₁ ^^ r, a₀ && (b₁ ^^ r),
      a₀ && (b₁ ^^ r), (!a₀ && r) ^^ (a₀ && (b₁ ^^ r)),
      (a₀ && b₀) ^^ ((!a₀ && r) ^^ (a₀ && (b₁ ^^ r))),
      b₁, a₁ && b₁, a₁ && b₁, !a₁, r, !a₁ && r, !a₁ && r, b₀ ^^ r, b₀ ^^ r, a₁ && (b₀ ^^ r),
      a₁ && (b₀ ^^ r), (!a₁ && r) ^^ (a₁ && (b₀ ^^ r)),
      (a₁ && b₁) ^^ ((!a₁ && r) ^^ (a₁ && (b₀ ^^ r)))] w

theorem hpc2_isVal : IsVal (hpc2.toGadget (regInterp boolInterp)) hpc2Val :=
  @of_decide_eq_true _ (IsVal.decidable _ _) (by decide +kernel)

/-- Correctness: the gadget computes the AND of the secrets. -/
theorem hpc2_implements :
    Implements (hpc2.toGadget (regInterp boolInterp)) (boolEncoding 2) (boolEncoding 2)
      (fun s _ => s 0 && s 1) :=
  implements_and hpc2_isVal (by decide +kernel)

/-- A share index that is sufficient for the simulation of each extended probe of `hpc2`. For the
gate `b_j ⊕ r`, the index is `j`. For all other gates of the output share `i`, the index is `i`.
Some probes need no share: for example, the register of `r` contains the random bit only. -/
def hpc2Index : Option (Wire hpc2.inputCount hpc2.size) → Fin 2 :=
  wireTable 0 [0, 1, 0, 1, 0]
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1]

/-- The gadget HPC2 with two shares is glitch-robust PINI for each order. -/
theorem hpc2_isRobustPINI (t : ℕ) :
    IsRobustPINI (hpc2.toGadget (regInterp boolInterp)) hpc2.glitchExt t := by
  have hc : ∀ w, ShiftCheck hpc2Val (hpc2.glitchExt w) (fun _ => {hpc2Index w}) := by
    decide +kernel
  have ho : ∀ j, ShiftCheck hpc2Val
      (((hpc2.toGadget (regInterp boolInterp)).outWiresAt {j}).biUnion hpc2.glitchExt)
      (fun _ => {j}) := by
    decide +kernel
  refine IsRobustPINI.all_orders (isRobustPINI_one_iff.mpr ⟨fun w => ?_, fun j => ?_⟩) t
  · exact ⟨_, (Finset.card_singleton _).le, (simulatable_iff hpc2_isVal _ _).mpr (hc w)⟩
  · exact (simulatable_iff hpc2_isVal _ _).mpr (ho j)

/-- The gadget HPC2 with two shares is PINI for each order in the standard model. -/
theorem hpc2_isPINI (t : ℕ) : IsPINI (hpc2.toGadget (regInterp boolInterp)) t :=
  (hpc2_isRobustPINI t).isPINI (hpc2.isExtension_glitchExt _)

/-- The gadget HPC2 with two shares is glitch-robust 1-probing secure. -/
theorem hpc2_isRobustProbingSecure :
    IsRobustProbingSecure (hpc2.toGadget (regInterp boolInterp)) hpc2.glitchExt
      (boolEncoding 2) 1 :=
  (hpc2_isRobustPINI 1).isRobustProbingSecure (boolEncoding_isPrivate 1)

/-- The gadget HPC2 with two shares is not glitch-robust 1-SNI. The extended probe on the output
share `0` observes the registers of `a₀ ∧ b₀`, `¬ a₀ ∧ r`, and `a₀ ∧ (b₁ ⊕ r)`. -/
theorem hpc2_not_isRobustSNI :
    ¬ IsRobustSNI (hpc2.toGadget (regInterp boolInterp)) hpc2.glitchExt 1 := by
  intro h
  have hs := (simulatable_iff hpc2_isVal _ _).mp ((isRobustSNI_one_iff.mp h).2 0 0)
  revert hs
  decide +kernel

end Masking
