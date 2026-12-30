/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.TwoRegisters
public import Masking.Explore.PINIMixed.TreeConversion

/-!
# Input indices sufficient for all register values

Assume nontrivial words, matching marks and order-one robust PINI for
the circuit's glitch extension. Choose one simulator request for each register input. On a fixed tape,
agreement on their union fixes every register by induction in program
order. The union contains at most one index per register.
-/

@[expose] public section

namespace Masking.PINIMixed.RegisterCover
open Cslib.Circuits
variable {n k : ℕ}

/-- A gate inside the cone of an argument has an earlier program index. -/
theorem earlier {σ : Signature.{0}} {g : ℕ} (p : Program σ n g) (m : Fin g → Bool)
    (i : Fin g) (a : Fin (σ.Arity (p.lines i).op)) (j : Fin g)
    (h : .gate j ∈ glitchWire p m ((p.lines i).wires a)) : j < i := by
  induction p with
  | empty => exact i.elim0
  | gate p l ih =>
    cases i using Fin.lastCases with
    | last =>
      revert a
      rw [Program.lines_gate_last]
      intro a ha
      change Wire.gate j ∈ glitchWire _ _ (l.wires a).castSucc at ha
      rw [glitchWire_castSucc] at ha
      obtain ⟨w,_,e⟩ := Finset.mem_image.mp ha
      cases w with
      | input => cases e
      | gate t => cases e; exact Fin.castSucc_lt_last t
    | cast i =>
      revert a
      rw [Program.lines_gate_castSucc]
      intro a ha
      change Wire.gate j ∈ glitchWire _ _ ((p.lines i).wires a).castSucc at ha
      rw [glitchWire_castSucc] at ha
      obtain ⟨w,hw,e⟩ := Finset.mem_image.mp ha
      cases w with
      | input => cases e
      | gate t =>
        cases e
        exact Fin.castSucc_lt_castSucc_iff.mpr (ih _ i a t hw)

variable (c : RegisteredConversion n k)

/-- Stable values in the registered word program. -/
abbrev gadget := c.toGadget (regInterp (wordInterp k))

/-- The assumption that all register outputs are fixed. -/
def Same (x y : Pipeline.Data n k (Fin 1)) (r : Pipeline.Tape k c.randCount) : Prop :=
  ∀ j, c.isReg j = true → (gadget c).wire (some (.gate j)) x r =
    (gadget c).wire (some (.gate j)) y r

/-- Every gate signal in an extended probe comes from a register. -/
theorem marked {w} {j : Fin c.size} (h : some (.gate j) ∈ c.glitchExt w) :
    c.isReg j = true := by
  cases w with
  | none => cases Finset.mem_singleton.mp h
  | some w =>
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
    cases e
    exact TwoRegisters.marked _ _ _ _ hv

variable [Nontrivial (BitVec k)]

/-- A primary share observed in a simulated set belongs to the requested indices. -/
theorem raw {Q} {B : Finset (Fin n)} (hs : Simulatable ((gadget c).obs Q) (fun _ => B))
    {i : Fin c.inputCount} (hi : some (.input i) ∈ Q) {x y : Pipeline.Data n k (Fin 1)}
    (he : AgreeOn (fun _ => B) x y) (r : Pipeline.Tape k c.randCount) :
    (gadget c).wire (some (.input i)) x r = (gadget c).wire (some (.input i)) y r := by
  cases e : c.src i with
  | inl p =>
    have hp := Simulatable.mem_of_input (c.isInputMap_inputSrc (regInterp (wordInterp k)))
      hs hi (show c.inputSrc (some (.input i)) = some (p.1,p.2) by
        simp [RegisterCircuit.inputSrc,e])
    exact (c.toGadget_wire_input_share _ _ _ _ p e).trans
      ((he p.1 p.2 hp).trans (c.toGadget_wire_input_share _ _ _ _ p e).symm)
  | inr q =>
    exact (c.toGadget_wire_input_rand _ _ _ _ q e).trans
      (c.toGadget_wire_input_rand _ _ _ _ q e).symm

/-- One local request suffices when earlier registers match on the same tape. -/
theorem step (hm : c.isReg = isRegGate c.program)
    (hp : IsRobustPINI (gadget c) c.glitchExt 1) (i : Fin c.size) :
    ∃ B : Finset (Fin n), B.card ≤ 1 ∧ (c.isReg i = true → ∀ x y r,
      AgreeOn (fun _ => B) x y →
      (∀ j, j < i → c.isReg j = true → (gadget c).wire (some (.gate j)) x r =
        (gadget c).wire (some (.gate j)) y r) →
      (gadget c).wire (some (.gate i)) x r = (gadget c).wire (some (.gate i)) y r) := by
  by_cases hr : c.isReg i = true
  · obtain ⟨a,ha⟩ := c.toMaskedCircuit.withRegs_register (wordInterp k) i
      ((congrFun hm i).symm.trans hr)
    let w := some ((c.program.lines i).wires a)
    obtain ⟨B,hB,hs⟩ := (isRobustPINI_one_iff.mp hp).1 w
    refine ⟨B,hB,fun _ x y r he prev => (ha x r).trans (Eq.trans ?_ (ha y r).symm)⟩
    refine c.isExtension_glitchExt (regInterp (wordInterp k)) w x y r r
      (fun z hz => ?_) _ (Finset.mem_singleton_self _)
    rcases z with _ | (j | j)
    · rfl
    · exact raw c hs hz he r
    · refine prev j ?_ (marked c hz)
      obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hz
      cases e
      exact earlier _ _ _ _ _ hv
  exact ⟨∅,Nat.zero_le _,fun h => (hr h).elim⟩

/-- For nontrivial words, matching marks and order-one robust PINI for
`c.glitchExt`, at most `c.regCount` indices fix all registers on each tape. -/
theorem cover (hm : c.isReg = isRegGate c.program)
    (hp : IsRobustPINI (gadget c) c.glitchExt 1) :
    ∃ S : Finset (Fin n), S.card ≤ c.regCount ∧
      ∀ x y r, AgreeOn (fun _ => S) x y → Same c x y r := by
  choose B hB hs using step c hm hp
  let R := Finset.univ.filter fun i => c.isReg i = true
  refine ⟨R.biUnion B,(Finset.card_biUnion_le_card_mul R B 1
    (fun i _ => hB i)).trans_eq (Nat.mul_one _),fun x y r h => ?_⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    refine hs i hi x y r (fun u j hj => h u j ?_) ih
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hj⟩

end Masking.PINIMixed.RegisterCover
