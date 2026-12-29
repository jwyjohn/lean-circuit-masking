/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Checks on the interfaces of PINI conversion circuits

The theorems and examples use the kernel. The final guards use compiled evaluation.
-/

namespace MaskingTest.Review.P2

open Masking Masking.PINIConv Cslib.Circuits

/-! ### Two intermediate sharings -/

private def splitBit : Gadget (Fin 1) (Fin 2) 2 2 Bool Bool (Fin 3) where
  wire i x r := ![r, r ^^ x 0 0, false] i
  out l j := if j = 0 then l.castSucc else 2

private def mergeBits : Gadget (Fin 2) (Fin 1) 2 2 Bool Unit (Fin 2) where
  wire j x _ := x 0 j ^^ x 1 j
  out _ j := j

example : IsSNI splitBit 1 ∧ IsNI mergeBits 1 ∧ ¬ IsSNI (mergeBits.comp splitBit) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply isSNI_one_of_wire
    · intro w
      refine ⟨fun _ => ∅, by simp, ?_⟩
      fin_cases w <;> decide +kernel
    · intro l j
      fin_cases l <;> fin_cases j <;> decide +kernel
  · exact (isPINI_of_index_local mergeBits id
      (fun _ _ _ h _ => congrArg₂ Bool.xor (h 0) (h 1)) (fun _ _ => rfl) 1).isNI
  · intro h
    have hs := ((isSNI_one_iff_wire _).mp h).2 0 0
    have he := hs (fun _ _ => false) (fun _ _ => true) (by simp [AgreeOn])
    have hc : SameDist (fun _ : Bool × Unit => false) (fun _ : Bool × Unit => true) := by
      simpa [Gadget.comp, Gadget.output, mergeBits, splitBit] using he
    exact Bool.false_ne_true (SameDist.eq_of_const hc)

/-! ### A random coordinate without a program input -/

/-- The wire map reaches all wires exactly when every second-stage tape coordinate has a port. -/
theorem seqMap_surjective_iff {σ : Signature.{0}} {ι κ μ : Type*} {nI nM nO : ℕ}
    (c₂ : MaskedCircuit σ κ μ nM nO) (c₁ : MaskedCircuit σ ι κ nI nM) (h : c₁.WellFormed) :
    Function.Surjective (seqMap c₂ c₁ h) ↔ ReadsRands c₂ := by
  refine ⟨?_, seqMap_surjective⟩
  intro hs q
  have miss (w : Wire c₁.inputCount c₁.size) :
      oldWire c₂.size (liftWire c₂.randCount w) ≠ .input (Fin.natAdd c₁.inputCount q) := by
    cases w with
    | input i =>
      intro e
      have hi := congrArg Fin.val (Wire.input.inj e)
      change i.val = c₁.inputCount + q.val at hi
      omega
    | gate j => intro e; cases e
  obtain ⟨w, hw⟩ := hs (some (.input (Fin.natAdd c₁.inputCount q)))
  rcases w with (_ | w) | (_ | i | j)
  · cases hw
  · exact (miss w (Option.some.inj hw)).elim
  · cases hw
  · change some (oldWire c₂.size (seqInp c₂ c₁ h i)) = _ at hw
    cases hi : c₂.src i with
    | inl p =>
      rw [seqInp_share hi] at hw
      exact (miss _ (Option.some.inj hw)).elim
    | inr a =>
      rw [seqInp_rand hi] at hw
      have he := congrArg Fin.val (Wire.input.inj (Option.some.inj hw))
      change c₁.inputCount + a.val = c₁.inputCount + q.val at he
      exact ⟨i, hi.trans (congrArg Sum.inr (Fin.ext (Nat.add_left_cancel he)))⟩
  · cases hw

private def omitted : A2BCircuit 1 where
  inputCount := 2
  randCount := 1
  size := 0
  program := .empty
  src j := .inl (0, j)
  out _ j := some (.input j)

private def withOmitted := seqCircuit omitted (fullRefresh 2 1) (fullRefresh_wellFormed 2 1)

example : omitted.WellFormed ∧ ¬ ReadsRands omitted := by
  refine ⟨fun _ _ => rfl, fun hr => ?_⟩
  obtain ⟨_, h⟩ := hr (0 : Fin 1)
  cases h

example : IsSNI (withOmitted.toGadget (wordInterp 1)) 1 ∧
    IsPINI (withOmitted.toGadget (wordInterp 1)) 1 := by
  have h := (fastIsSNI_iff withOmitted 1).mp (by decide +kernel)
  exact ⟨h, h.isPINI_each_order 1⟩

private def unusedPort : A2BCircuit 1 where
  inputCount := 2
  randCount := 1
  size := 0
  program := .empty
  src j := if j = 0 then .inl (0, 0) else .inr 0
  out _ _ := some (.input 0)

example : unusedPort.WellFormed ∧ ReadsRands unusedPort ∧ ¬ unusedPort.Complete ∧
    unusedPort.size = 0 ∧
    ∀ x r r', (unusedPort.toGadget (wordInterp 1)).output x r =
      (unusedPort.toGadget (wordInterp 1)).output x r' := by
  refine ⟨fun _ _ => rfl, ?_, ?_, rfl, fun _ _ _ => rfl⟩
  · intro q
    change Fin 1 at q
    exact ⟨(1 : Fin 2), by rw [Subsingleton.elim q 0]; rfl⟩
  · intro hs
    obtain ⟨j, hj⟩ := hs (.inl (0, 1))
    change Fin 2 at j
    fin_cases j <;> cases hj

/-! ### The scope of the conversion table -/

/-- The total simulation budget for the bit inputs also bounds their union. -/
theorem secB2A_isPINI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) (t : ℕ) :
    IsPINI ((secB2A n k q).toGadget (modInterp q)) t := by
  apply IsPINI.each_order
  intro P A hPA
  obtain ⟨S, hS, hs⟩ := secB2A_isTotalSNI n k q hk P (Finset.univ ×ˢ A) (by simpa using hPA)
  refine ⟨Finset.univ.biUnion S, Finset.card_biUnion_le.trans hS, hs.mono ?_⟩
  exact fun i _ hj => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)

/-- The first output of the short-mask gadget depends on both shares at every supported width. -/
theorem shortMaskB2A_not_isPINI (d : ℕ) : ¬ IsPINI (shortMaskB2A d) 1 := by
  intro hp
  have h₂ := word_two_ne_zero (k := d + 2) (by omega)
  refine MixedPINI.not_isNI_one_of_two_shares (G := shortMaskB2A d)
    (w := (shortMaskB2A d).out 0 0) (f := fun a b => (a ^^^ b) - b)
    (fun x r => congrFun (shortMaskB2A_output x r) 0)
    (a := 0) (a' := 1) (b := 0) (c := 1) (d := 0) (d' := 1) ?_ ?_ hp.isNI
  · simp
  · intro h
    have e : (1 : BitVec (d + 2)) = 0 - 1 := by simpa using h
    exact h₂ (eq_sub_iff_add_eq.mp e)

/-! ### Random input and wire distributions -/

/-- Only the raw input at index 2 can distinguish masks with equal shifts. -/
theorem evenB2A_except_input {k : ℕ} (a b r r' : BitVec k) (h : r <<< 1 = r' <<< 1)
    (i : ℕ) (hi : i < 25) (hne : i ≠ 2) :
    Word.valAt (evenB2AState k) (triple a b r) i =
      Word.valAt (evenB2AState k) (triple a b r') i := by
  let vs (z : BitVec k) := (evenB2AFns k).map fun f => f a b z
  have hl : (evenB2AFns k).length = 25 := rfl
  have hi' (z) : i < (vs z).length := by simpa [vs, hl] using hi
  have e : (vs r).set 2 r' = vs r' := by
    simp only [vs, evenB2AFns, List.map_cons, List.map_nil, evV, evW, evS, evF, evU, evA, h]
    rfl
  have he := congrArg (fun l : List (BitVec k) => l[i]?) e
  rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_eq_getElem (hi' r),
    List.getElem?_eq_getElem (hi' r')] at he
  exact ((evenB2A_values a b r).get i (hi' r)).trans
    ((Option.some.inj he).trans ((evenB2A_values a b r').get i (hi' r')).symm)

example : (0 : BitVec 2) <<< 1 = (2 : BitVec 2) <<< 1 ∧
    ∀ x, ((evenB2A 2).toGadget (wordInterp 2)).wire (some (.input (2 : Fin 3))) x (fun _ => 0) ≠
      ((evenB2A 2).toGadget (wordInterp 2)).wire (some (.input (2 : Fin 3))) x (fun _ => 2) := by
  refine ⟨by decide, fun x => ?_⟩
  change (0 : BitVec 2) ≠ 2
  decide

example : Loc {0} (evA : Ternary 2) ∧ evA (1 : BitVec 2) 0 0 ≠ evA 1 1 0 :=
  ⟨evA_loc, by decide⟩

/-! ### Compiled checks of costs and small widths -/

private def threeWires : MaskedCircuit (wordSignature 1) (Fin 1) (Fin 1) 3 3 :=
  MaskedCircuit.build 1 3 3 1 0 (pure [[0, 1, 2]])

example : threeWires.WellFormed ∧ threeWires.size = 0 ∧ threeWires.randCount = 0 :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _
    (pure [[0, 1, 2]] : BuildM (wordSignature 1) (1 * 3 + 0) _) rfl, rfl, rfl⟩

#guard fastIsPINI threeWires 2
#guard decide (Implements (threeWires.toGadget (wordInterp 1))
  (addEncoding 3 (BitVec 1)) (xorEncoding 3 1) fun s => s)
#guard decide (Implements (threeWires.toGadget (wordInterp 1))
  (xorEncoding 3 1) (addEncoding 3 (BitVec 1)) fun s => s)

#guard (goubinA2BOneRand 0).size == 10
#guard (evenA2B 0).size == 14
#guard (secAdd 2 1).size == 13
#guard (logA2B 2).size == 27
#guard ((coronB2A 3 3).size, (coronB2A 3 3).randCount) == (42, 11)
#guard ((cgvA2B 3 3).size, (cgvA2B 3 3).randCount) == (175, 24)
#guard ((bczB2A 3 3).size, (bczB2A 3 3).randCount) == (36, 7)
#guard fastIsPINI (ksA2B 0) 1
#guard fastIsPINI (ksA2B 1) 1
#guard fastIsSNI (seqCircuit (ksA2B 0) (a2bWires 0)
  (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (a2bWires_buildOk 0))) 1

end MaskingTest.Review.P2
