/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.EvenB2A
public import Masking.Explore.New.ShortMask
public import Masking.Gadgets.ModQ.B2A

/-!
# Conversion and circuit interface results from the independent review

The results cover bit inputs, the short mask gadget, tape coverage in a
sequential circuit, and the exceptional input wire in the even mask circuit.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

/-- Result from the independent review. The total SNI bound for the bit inputs
bounds the union of the requested share indices. -/
theorem secB2A_isPINI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) (t : ℕ) :
    IsPINI ((secB2A n k q).toGadget (modInterp q)) t := by
  apply IsPINI.each_order
  intro P A hPA
  obtain ⟨S, hS, hs⟩ := secB2A_isTotalSNI n k q hk P (Finset.univ ×ˢ A) (by simpa using hPA)
  refine ⟨Finset.univ.biUnion S, Finset.card_biUnion_le.trans hS, hs.mono ?_⟩
  intro i _ hj
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)

/-- Result from the independent review. The first output of the short mask
gadget depends on both input shares at every supported width. -/
theorem shortMaskB2A_not_isPINI (d : ℕ) : ¬ IsPINI (shortMaskB2A d) 1 := by
  intro hp
  refine MixedPINI.not_isNI_one_of_two_shares (G := shortMaskB2A d)
    (w := (shortMaskB2A d).out 0 0) (f := fun a b => (a ^^^ b) - b)
    (fun x r => congrFun (shortMaskB2A_output x r) 0)
    (a := 0) (a' := 1) (b := 0) (c := 1) (d := 0) (d' := 1) ?_ ?_ hp.isNI
  · simp
  · intro h
    have e : (1 : BitVec (d + 2)) = 0 - 1 := by simpa using h
    exact word_two_ne_zero (by omega) (eq_sub_iff_add_eq.mp e)

/-- Result from the independent review. The map covers all wires exactly when
every random coordinate of the second circuit has an input port. -/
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

/-- Result from the independent review. Equal shifts give equal program values
at every index except the random input at index 2. -/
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

end Masking.PINIConv
