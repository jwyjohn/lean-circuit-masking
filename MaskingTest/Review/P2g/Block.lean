/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.StrongLimit

/-! A one-position right block can coexist with first-order SNI. -/

namespace MaskingTest.Review.P2g

open Masking Masking.PINIConv Masking.PINILimits

/-- The last input alone is a right block. Its only sharing of zero is zero. -/
theorem singleton (k : ℕ) :
    let G := (piniRecA2B 2 k).toGadget (wordInterp k)
    HasUniformOutput G 0 0 (xorEncoding 2 k) 0 ∧ IsSNI G 1 ∧
    ∃ (f : Fin 1 ↪ Fin 2), ∃ L w, Direct.RightBlock G f L w := by
  intro G
  have hu := piniRecA2B_isUniform_output 2 k 0
  rw [show (addEncoding 2 (BitVec k)).decode ((0 : Fin 1 → Fin 2 → BitVec k) 0) = 0 from
    by simp [addEncoding]] at hu
  refine ⟨hu, piniRecA2B_isSNI_one 2 k (by decide), ?_⟩
  obtain ⟨a, ha⟩ := piniRecA2B_complete 2 k (.inl (0,1))
  let f : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
  let w : Option (Cslib.Circuits.Wire (piniRecA2B 2 k).inputCount (piniRecA2B 2 k).size) :=
    some (.input a)
  have hw (x r) : G.wire w x r = x 0 1 :=
    (piniRecA2B 2 k).toGadget_wire_input_share (wordInterp k) x r a (0,1) ha
  refine ⟨f, fun x r _ => G.output x r 0 1 ^^^ x 0 1, fun _ => w, ?_, ?_, ?_, ?_⟩
  · intro x r
    rw [xorSum_succ, xorSum_zero, hw, Fin.sum_univ_one]
    exact BitVec.xor_zero
  · intro x r i
    change par (G.output x r 0 1) = _
    rw [hw, par_xor]
    simp
  · intro r v hv
    rw [xorSum_succ, xorSum_zero] at hv
    have hz : v 0 = 0 := BitVec.xor_zero.symm.trans hv
    refine ⟨r, rfl, fun i => ?_⟩
    rw [hw, Subsingleton.elim i 0, hz]
    rfl
  · exact fun i j hij => (hij (Subsingleton.elim i j)).elim

end MaskingTest.Review.P2g
