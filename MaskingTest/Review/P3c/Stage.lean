/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RegisteredRefresh

/-! # Depth and simulation premises in the register compiler -/

namespace MaskingTest.Review.P3c

open Masking Masking.PINIMixed Pipeline Recombine

private def noOutputs : Stage 1 1 (Fin 1) (Fin 0) where
  r := 0
  g := 0
  q := 0
  d := 1
  run _ _ i := i.elim0
  Lab := Fin 1
  need := id
  out := id
  index _ := rfl
  view _ _ _ _ _ := True
  raw j := j.elim0
  sim P _ _ := ⟨P, le_rfl, fun _ hi => Finset.mem_union_right _ hi,
    fun _ _ _ => ⟨Equiv.refl _, fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩⟩
  build p _ _ _ _ _ _ _ _ := stay p (fun i => i.elim0)

example : noOutputs.d = 1 ∧ noOutputs.circuit.depth regCost = 0 := by
  exact ⟨rfl, by decide⟩

example :
    let x : Fin 2 → BitVec 1 := ![0, 0]
    let y : Fin 2 → BitVec 1 := ![1, 1]
    xorSum x = xorSum y ∧
      ¬ ∃ r s : Tape 1 (Product.pairs 2), matrix r 0 = matrix s 0 ∧ fresh x r = fresh y s := by
  refine ⟨by decide, ?_⟩
  rintro ⟨r, s, h, e⟩
  have he := congrFun e 0
  simp [fresh, h] at he
  exact (show ∀ w : BitVec 1, w ≠ 1 ^^^ w by decide) _ he

/-- A zero-share stage has no possible label for a gate or a tape input. -/
theorem empty_stage {k m : ℕ} {O : Type} (F : Stage 0 k (Fin m) O) :
    F.g = 0 ∧ F.r = 0 := by
  have impossible (l : F.ctx.Lab) : False := by
    change Fin 0 ⊕ F.Lab at l
    exact (Sum.elim id F.need l).elim0
  constructor
  · have size : F.layout.next.g = F.g := F.layout.size.trans (Nat.zero_add _)
    rw [← size]
    by_contra! h
    obtain ⟨l, _⟩ := F.layout.next.cover (.gate ⟨0, Nat.pos_of_ne_zero h⟩)
    exact impossible l
  · by_contra! h
    obtain ⟨l, _⟩ := F.raw ⟨0, Nat.pos_of_ne_zero h⟩
    exact (F.need l).elim0

/-- The output type must be inhabited to witness the exact depth. -/
theorem stage_cost {n k m : ℕ} {O : Type} [Nonempty O] (F : Stage n k (Fin m) O) :
    F.circuit.size = F.g ∧ F.circuit.regCount = F.q ∧ F.circuit.randCount = F.r ∧
    F.circuit.depth regCost = if n = 0 then 0 else F.d := by
  apply F.cost
  rintro rfl
  exact (empty_stage F).1

end MaskingTest.Review.P3c
