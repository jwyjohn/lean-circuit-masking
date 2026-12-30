/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.PairStage
import Masking.Explore.PINIMixed.JointThree

/-! Boundary witnesses for the register bound and the two exchange designs. -/

namespace MaskingTest.Review.P3e
open Masking Masking.PINIMixed Pipeline RegisterCover

#guard
  let c := pairTwo 1
  if h : 2 < c.size then
    let i : Fin c.size := ⟨1,by omega⟩
    let j : Fin c.size := ⟨2,h⟩
    let t := c.glitchExt (some (.gate j))
    let u := c.glitchExt (c.out 0 0)
    c.isReg i && !c.isReg j && t.card == 2 && u.card == 3 &&
      decide (some (.gate i) ∈ t ∧ t ⊂ u)
  else false

example : Table.Three.alpha 2 0 = 0 ∧ Table.Three.alpha 2 2 = 6 := by decide

example : ∀ y r, Table.Three.beta y r =
    (if y &&& 1 = 0 then r else 1-r) + (y &&& 2) := by decide

example : (pairTwo 0).size = jointTwo.size + 1 ∧
    (pairTwo 0).randCount = jointTwo.randCount ∧
    (pairTwo 0).regCount = jointTwo.regCount ∧
    (pairTwo 0).depth regCost = latency jointTwo := by
  obtain ⟨g,r,w,d⟩ := pairTwo_cost 0
  obtain ⟨_,_,_,G,W,R,D⟩ := jointTwo_cost
  rw [g,G,w,W,r,R,d,D]
  decide

private theorem equal_totals {n k : ℕ} (h : n ≤ 1 ∨ k ≤ 1) (x : Fin n → BitVec k) :
    xorSum x = ∑ i, x i := by
  rcases h with hn | hk
  · interval_cases n <;> simp [xorSum_succ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [xorSum_succ,Fin.sum_univ_succ,ih]
    simp [add_eq_xor_goubinU (x 0) (∑ i : Fin n, x i.succ) 0 hk,goubinU]

/-- A single circuit works in both directions with zero registers exactly
when the share count or width is at most one, at each positive order. -/
theorem zero_both (n k t : ℕ) (ht : 1 ≤ t) :
    (∃ c : RegisteredConversion n k, c.WellFormed ∧ c.Complete ∧
      c.isReg = isRegGate c.program ∧
      Implements (gadget c) (xorEncoding n k) (addEncoding n (BitVec k)) id ∧
      Implements (gadget c) (addEncoding n (BitVec k)) (xorEncoding n k) id ∧
      IsRobustPINI (gadget c) c.glitchExt t ∧ c.regCount = 0 ∧ c.depth regCost = 0) ↔
    n ≤ 1 ∨ k ≤ 1 := by
  constructor
  · rintro ⟨c,_,_,hm,hb,_,hp,hz,_⟩
    by_contra! h
    have := le_regCount_of_isRobustPINI_b2a c hm h.1 h.2 ht hb hp
    omega
  intro h
  let a := Box.delay n k (0 : Fin 1) 0
  obtain ⟨_,r,_,d⟩ := a.cost (by decide) (by simp)
  refine ⟨a.stage.circuit,a.stage.valid.1,a.stage.valid.2,rfl,?_,?_,a.stage.secure t,
    r.trans (Nat.mul_zero _),d.trans (by simp)⟩
  · intro x u i
    rw [Subsingleton.elim i 0]
    exact (congrArg (fun v => ∑ i, v i) (a.stage.output x u 0)).trans
      (equal_totals h (x 0)).symm
  · intro x u i
    rw [Subsingleton.elim i 0]
    exact (congrArg xorSum (a.stage.output x u 0)).trans (equal_totals h (x 0))

end MaskingTest.Review.P3e
