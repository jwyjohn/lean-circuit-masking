/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisteredRefresh

/-!
# Stage costs and the criterion for matching refreshed vectors

A zero-share program has no probe labels. Its builder and its tape
therefore have zero cost. For an empty output type the declared depth
still bounds every gate. The refresh lemma characterizes when all
registered values can match while preserving the requested masks.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline
open Cslib.Circuits
variable {n m k : ℕ} {O : Type}

namespace Stage

/-- Every declared tape word and every emitted gate needs a share index.
At zero shares all three resource counts vanish. -/
theorem empty_cost (F : Stage 0 k (Fin m) O) : F.g = 0 ∧ F.q = 0 ∧ F.r = 0 := by
  have size : F.layout.next.g = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨l,_⟩ := F.layout.next.cover (.gate ⟨0,h⟩)
    exact Fin.elim0 (Sum.elim id F.need l)
  have reg : F.layout.next.regs ≤ F.layout.next.g := by
    unfold Block.regs
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
  have count := F.layout.count
  refine ⟨(F.layout.size.trans (Nat.zero_add _)).symm.trans size, by omega,?_⟩
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨l,_⟩ := F.raw ⟨0,h⟩
  exact Fin.elim0 (F.need l)

/-- For every output type the three counts are exact and the declared
depth bounds the program depth. The empty share family has depth zero. -/
theorem cost_bound (F : Stage n k (Fin m) O) :
    F.circuit.size = F.g ∧ F.circuit.regCount = F.q ∧ F.circuit.randCount = F.r ∧
    F.circuit.depth regCost ≤ if n = 0 then 0 else F.d := by
  have g : F.layout.next.g = F.g := F.layout.size.trans (Nat.zero_add _)
  have z : F.start.regs = 0 := by
    simp [Block.regs,start]
    ext i
    exact i.elim0
  refine ⟨g,F.layout.count.trans (by rw [z,Nat.zero_add]),rfl,?_⟩
  change weightedDepth F.layout.next.prog regCost ≤ _
  split
  · rename_i h
    subst n
    have e := g.trans F.empty_cost.1
    refine Finset.sup_le fun i _ => ?_
    have := i.isLt
    omega
  exact Finset.sup_le fun i _ => F.layout.next.bound (.gate i)

/-- A nonempty output type suffices for exact depth at every share count. -/
theorem cost_exact [Nonempty O] (F : Stage n k (Fin m) O) :
    F.circuit.size = F.g ∧ F.circuit.regCount = F.q ∧ F.circuit.randCount = F.r ∧
    F.circuit.depth regCost = if n = 0 then 0 else F.d := by
  apply F.cost
  intro h
  subst n
  exact F.empty_cost.1

end Stage

namespace Recombine

/-- A permutation can fix all masks incident to S and match the entire
refreshed vector exactly when the inputs agree on S and have equal totals.
This includes the full set of indices and zero shares. -/
theorem couple_iff (S : Finset (Fin n)) (x y : Fin n → BitVec k) :
    (∃ e : Equiv.Perm (Tape k (Product.pairs n)), ∀ r,
      (∀ i ∈ S, matrix r i = matrix (e r) i) ∧ fresh x r = fresh y (e r)) ↔
    (∀ i ∈ S, x i = y i) ∧ xorSum x = xorSum y := by
  constructor
  · rintro ⟨e,he⟩
    let r : Tape k (Product.pairs n) := fun _ => 0
    obtain ⟨hm,hf⟩ := he r
    refine ⟨fun i hi => ?_,(total x r).symm.trans ((congrArg xorSum hf).trans (total y (e r)))⟩
    have h := congrFun hf i
    simp only [fresh,hm i hi] at h
    exact (BitVec.xor_left_inj _).mp h
  rintro ⟨hx,ht⟩
  by_cases hs : S.card < n
  · obtain ⟨e,he⟩ := couple S hs True x y hx (fun _ => ht)
    exact ⟨e,fun r => ⟨(he r).1,(he r).2 trivial⟩⟩
  have hu : S = Finset.univ := Finset.eq_univ_of_card S (by
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at *
    omega)
  have eq : x = y := funext fun i => hx i (by simp [hu])
  subst y
  exact ⟨Equiv.refl _,fun _ => ⟨fun _ _ => rfl,rfl⟩⟩

end Recombine
end Masking.PINIMixed.Pipeline
