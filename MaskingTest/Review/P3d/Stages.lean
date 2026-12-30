/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.IntervalTree

/-!
# Conditions on adjacent stages and the reduced product

At one share the strict simulation budget permits only the empty
request. The identity wire below has a sufficient output condition
that holds only at zero. Two adjacent copies can receive a request
for one output at a nonzero input.
-/

namespace MaskingTest.Review.P3d
open Masking Masking.PINIMixed Pipeline

private def onlyZero : Stage 1 1 (Fin 1) (Fin 1) where
  r := 0
  g := 0
  q := 0
  d := 0
  run x _ := x
  Lab := Fin 1
  need := id
  out := id
  index _ := rfl
  view _ x _ y _ := x 0 0 = 0 ∧ y 0 0 = 0
  raw i := i.elim0
  sim := by
    intro P A h
    rw [Finset.card_eq_zero.mp (show P.card = 0 by omega),
      Finset.card_eq_zero.mp (show A.card = 0 by omega)]
    exact ⟨∅, le_rfl, by simp, fun _ _ _ => ⟨Equiv.refl _, by simp⟩⟩
  build p _ _ _ _ _ ins _ _ := stay p (fun i j => (ins i j).use fun _ _ h => h.1)

example : ¬ onlyZero.Reflexive ∧ ¬ (onlyZero.adjacentModel onlyZero).Sim := by
  let x : Data 2 1 (Fin 1) := fun _ _ => 1
  constructor
  · intro h
    have e : (1 : BitVec 1) = 0 := (h (0 : Fin 1) (fun _ _ => 1) 0).1
    contradiction
  intro h
  obtain ⟨_,_,_,f⟩ := h ∅ {0} (by decide)
  obtain ⟨e,he⟩ := f x x (fun _ _ _ => rfl)
  have z : (1 : BitVec 1) = 0 := ((he 0).2 0 (Finset.mem_singleton_self _)).1
  contradiction

open Product

#guard ∀ a b r : BitVec 1,
  let x := ![![a,b], ![a,b]]
  let t : Tape 1 (pairs 2) := fun _ => r
  xorSum (off x t) = xorSum (x 0) &&& xorSum (x 1) ↔ a = b

/-- Omitting the diagonal preserves the product exactly when the diagonal XOR vanishes. -/
theorem off_iff {m k : ℕ} (x : Data (m+1) k (Fin 2)) (t : Tape k (pairs (m+1))) :
    xorSum (off x t) = xorSum (x 0) &&& xorSum (x 1) ↔
      xorSum (fun i => x 0 i &&& x 1 i) = 0 := by
  have h (i : Fin (m+1)) : xorSum (entry x t i) = (x 0 i &&& x 1 i) ^^^ off x t i := by
    rw [← xorSum_comp_equiv (entry x t i) (Equiv.swap 0 i), xorSum_succ,
      Function.comp_apply, Equiv.swap_apply_left, entry, dite_eq_left rfl]
    rfl
  rw [← total x t, funext h, xorSum_xor]
  constructor
  · intro e
    simpa [BitVec.xor_assoc] using (congrArg (· ^^^ xorSum (off x t)) e).symm
  intro e
  simp [e]

private def symbols {n k m : ℕ} (F : Stage n k (Fin m) (Fin 1)) :=
  let c := F.circuit
  (c.size, c.regCount, c.countOps (fun op => op == .gate .and),
   c.countOps (fun op => op == .gate .xor), c.randCount)

private def saved {n k m l : ℕ} (full : Stage n k (Fin m) (Fin 1))
    (small : Stage n k (Fin l) (Fin 1)) :=
  let (g,q,a,b,w) := symbols full
  let (g',q',a',b',w') := symbols small
  (g,q,a,b,w) == (g'+4*n,q'+2*n,a'+n,b'+n,w')

#guard (List.range 4).all fun i =>
  let n := i+2
  saved (stage n 2) (offStage n 2 (by omega)) &&
    [1,4].all fun k =>
      saved (Prefix.adder n k).stage (Merge.add k (i+1) 1 (by omega)).stage

end MaskingTest.Review.P3d
