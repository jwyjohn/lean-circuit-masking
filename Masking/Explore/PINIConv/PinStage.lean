/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PinProduct

/-!
# Composing height bounds on registered stages

Keep a lower bound along one specified route at every share index.
The upper bound covers all gates and output indices.
-/

@[expose] public section

namespace Masking.PINIConv.Heights

open PINIMixed PINIMixed.Pipeline

variable {n k m l r a b c d h : ℕ}

/-- A lower increment from input i to output j and a common upper increment. -/
def Path (A : Stage n k (Fin m) (Fin l)) (i : Fin m) (j : Fin l) (a b : ℕ) :=
  ∀ (C : Context k) (p : Block C) (v : ℕ) (x : C.Run → Data n k (Fin m))
    (t : C.Run → Tape k A.r) (s : Fin n → Rel C) (hd : v+A.d ≤ C.limit)
    (ins : ∀ i o, Pin p (fun u => x u i o) v (s o))
    (rand : ∀ o, Pin p (fun u => t u o) 0 (fun u w => t u o = t w o))
    (safe : ∀ l, Safe C (fun u w => s (A.need l) u w ∧ A.view l (x u) (t u) (x w) (t w)))
    {z u : ℕ}, (∀ i o, ht (ins i o) ≤ z) → (∀ o, ht (rand o) = 0) → z+b ≤ u →
      let y := A.build p v x t s hd ins rand safe
      Track y u ∧ (∀ o, ht (ins i o)+a ≤ ht (y.result j o)) ∧
        ∀ j o, ht (y.result j o) ≤ z+b

variable {A : Stage n k (Fin m) (Fin l)} {i : Fin m} {j : Fin l}

/-- Enlarge the interval. -/
theorem Path.weaken (p : Path A i j a b) (ha : c ≤ a) (hb : b ≤ d) : Path A i j c d := by
  intro C r v x t s hd ins rand safe z u hx hr hu
  obtain ⟨g,o,w⟩ := p C r v x t s hd ins rand safe hx hr (show z+b ≤ u by omega)
  exact ⟨g,fun l => (Nat.add_le_add_left ha _).trans (o l),
    fun i l => (w i l).trans (Nat.add_le_add_left hb _)⟩

/-- Concatenate the selected paths. -/
theorem Path.seq {B : Stage n k (Fin l) (Fin r)} {o : Fin r}
    (pa : Path A i j a b) (pb : Path B j o c d) :
    Path (A.seq B) i o (a+c) (b+d) := by
  intro C p v x t s hd ins rand safe z u hx hr hu
  change v+(A.d+B.d) ≤ C.limit at hd
  let split := fun w => splitTape A.r B.r (t w)
  let left := A.build p v x (fun w => (split w).1) s (by omega) ins
    (fun q => rand (Fin.castAdd B.r q)) (fun i => safe (.inl i))
  obtain ⟨hl,lo,up⟩ := pa C p v x (fun w => (split w).1) s (by omega) ins
    (fun q => rand (Fin.castAdd B.r q)) (fun i => safe (.inl i))
    hx (fun q => hr (Fin.castAdd B.r q)) (show z+b ≤ u by omega)
  have hL : Track left u := hl
  obtain ⟨g,f,w⟩ := pb C left.next (v+A.d) (fun v => A.run (x v) (split v).1)
    (fun v => (split v).2) (fun i v w =>
      s i v w ∧ A.view (A.out i) (x v) (split v).1 (x w) (split w).1)
    (by omega) left.result (fun q => left.keep (rand (Fin.natAdd A.r q)))
    (fun j => (safe (.inr j)).weaken fun _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
    up (fun q => (hL.old _).trans (hr (Fin.natAdd A.r q))) (show z+b+d ≤ u by omega)
  refine ⟨⟨(hl.follow g).old,(hl.follow g).bound⟩,fun q => ?_,fun y q => ?_⟩
  · rw [← Nat.add_assoc]
    exact (Nat.add_le_add_right (lo q) c).trans (f q)
  exact (w y q).trans_eq (Nat.add_assoc ..)

/-- Expose the right output of two branches at the same register depth. -/
theorem Path.pair {v w : Data n k (Fin m) → Fin 1 → BitVec k}
    {a₁ b₁ r₁ a₂ b₂ r₂ : ℕ}
    {L : Box n k m 1 v a₁ b₁ r₁ h} {R : Box n k m 1 w a₂ b₂ r₂ h}
    {i' : Fin m} (pl : Path L.stage i' 0 a b) (pr : Path R.stage i 0 c d) :
    Path (L.pair R).stage i 1 c (max b d) := by
  intro C p v x t s hd ins rand safe z u hx hr hu
  let split := fun w => splitTape L.stage.r R.stage.r (t w)
  let left := L.stage.build p v x (fun w => (split w).1) s hd ins
    (fun q => rand (Fin.castAdd R.stage.r q)) (fun i => safe (.inl i))
  obtain ⟨hl,_,up⟩ := pl C p v x (fun w => (split w).1) s hd ins
    (fun q => rand (Fin.castAdd R.stage.r q)) (fun i => safe (.inl i))
    hx (fun q => hr (Fin.castAdd R.stage.r q)) (show z+b ≤ u by omega)
  have hL : Track left u := hl
  have hd' : v+R.stage.d ≤ C.limit := by rw [R.depth,← L.depth]; exact hd
  obtain ⟨g,f,w⟩ := pr C left.next v x (fun w => (split w).2) s hd'
    (fun i j => left.keep (ins i j)) (fun q => left.keep (rand (Fin.natAdd L.stage.r q)))
    (fun i => (safe (.inr i)).weaken fun _ _ h => ⟨h.1,h.2.2⟩)
    (fun i j => (hL.old _).le.trans (hx i j)) (fun q => (hL.old _).trans (hr _))
    (show z+d ≤ u by omega)
  refine ⟨⟨(hl.follow g).old,(hl.follow g).bound⟩,fun q => ?_,fun y q => ?_⟩
  · exact (Nat.add_le_add_right (hl.old _).ge c).trans (f q)
  fin_cases y
  · exact ((g.old _).le.trans (up 0 q)).trans (Nat.add_le_add_left (le_max_left ..) z)
  exact (w 0 q).trans (Nat.add_le_add_left (le_max_right ..) z)

private theorem relabel {C : Context k} {p : Block C} {f g : C.Run → BitVec k}
    {S T : Rel C} (e : Pin p f d S = Pin p g d T) (x : Pin p g d T)
    (a : f = g) (b : S = T) : ht (e.mpr x) = ht x := by
  subst g T
  rfl

/-- Adjacent blocks take the smaller lower bound and the larger upper bound. -/
theorem Path.adjacent {B : Stage r k (Fin m) (Fin l)}
    (pa : Path A i j a b) (pb : Path B i j c d) (ha : A.Reflexive) (hb : B.Reflexive)
    (e : A.d = B.d) : Path (A.adjacent B ha hb e) i j (min a c) (max b d) := by
  intro C p v x t s hd ins rand safe z u hx hr hu
  let split := fun w => splitTape A.r B.r (t w)
  let left := A.build p v (fun w => Stage.restrict (Fin.castAdd r) (x w))
    (fun w => (split w).1) (fun j => s (j.castAdd r)) hd (fun i j => ins i (j.castAdd r))
    (fun q => rand (Fin.castAdd B.r q)) (fun i => safe (.inl i))
  obtain ⟨hl,lo,up⟩ := pa C p v (fun w => Stage.restrict (Fin.castAdd r) (x w))
    (fun w => (split w).1) (fun j => s (j.castAdd r)) hd (fun i j => ins i (j.castAdd r))
    (fun q => rand (Fin.castAdd B.r q)) (fun i => safe (.inl i))
    (fun i j => hx i (j.castAdd r)) (fun q => hr (Fin.castAdd B.r q)) (show z+b ≤ u by omega)
  have hL : Track left u := hl
  obtain ⟨g,f,w⟩ := pb C left.next v (fun w => Stage.restrict (Fin.natAdd n) (x w))
    (fun w => (split w).2) (fun j => s (Fin.natAdd n j)) (by rw [← e]; exact hd)
    (fun i j => left.keep (ins i (Fin.natAdd n j)))
    (fun q => left.keep (rand (Fin.natAdd A.r q))) (fun i => safe (.inr i))
    (fun i j => (hL.old _).le.trans (hx i _)) (fun q => (hL.old _).trans (hr _))
    (show z+d ≤ u by omega)
  refine ⟨⟨(hl.follow g).old,(hl.follow g).bound⟩,?_,?_⟩
  · intro q
    cases q using Fin.addCases <;>
      simp only [Stage.adjacent,Step.give,Fin.addCases_left,Fin.addCases_right] <;>
      erw [relabel] <;>
      simp only [Stage.adjacentModel,Fin.append_left,Fin.append_right,Sum.elim_inl,Sum.elim_inr]
    case left q =>
      exact ((Nat.add_le_add_left (min_le_left ..) _).trans (lo q)).trans_eq
        (g.old (left.result j q)).symm
    case right q => exact (Nat.add_le_add (hL.old _).ge (min_le_right ..)).trans (f q)
  intro i q
  cases q using Fin.addCases <;>
    simp only [Stage.adjacent,Step.give,Fin.addCases_left,Fin.addCases_right] <;>
    erw [relabel] <;>
    simp only [Stage.adjacentModel,Fin.append_left,Fin.append_right,Sum.elim_inl,Sum.elim_inr]
  case left q => exact ((g.old _).le.trans (up i q)).trans (Nat.add_le_add_left (le_max_left ..) z)
  case right q => exact (w i q).trans (Nat.add_le_add_left (le_max_right ..) z)

end Masking.PINIConv.Heights
