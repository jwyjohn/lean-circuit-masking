/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.StageComposition

/-!
# Register stages on adjacent share intervals

Both stages start at the same depth. Each reads its own share indices and tape.
When a block has enough requests to cover its inputs, the simulator requests
all remaining indices in that block and leaves its tape unchanged.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Stage

variable {l r n k m : ℕ} {I O J : Type}

/-- Identical local inputs and tape satisfy every probe condition. -/
def Reflexive (F : Stage n k I O) : Prop :=
  ∀ a x t, F.view a x t x t

/-- Requests can exceed a block's own order inside a larger computation. -/
theorem simulateBlock (F : Stage n k I O) (hf : F.Reflexive)
    (P : Finset F.Lab) (A : Finset (Fin n)) :
    ∃ B : Finset (Fin n), B.card ≤ P.card ∧ (∀ l ∈ P, F.need l ∈ A ∪ B) ∧
    ∀ x y : Data n k I, (∀ i j, j ∈ A ∪ B → x i j = y i j) →
      ∃ e : Equiv.Perm (Tape k F.r), ∀ a,
        (∀ l ∈ P, F.view l x a y (e a)) ∧ (∀ j ∈ A, F.view (F.out j) x a y (e a)) := by
  by_cases h : P.card + A.card < n
  · exact F.sim P A h
  refine ⟨Aᶜ, ?_, by simp, fun x y he => ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]
    omega
  have eq : x = y := funext fun i => funext fun j => he i j (by simp)
  subst y
  exact ⟨Equiv.refl _, fun a => ⟨fun l _ => hf l x a, fun j _ => hf (F.out j) x a⟩⟩

variable (F : Stage l k I O) (G : Stage r k I O)

/-- Restrict each input sharing to the indicated interval. -/
def restrict (f : Fin l → Fin n) (x : Data n k I) : Data l k I :=
  fun i j => x i (f j)

/-- The left block occupies the low indices and the first tape segment. -/
def adjacentModel : Model (l+r) k I O where
  r := F.r + G.r
  g := F.g + G.g
  q := F.q + G.q
  d := F.d
  run x a i :=
    let z := splitTape F.r G.r a
    Fin.append (F.run (restrict (Fin.castAdd r) x) z.1 i)
      (G.run (restrict (Fin.natAdd l) x) z.2 i)
  Lab := F.Lab ⊕ G.Lab
  need := Sum.elim (fun a => (F.need a).castAdd r) (fun b => Fin.natAdd l (G.need b))
  out := Fin.append (fun i => .inl (F.out i)) (fun j => .inr (G.out j))
  index := by
    intro i
    cases i using Fin.addCases <;> simp [F.index,G.index]
  view a x u y v :=
    let s := splitTape F.r G.r u
    let t := splitTape F.r G.r v
    Sum.elim (fun i => F.view i (restrict (Fin.castAdd r) x) s.1
      (restrict (Fin.castAdd r) y) t.1)
      (fun j => G.view j (restrict (Fin.natAdd l) x) s.2 (restrict (Fin.natAdd l) y) t.2) a
  raw := by
    intro j
    cases j using Fin.addCases with
    | left i =>
      obtain ⟨a,ha⟩ := F.raw i
      exact ⟨.inl a,fun x u y v h => ha _ (splitTape F.r G.r u).1 _ (splitTape F.r G.r v).1 h⟩
    | right i =>
      obtain ⟨a,ha⟩ := G.raw i
      exact ⟨.inr a,fun x u y v h => ha _ (splitTape F.r G.r u).2 _ (splitTape F.r G.r v).2 h⟩

/-- Each internal request is charged to the block that contains it. -/
theorem adjacent_sim (hf : F.Reflexive) (hg : G.Reflexive) : (F.adjacentModel G).Sim := by
  classical
  intro P A _
  change Finset (F.Lab ⊕ G.Lab) at P
  let L := Finset.univ.filter fun i : Fin l => i.castAdd r ∈ A
  let R := Finset.univ.filter fun i : Fin r => Fin.natAdd l i ∈ A
  obtain ⟨B,hb,nb,sb⟩ := F.simulateBlock hf P.toLeft L
  obtain ⟨D,hd,nd,sd⟩ := G.simulateBlock hg P.toRight R
  let T := B.image (Fin.castAdd r) ∪ D.image (Fin.natAdd l)
  have cl {i} (hi : i ∈ L ∪ B) : i.castAdd r ∈ A ∪ T := by
    rcases Finset.mem_union.mp hi with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).2
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
  have cr {i} (hi : i ∈ R ∪ D) : Fin.natAdd l i ∈ A ∪ T := by
    rcases Finset.mem_union.mp hi with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).2
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  refine ⟨T,(Finset.card_union_le _ _).trans
    ((Nat.add_le_add (Finset.card_image_le.trans hb) (Finset.card_image_le.trans hd)).trans
      Finset.card_toLeft_add_card_toRight.le),?_,fun x y h => ?_⟩
  · rintro (i | j) hi
    · exact cl (nb i (Finset.mem_toLeft.mpr hi))
    · exact cr (nd j (Finset.mem_toRight.mpr hi))
  obtain ⟨e,he⟩ := sb (restrict (Fin.castAdd r) x) (restrict (Fin.castAdd r) y)
    (fun i _ hj => h i _ (cl hj))
  obtain ⟨f,hf'⟩ := sd (restrict (Fin.natAdd l) x) (restrict (Fin.natAdd l) y)
    (fun i _ hj => h i _ (cr hj))
  obtain ⟨g,hg'⟩ := joinPerm e (fun _ => f)
  refine ⟨g,fun a => ?_⟩
  change Tape k (F.r + G.r) at a
  let z := splitTape F.r G.r a
  constructor
  · rintro (i | j) hi
    · simp only [adjacentModel,Sum.elim_inl]
      erw [hg']
      exact (he z.1).1 i (Finset.mem_toLeft.mpr hi)
    · simp only [adjacentModel,Sum.elim_inr]
      erw [hg']
      exact (hf' z.2).1 j (Finset.mem_toRight.mpr hi)
  · intro i hi
    cases i using Fin.addCases with
    | left j =>
      simp only [adjacentModel,Fin.append_left,Sum.elim_inl]
      erw [hg']
      exact (he z.1).2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    | right j =>
      simp only [adjacentModel,Fin.append_right,Sum.elim_inr]
      erw [hg']
      exact (hf' z.2).2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

/-- Place two stages on disjoint intervals without adding gates or delays. -/
def adjacent (hf : F.Reflexive) (hg : G.Reflexive) (eq : F.d = G.d) :
    Stage (l+r) k I O where
  toModel := F.adjacentModel G
  sim := F.adjacent_sim G hf hg
  build := by
    intro C p d x a s hd ins tape safe
    let z := fun u => splitTape F.r G.r (a u)
    let b := F.build p d (fun u => restrict (Fin.castAdd r) (x u)) (fun u => (z u).1)
      (fun j => s (j.castAdd r)) hd (fun i j => ins i (j.castAdd r))
      (fun j => tape (j.castAdd G.r)) (fun i => safe (.inl i))
    let c := G.build b.next d (fun u => restrict (Fin.natAdd l) (x u)) (fun u => (z u).2)
      (fun j => s (Fin.natAdd l j)) (by rw [← eq]; exact hd)
      (fun i j => b.keep (ins i (Fin.natAdd l j)))
      (fun j => b.keep (tape (Fin.natAdd F.r j))) (fun i => safe (.inr i))
    refine (b.follow c).give (fun i j => ?_)
    cases j using Fin.addCases with
    | left j =>
      simp only [adjacentModel,Fin.append_left,Sum.elim_inl]
      exact c.keep (b.result i j)
    | right j =>
      simp only [adjacentModel,Fin.append_right,Sum.elim_inr]
      exact (c.result i j).cast (fun _ => rfl) (congrArg (d + ·) eq.symm)

/-- The combined block can itself be used in a larger interval. -/
theorem adjacent_refl (hf : F.Reflexive) (hg : G.Reflexive) (eq : F.d = G.d) :
    (F.adjacent G hf hg eq).Reflexive := by
  rintro (i | j) x a
  · exact hf i _ _
  · exact hg j _ _

/-- Sequential composition preserves reflexivity of every probe condition. -/
theorem seq_refl {a b : ℕ} {A : Stage n k (Fin a) (Fin b)} {B : Stage n k (Fin b) O}
    (ha : A.Reflexive) (hb : B.Reflexive) : (A.seq B).Reflexive := by
  rintro (i | j) x t
  · exact ha i _ _
  · exact ⟨ha _ _ _,hb _ _ _⟩

/-- Branches with a common input preserve reflexivity of the conditions. -/
theorem fork_refl {A : Stage n k (Fin m) I} {B : Stage n k (Fin m) O}
    {sel : J → I ⊕ O} {eq : A.d = B.d}
    (ha : A.Reflexive) (hb : B.Reflexive) : (A.fork B sel eq).Reflexive := by
  rintro (i | j) x t
  · exact ha i _ _
  · exact ⟨ha _ _ _,hb _ _ _⟩

end Masking.PINIMixed.Pipeline.Stage
