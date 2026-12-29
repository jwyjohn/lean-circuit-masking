/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Stage
public import Mathlib.Logic.Equiv.Prod

/-!
# Composition with register depths

Sequential composition substitutes output cones at incoming share indices.
Parallel branches read the same inputs. They can select any outputs at
their common depth. Both constructions partition one tape into fresh blocks.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline

variable {n k m r s : ℕ} {I O J H U : Type}

/-- Split a tape into consecutive independent blocks. -/
def splitTape (r s : ℕ) : Tape k (r+s) ≃ Tape k r × Tape k s := (Fin.appendEquiv r s).symm

/-- The second permutation may depend on the original first tape. -/
theorem joinPerm (e : Equiv.Perm (Tape k r)) (f : Tape k r → Equiv.Perm (Tape k s)) :
    ∃ g : Equiv.Perm (Tape k (r+s)), ∀ a,
      splitTape r s (g a) = (e (splitTape r s a).1, f (splitTape r s a).1 (splitTape r s a).2) :=
  ⟨((splitTape r s).trans (Equiv.prodShear e f)).trans (splitTape r s).symm,
    fun _ => (splitTape r s).apply_symm_apply _⟩

namespace Stage

variable (F : Stage n k (Fin m) O) (G : Stage n k J H)
  (feed : Data n k (Fin m) → Data n k O → Data n k J)
  (result : Data n k O → Data n k H → Data n k U)

/-- Both modes use the same joint simulation. -/
def joint (depth : ℕ) : Model n k (Fin m) U where
  r := F.r + G.r
  g := F.g + G.g
  q := F.q + G.q
  d := depth
  run x a :=
    let r := splitTape F.r G.r a
    let y := F.run x r.1
    result y (G.run (feed x y) r.2)
  Lab := F.Lab ⊕ G.Lab
  need := Sum.elim F.need G.need
  out i := .inr (G.out i)
  index := G.index
  view l x a y b :=
    let r := splitTape F.r G.r a
    let t := splitTape F.r G.r b
    Sum.elim (fun i => F.view i x r.1 y t.1)
      (fun j => F.view (F.out (G.need j)) x r.1 y t.1 ∧
        G.view j (feed x (F.run x r.1)) r.2 (feed y (F.run y t.1)) t.2) l
  raw j := by
    induction j using Fin.addCases with
    | left i =>
      obtain ⟨l,hl⟩ := F.raw i
      exact ⟨.inl l, fun x a y b h => hl x (splitTape F.r G.r a).1 y (splitTape F.r G.r b).1 h⟩
    | right j =>
      obtain ⟨l,hl⟩ := G.raw j
      exact ⟨.inr l, fun x a y b h => hl _ (splitTape F.r G.r a).2 _ (splitTape F.r G.r b).2 h.2⟩

/-- Coupling at an output preserves every stable share there. -/
theorem stable (i : O) (j : Fin n) (x y : Data n k (Fin m)) (a b : Tape k F.r)
    (hx : ∀ u, x u j = y u j) (hv : F.view (F.out j) x a y b) :
    F.run x a i j = F.run y b i j :=
  (F.layout.result i j).same (x,a) (y,b) ⟨hx,hv⟩

/-- The second stage requests incoming indices from the first stage. -/
theorem joint_sim (depth : ℕ)
    (locality : ∀ x x' y y' j, (∀ i, x i j = x' i j) → (∀ i, y i j = y' i j) →
      ∀ i, feed x y i j = feed x' y' i j) :
    (F.joint G feed result depth).Sim := by
  classical
  intro P A hc
  change Finset (F.Lab ⊕ G.Lab) at P
  change P.card + A.card < n at hc
  have cp := Finset.card_toLeft_add_card_toRight (u := P)
  obtain ⟨B,hB,nb,sb⟩ := G.sim P.toRight A (by omega)
  have cu := Finset.card_union_le A B
  obtain ⟨D,hD,nd,sd⟩ := F.sim P.toLeft (A ∪ B) (by omega)
  have card : (B ∪ D).card ≤ P.card := (Finset.card_union_le _ _).trans (by omega)
  refine ⟨B ∪ D, card, ?_, fun x y h => ?_⟩
  · rw [← Finset.union_assoc]
    rintro (i | j) hi
    · exact nd _ (Finset.mem_toLeft.mpr hi)
    · exact Finset.mem_union_left _ (nb _ (Finset.mem_toRight.mpr hi))
  rw [← Finset.union_assoc] at h
  obtain ⟨e,he⟩ := sd x y h
  have next (a : Tape k F.r) := sb (feed x (F.run x a)) (feed y (F.run y (e a)))
    (fun i j hj => locality _ _ _ _ j (fun l => h l j (Finset.mem_union_left _ hj))
      (fun l => F.stable l j x y a (e a) (fun u => h u j (Finset.mem_union_left _ hj))
        ((he a).2 j hj)) i)
  choose f hf using next
  obtain ⟨g,hg⟩ := joinPerm e f
  refine ⟨g,fun a => ?_⟩
  change Tape k (F.r + G.r) at a
  let z := splitTape F.r G.r a
  have hr := hf z.1 z.2
  have hl := he z.1
  constructor
  · rintro (i | j) hj
    · simp only [joint, Sum.elim_inl]
      erw [hg a]
      exact hl.1 i (Finset.mem_toLeft.mpr hj)
    · simp only [joint, Sum.elim_inr]
      erw [hg a]
      have hj' := Finset.mem_toRight.mpr hj
      exact ⟨hl.2 _ (nb j hj'), hr.1 _ hj'⟩
  · intro i hi
    simp only [joint, Sum.elim_inr, G.index]
    erw [hg a]
    exact ⟨hl.2 i (Finset.mem_union_left _ hi), hr.2 i hi⟩

variable {l : ℕ}

/-- Sequential composition feeds every output of the first stage to the second. -/
def seq (A : Stage n k (Fin m) (Fin l)) (B : Stage n k (Fin l) O) :
    Stage n k (Fin m) O where
  toModel := A.joint B (fun _ y => y) (fun _ z => z) (A.d+B.d)
  sim := A.joint_sim B _ _ _ (fun _ _ _ _ _ _ e => e)
  build := by
    intro C p d x a u hd inputs tape safe
    change d + (A.d + B.d) ≤ C.limit at hd
    let r := fun v => splitTape A.r B.r (a v)
    let left := A.build p d x (fun v => (r v).1) u (by omega) inputs
      (fun i => tape (Fin.castAdd B.r i)) (fun i => safe (.inl i))
    let s := fun j v w => u j v w ∧ A.view (A.out j) (x v) (r v).1 (x w) (r w).1
    let right := B.build left.next (d+A.d) (fun v => A.run (x v) (r v).1)
      (fun v => (r v).2) s (by omega) left.result
      (fun j => left.keep (tape (Fin.natAdd A.r j)))
      (fun j => (safe (.inr j)).weaken fun _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
    refine (left.follow right).give (fun i j =>
      ((right.result i j).cast (fun _ => rfl) (Nat.add_assoc d A.d B.d)).use ?_)
    intro v w h
    have h' : A.view (A.out (B.need (B.out j))) (x v) (r v).1 (x w) (r w).1 := h.2.1
    rw [B.index] at h'
    exact ⟨⟨h.1,h'⟩,h.2.2⟩

/-- Two branches read the same inputs and expose a selection at a common depth. -/
def fork (A : Stage n k (Fin m) O) (B : Stage n k (Fin m) H)
    (sel : U → O ⊕ H) (eq : A.d = B.d) : Stage n k (Fin m) U where
  toModel := A.joint B (fun x _ => x) (fun y z i => Sum.elim y z (sel i)) A.d
  sim := A.joint_sim B _ _ _ (fun _ _ _ _ _ e _ => e)
  build := by
    intro C p d x a u hd inputs tape safe
    let r := fun v => splitTape A.r B.r (a v)
    let left := A.build p d x (fun v => (r v).1) u hd inputs
      (fun i => tape (Fin.castAdd B.r i)) (fun i => safe (.inl i))
    let right := B.build left.next d x (fun v => (r v).2) u
      (by rw [← eq]; exact hd) (fun i j => left.keep (inputs i j))
      (fun j => left.keep (tape (Fin.natAdd A.r j)))
      (fun j => (safe (.inr j)).weaken fun _ _ h => ⟨h.1,h.2.2⟩)
    refine (left.follow right).give (fun i j => ?_)
    cases es : sel i with
    | inl l =>
      refine ((right.keep (left.result l j)).cast ?_ rfl).use ?_
      · intro v
        simp only [joint, es, Sum.elim_inl]
        rfl
      · intro v w h
        have h' : A.view (A.out (B.need (B.out j))) (x v) (r v).1 (x w) (r w).1 := h.2.1
        rw [B.index] at h'
        exact ⟨h.1,h'⟩
    | inr l =>
      refine ((right.result l j).cast ?_ (congrArg (d + ·) eq.symm)).use
        (fun _ _ h => ⟨h.1,h.2.2⟩)
      intro v
      simp only [joint, es, Sum.elim_inr]
      rfl

/-- The stable result of a sequential composition. -/
theorem seq_run (A : Stage n k (Fin m) (Fin l)) (B : Stage n k (Fin l) O)
    (x : Data n k (Fin m)) (a : Tape k (A.r + B.r)) :
    (A.seq B).run x a = B.run (A.run x (splitTape A.r B.r a).1) (splitTape A.r B.r a).2 := rfl

/-- The stable result of a parallel composition. -/
theorem fork_run (A : Stage n k (Fin m) O) (B : Stage n k (Fin m) H)
    (sel : U → O ⊕ H) (eq : A.d = B.d) (x : Data n k (Fin m)) (a : Tape k (A.r + B.r)) (i : U) :
    (A.fork B sel eq).run x a i = Sum.elim (A.run x (splitTape A.r B.r a).1)
      (B.run x (splitTape A.r B.r a).2) (sel i) := rfl

end Stage
end Masking.PINIMixed.Pipeline
