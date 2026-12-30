/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Trit

/-!
# One mask per row in a ternary addition

For fixed y the map x ↦ plus x y XOR y is linear over XOR.
Each row except the last evaluates this map on its own input.
The last row adds y and cancels all masks. A probe can request
a single table candidate or the selected value in a row.
-/

@[expose] public section

namespace Masking.PINIModQ.TritRows
open PINIMixed PINIMixed.Pipeline

variable {m : ℕ}

/-- The contribution linear in the first argument. -/
def part (x y : BitVec 2) := Trit.plus x y ^^^ y

/-- The two constant masks determine the contribution for a public row. -/
theorem masks : ∀ v b, part v b =
    v ^^^ ((b &&& Trit.swap v) ^^^ (Trit.swap b &&& (v ^^^ Trit.swap v))) := by decide

/-- Two masked contributions and the last row decode to one trit sum. -/
theorem two : ∀ x y b u v : BitVec 2,
    (part x b ^^^ u) ^^^ ((part y b ^^^ v) ^^^ (b ^^^ (u ^^^ v))) =
      Trit.plus (x ^^^ y) b := by
  have e : ∀ x y b : BitVec 2, part x b ^^^ part y b ^^^ b = Trit.plus (x ^^^ y) b := by
    decide
  intro x y b u v
  rw [← e]
  ext i hi
  simp only [BitVec.getElem_xor]
  generalize (part x b)[i] = a
  generalize (part y b)[i] = c
  generalize b[i] = d
  generalize u[i] = r
  generalize v[i] = s
  revert a c d r s
  decide

/-- Input of the table at the last row. -/
abbrev Input (m : ℕ) := Data (m+1) 2 (Fin 1)

/-- A candidate uses its public index. A selected value uses its row input. -/
def item (x : Input m) (i : Fin m) (v : Option (BitVec 2)) :=
  part (v.getD (x 0 i.castSucc)) (x 0 (Fin.last m))

/-- Labels retain the row and the optional public index. -/
abbrev Label (m : ℕ) := Fin (m+1) × Option (BitVec 2)

/-- The last row can see the whole tape. An earlier row sees one masked value. -/
def see (l : Label m) (x : Input m) (r : Tape 2 m) (y : Input m) (s : Tape 2 m) : Prop :=
  Fin.lastCases (motive := fun _ => Prop) (r = s)
    (fun i => item x i l.2 ^^^ r i = item y i l.2 ^^^ s i) l.1

/-- All masked rows followed by the last row with the mask sum. -/
def values (x : Input m) (r : Tape 2 m) : Fin (m+1) → BitVec 2 :=
  Fin.snoc (fun i => item x i none ^^^ r i) (x 0 (Fin.last m) ^^^ xorSum r)

/-- One lookup table per earlier row and one final sum. -/
def model (m : ℕ) : Model (m+1) 2 (Fin 1) (Fin 1) where
  r := m
  g := m*88 + (m+2)
  q := m*9 + 2
  d := 2
  run x r _ := values x r
  Lab := Label m
  need := Prod.fst
  out i := (i,none)
  index _ := rfl
  view := see
  raw j := ⟨(Fin.last m,none),fun x r y s h => congrFun (by simpa [see] using h : r = s) j⟩

private theorem fixed {D : Finset (Fin (m+1))} {x y : Input m}
    (hd : Fin.last m ∈ D) (he : ∀ i j, j ∈ D → x i j = y i j)
    (r : Tape 2 m) (l : Label m) (hl : l.1 ∈ D) : see l x r y r := by
  obtain ⟨i,v⟩ := l
  cases i using Fin.lastCases with
  | last => simp [see]
  | cast i => simp [see,item,he _ _ hd,he _ _ (show i.castSucc ∈ D from hl)]

private theorem chooseLabels (P : Finset (Label m)) (A : Finset (Fin (m+1)))
    (h : P.card ≤ (P.image Prod.fst \ A).card) :
    ∃ v : Fin (m+1) → Option (BitVec 2),
      (∀ l ∈ P, v l.1 = l.2) ∧ (∀ j ∈ A, v j = none) := by
  classical
  have e := Finset.card_le_card (Finset.sdiff_subset (s := P.image Prod.fst) (t := A))
  have u := Finset.card_image_le (f := Prod.fst) (s := P)
  have inj : Set.InjOn Prod.fst (P : Set (Label m)) :=
    Finset.card_image_iff.mp (by omega)
  have eq : P.image Prod.fst \ A = P.image Prod.fst :=
    Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
  have each (j : Fin (m+1)) : ∃ v : Option (BitVec 2),
      (∀ l ∈ P, l.1 = j → v = l.2) ∧ (j ∈ A → v = none) := by
    by_cases hj : j ∈ P.image Prod.fst
    · have hh := Finset.mem_sdiff.mp (eq.symm ▸ hj : j ∈ P.image Prod.fst \ A)
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨l.2,fun z hz e => congrArg Prod.snd (inj hl hz e.symm),
        fun h => (hh.2 h).elim⟩
    exact ⟨none,fun l hl e => (hj (Finset.mem_image.mpr ⟨l,hl,e⟩)).elim,fun _ => rfl⟩
  choose v hv using each
  exact ⟨v,fun l hl => (hv _).1 l hl rfl,fun j hj => (hv _).2 hj⟩

private theorem shift (v : Fin (m+1) → Option (BitVec 2)) (x y : Input m) :
    ∃ e : Equiv.Perm (Tape 2 m), ∀ r l, l.1 ≠ Fin.last m → v l.1 = l.2 →
      see l x r y (e r) := by
  let z := fun i : Fin m => item x i (v i.castSucc) ^^^ item y i (v i.castSucc)
  let e := Function.Involutive.toPerm (fun r : Tape 2 m => fun i => z i ^^^ r i)
    (fun r => funext fun i => by simp [← BitVec.xor_assoc])
  refine ⟨e,?_⟩
  rintro r ⟨j,w⟩ h g
  cases j using Fin.lastCases with
  | last => exact (h rfl).elim
  | cast j =>
    change v j.castSucc = w at g
    subst w
    simp only [see,Fin.lastCases_castSucc]
    change _ = _ ^^^ (z j ^^^ r j)
    unfold z
    rw [← BitVec.xor_assoc,BitVec.xor_comm (item x j _) (item y j _),← BitVec.xor_assoc,
      BitVec.xor_self,BitVec.zero_xor]

/-- Repeated row requests pay for the last index. With distinct requests,
translate each mask to match the unique value seen in its row. -/
theorem simulate (m : ℕ) : (model m).Sim := by
  classical
  intro P A _
  change Finset (Label m) at P
  let B := P.image Prod.fst \ A
  have cover (l : Label m) (hl : l ∈ P) : l.1 ∈ A ∪ B := by
    by_cases a : l.1 ∈ A
    · exact Finset.mem_union_left _ a
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hl,a⟩)
  by_cases h : B.card < P.card
  · let D := insert (Fin.last m) B
    have u := Finset.card_insert_le (Fin.last m) B
    have c (l : Label m) (hl : l ∈ P) : l.1 ∈ A ∪ D :=
      Finset.union_subset_union (Finset.Subset.refl A) (Finset.subset_insert _ _) (cover l hl)
    refine ⟨D,u.trans h,c,fun x y he => ?_⟩
    have hd : Fin.last m ∈ A ∪ D := Finset.mem_union_right _ (Finset.mem_insert_self ..)
    exact ⟨Equiv.refl _,fun r => ⟨fun l hl => fixed hd he r l (c l hl),
      fun j hj => fixed hd he r (j,none) (Finset.mem_union_left _ hj)⟩⟩
  have le : B.card ≤ P.card := (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_image_le
  refine ⟨B,le,cover,fun x y he => ?_⟩
  by_cases hd : Fin.last m ∈ A ∪ B
  · exact ⟨Equiv.refl _,fun r => ⟨fun l hl => fixed hd he r l (cover l hl),
      fun j hj => fixed hd he r (j,none) (Finset.mem_union_left _ hj)⟩⟩
  obtain ⟨v,hp,ha⟩ := chooseLabels P A (le_of_not_gt h)
  obtain ⟨e,hs⟩ := shift v x y
  exact ⟨e,fun r => ⟨fun l hl => hs r l (fun g => hd (g ▸ cover l hl)) (hp l hl),
    fun j hj => hs r (j,none) (fun g => hd (Finset.mem_union_left _ (g ▸ hj))) (ha j hj)⟩⟩

end Masking.PINIModQ.TritRows
