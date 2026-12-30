/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.TreeConversion
public import Masking.Explore.PINIMixed.RegisteredRefresh

/-!
# A Boolean sum with random arithmetic masks

The first input waits while the second goes through an addition tree.
The final addition has the same registered prefix design as the tree.
The outer circuit returns the recombined sum and the negated masks.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.MaskedSum

open Prefix Product Recombine
variable {n k : ℕ}

/-- The inner operation adds an arithmetic sharing to a Boolean sharing. -/
@[irreducible] def core (n k : ℕ) :
    Box n k 2 1 (fun x _ => xorSum (x 0) + ∑ j, x 1 j)
      (n*treeDepth n k + treeGates n k + addGates n k)
      (n*treeDepth n k + treeRegs n k + addRegs n k)
      (0 + treeWords n k + addWords n k) (treeDepth n k + addDepth k) :=
  ((Box.delay n k (0 : Fin 2) (treeDepth n k)).pair
    (Tree.convert n k (1 : Fin 2))).seq (adder n k)

/-- Reserve index zero for the recombined sum. -/
def mask (m : Tape k n) : Fin (n+1) → BitVec k := Fin.cons 0 m

/-- Place the masks on the second port of the inner operation. -/
def input (x : Data (n+1) k (Fin 1)) (m : Tape k n) : Data (n+1) k (Fin 2) :=
  ![x 0, mask m]

variable (F : Stage (n+1) k (Fin 2) (Fin 1))

/-- Independent words for the masks, inner operation and refresh. -/
abbrev Parts := Tape k n × Tape k F.r × Tape k (pairs (n+1))

/-- Split the circuit tape at the two boundaries. -/
def unpack (a : Tape k (n + (F.r + pairs (n+1)))) : Parts F :=
  let t := splitTape n (F.r + pairs (n+1)) a
  (t.1, splitTape F.r (pairs (n+1)) t.2)

/-- Boolean sum just before the final refresh. -/
def acc (x : Data (n+1) k (Fin 1)) (a : Parts F) :=
  F.run (input x a.1) a.2.1 0

/-- The result of the recombination occupies the first arithmetic share. -/
def result (x : Data (n+1) k (Fin 1)) (a : Parts F) : Fin (n+1) → BitVec k :=
  Fin.cons (xorSum (acc F x a)) (fun i => -(a.1 i))

/-- Required decoding property of the inner operation. -/
def Adds : Prop := ∀ x a, xorSum (F.run x a 0) = xorSum (x 0) + ∑ j, x 1 j

/-- The arithmetic shares sum to the Boolean input. -/
theorem correct (h : Adds F) (x : Data (n+1) k (Fin 1)) (a : Parts F) :
    ∑ j, result F x a j = xorSum (x 0) := by
  rw [Fin.sum_univ_succ]
  change xorSum (F.run (input x a.1) a.2.1 0) + ∑ j, -(a.1 j) = _
  rw [h]
  change xorSum (x 0) + ∑ j, mask a.1 j + ∑ j, -(a.1 j) = _
  simp [Fin.sum_univ_succ, mask, Finset.sum_neg_distrib]

/-- Inner labels, refresh rows and output labels. -/
abbrev Label := (F.Lab ⊕ Fin (n+1)) ⊕ Fin (n+1)

/-- A refresh row sees one output of the inner operation and its incident masks.
The first output cone can see all registered rows. -/
def view (l : Label F) (x : Data (n+1) k (Fin 1)) (a : Parts F)
    (y : Data (n+1) k (Fin 1)) (b : Parts F) : Prop :=
  match l with
  | .inl (.inl j) => mask a.1 (F.need j) = mask b.1 (F.need j) ∧
      F.view j (input x a.1) a.2.1 (input y b.1) b.2.1
  | .inl (.inr i) => mask a.1 i = mask b.1 i ∧
      F.view (F.out i) (input x a.1) a.2.1 (input y b.1) b.2.1 ∧ matrix a.2.2 i = matrix b.2.2 i
  | .inr i => mask a.1 i = mask b.1 i ∧
      (i = 0 → fresh (acc F x a) a.2.2 = fresh (acc F y b) b.2.2)

/-- Resource counts, outputs and probe labels of the full conversion. -/
def model : Model (n+1) k (Fin 1) (Fin 1) where
  r := n + (F.r + pairs (n+1))
  g := (n+1) + n + F.g + ((n+1)*(n+1)+n) + n*(1+(F.d+1))
  q := 0 + 0 + F.q + (n+1) + n*(F.d+1)
  d := F.d+1
  run x a _ := result F x (unpack F a)
  Lab := Label F
  need := Sum.elim (Sum.elim F.need id) id
  out := .inr
  index _ := rfl
  view l x a y b := view F l x (unpack F a) y (unpack F b)
  raw j := by
    induction j using Fin.addCases with
    | left i => exact ⟨.inr i.succ, fun _ _ _ _ h => h.1⟩
    | right j =>
      induction j using Fin.addCases with
      | left i =>
        obtain ⟨l,hl⟩ := F.raw i
        exact ⟨.inl (.inl l), fun x a y b h =>
          hl _ (unpack F a).2.1 _ (unpack F b).2.1 h.2⟩
      | right j =>
        obtain ⟨a,b,hab,hb,hp⟩ := HPC2.exists_pair j.isLt
        let i : Fin (n+1) := ⟨a, by omega⟩
        let l : Fin (n+1) := ⟨b,hb⟩
        have h : i ≠ l := Fin.ne_of_lt hab
        refine ⟨.inl (.inr i), fun x u y v e => ?_⟩
        have he := congrFun e.2.2 l
        rw [matrix,matrix,dite_eq_right h,dite_eq_right h,show slot i l h = j from Fin.ext hp] at he
        exact he

private theorem masks (D : Finset (Fin (n+1))) (hd : D.card < n+1)
    (p q : BitVec k) :
    ∃ e : Equiv.Perm (Tape k n), ∀ m, (∀ i ∈ D, mask m i = mask (e m) i) ∧
      (0 ∈ D → p + ∑ i, mask m i = q + ∑ i, mask (e m) i) := by
  by_cases h : 0 ∈ D
  · obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show D.card < (Finset.univ : Finset (Fin (n+1))).card by simpa using hd)
    cases j using Fin.cases with
    | zero => exact (hj h).elim
    | succ j =>
      let δ : Tape k n := fun i => if i = j then p - q else 0
      refine ⟨Equiv.addRight δ, fun m => ⟨fun i hi => ?_,fun _ => ?_⟩⟩
      · cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          have ne : i ≠ j := fun e => hj (e ▸ hi)
          change m i = m i + δ i
          simp [δ,ne]
      · rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
        change p + (0 + ∑ i, m i) = q + (0 + ∑ i, (m i + δ i))
        have he : ∑ i, δ i = p-q := by
          rw [Finset.sum_eq_single j]
          · simp [δ]
          · intro i _ hi
            simp [δ,hi]
          · simp
        rw [Finset.sum_add_distrib,he]
        abel
  · exact ⟨Equiv.refl _,fun _ => ⟨fun _ _ => rfl,fun hw => (h hw).elim⟩⟩

/-- For `n+1` shares, `P.card + A.card < n+1` leaves a free index.
When the request includes index zero, a free arithmetic mask permits
matching the totals before coupling the inner probes and refresh rows.
The circuit uses `IsRobustPINI.all_orders` for larger requests. -/
theorem simulate (hf : Adds F) : (model F).Sim := by
  classical
  intro P A hc
  change Finset ((F.Lab ⊕ Fin (n+1)) ⊕ Fin (n+1)) at P
  change P.card + A.card < n+1 at hc
  let U := P.toLeft.toLeft
  let S := P.toLeft.toRight
  let O := P.toRight
  have c₁ : P.toLeft.card + O.card = P.card := Finset.card_toLeft_add_card_toRight
  have c₂ : U.card + S.card = P.toLeft.card := Finset.card_toLeft_add_card_toRight
  obtain ⟨B,hb,need,sim⟩ := F.sim U S (by omega)
  have cb := Finset.card_union_le S B
  have co := Finset.card_union_le O (S ∪ B)
  have bound : (O ∪ (S ∪ B)).card ≤ P.card := by omega
  let D := A ∪ (O ∪ (S ∪ B))
  have hd : D.card < n+1 := (Finset.card_union_le _ _).trans_lt (by omega)
  have sub : S ∪ B ⊆ D := fun _ hi => Finset.mem_union_right _ (Finset.mem_union_right _ hi)
  have rows : S ⊆ D := fun _ hi => sub (Finset.mem_union_left _ hi)
  refine ⟨O ∪ (S ∪ B),bound,?_,fun x y h => ?_⟩
  · rintro ((l | i) | i) hi
    · exact sub (need _ (Finset.mem_toLeft.mpr (Finset.mem_toLeft.mpr hi)))
    · exact rows (Finset.mem_toRight.mpr (Finset.mem_toLeft.mpr hi))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_toRight.mpr hi))
  obtain ⟨e,he⟩ := masks D hd (xorSum (x 0)) (xorSum (y 0))
  have eq (m : Tape k n) (i : Fin 2) (j : Fin (n+1)) (hj : j ∈ S ∪ B) :
      input x m i j = input y (e m) i j := by
    fin_cases i
    · exact h 0 j (sub hj)
    · exact (he m).1 j (sub hj)
  choose f hF using fun m => sim _ _ (eq m)
  have step (m : Tape k n) (a : Tape k F.r) :=
    couple S (by omega) (0 ∈ D) (F.run (input x m) a 0)
      (F.run (input y (e m)) (f m a) 0)
      (fun i hi => F.stable 0 i _ _ _ _ (fun j => eq m j i (Finset.mem_union_left _ hi))
        ((hF m a).2 i hi))
      (fun h0 => by rw [hf,hf]; exact (he m).2 h0)
  choose z hz using step
  choose g hg using fun m => joinPerm (f m) (z m)
  obtain ⟨u,hu⟩ := joinPerm e g
  refine ⟨u,fun ρ => ?_⟩
  change Tape k (n + (F.r + pairs (n+1))) at ρ
  let t := unpack F ρ
  have split : unpack F (u ρ) =
      (e t.1,f t.1 t.2.1,z t.1 t.2.1 t.2.2) := by
    unfold unpack
    rw [hu]
    dsimp only
    rw [hg]
    rfl
  have out (i : Fin (n+1)) (hi : i ∈ D) : view F (.inr i) x t y (unpack F (u ρ)) := by
    rw [split]
    exact ⟨(he t.1).1 i hi,fun h0 => (hz t.1 t.2.1 t.2.2).2 (h0 ▸ hi)⟩
  refine ⟨?_,fun i hi => out i (Finset.mem_union_left _ hi)⟩
  change ∀ l ∈ P, view F l x t y (unpack F (u ρ))
  rintro ((l | i) | i) hi
  · have hl : l ∈ U := Finset.mem_toLeft.mpr (Finset.mem_toLeft.mpr hi)
    rw [split]
    exact ⟨(he t.1).1 _ (sub (need l hl)),(hF t.1 t.2.1).1 l hl⟩
  · have hr : i ∈ S := Finset.mem_toRight.mpr (Finset.mem_toLeft.mpr hi)
    rw [split]
    exact ⟨(he t.1).1 _ (rows hr),(hF t.1 t.2.1).2 i hr,(hz t.1 t.2.1 t.2.2).1 i hr⟩
  · exact out i (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_toRight.mpr hi)))

end Masking.PINIMixed.Pipeline.MaskedSum
