/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.OffDiagonal

/-!
# One simultaneous exchange per pair at width two

Each direction uses a permutation of a shared tape word. The sender
share and that word suffice to simulate any probe in the sender logic.
A register output exposes only itself. The recipient share and all
incoming messages suffice for any probe in the recipient logic.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.PairViews
open Product HPC2

variable {n : ℕ}

/-- The word from sender j to recipient i. -/
def msg (i j : Fin n) (x r : BitVec 2) :=
  if i < j then x ^^^ r else r ^^^ ((x &&& r) <<< 1)

/-- Each message permutes its tape word for every sender value. -/
def perm (i j : Fin n) (x : BitVec 2) : Equiv.Perm (BitVec 2) :=
  Function.Involutive.toPerm (msg i j x) (by
    intro r
    unfold msg
    split
    · simp [← BitVec.xor_assoc]
    · revert x r
      decide)

/-- Compose the two maps in opposite orders at opposite ends. -/
def entry (x : Fin n → BitVec 2) (a : Tape 2 (pairs n)) (i j : Fin n) :=
  if h : i = j then 0 else msg j i (x i) (msg i j (x j) (a (slot i j h)))

/-- The local share receives a correction to its high bit. -/
def result (x : Fin n → BitVec 2) (a : Tape 2 (pairs n)) (i : Fin n) :=
  x i ^^^ (xorSum (entry x a i) &&& 2)

/-- A row or a directed transmission with the sender listed first. -/
abbrev Label (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

/-- Additional equalities sufficient to match the probes with this label. -/
def see (l : Label n) (x : Data n 2 (Fin 1)) (a : Tape 2 (pairs n))
    (y : Data n 2 (Fin 1)) (b : Tape 2 (pairs n)) : Prop :=
  match l with
  | .inl i => ∀ j (h : i ≠ j),
      msg i j (x 0 j) (a (slot i j h)) = msg i j (y 0 j) (b (slot i j h))
  | .inr (i,j) => ∀ h : i ≠ j, a (slot i j h) = b (slot i j h)

/-- Resources and labels for the parallel rows. -/
def model (n : ℕ) : Model n 2 (Fin 1) (Fin 1) where
  r := pairs n
  g := n * (6*(n-1)+2)
  q := n * (n-1)
  d := 1
  run x a _ := result (x 0) a
  Lab := Label n
  need := Sum.elim id Prod.fst
  out := .inl
  index _ := rfl
  view := see
  raw t := by
    obtain ⟨a,b,hab,hb,hp⟩ := exists_pair t.isLt
    let i : Fin n := ⟨a, by omega⟩
    let j : Fin n := ⟨b,hb⟩
    have h : i ≠ j := Fin.ne_of_lt hab
    refine ⟨.inr (i,j), fun x r y s e => ?_⟩
    rw [← show slot i j h = t from Fin.ext hp]
    exact e h

variable (D : Finset (Fin n)) (x y : Fin n → BitVec 2)

/-- Change the tape only if exactly one endpoint requests the received message. -/
def change (i j : Fin n) : Equiv.Perm (BitVec 2) :=
  if i ∈ D ∧ j ∉ D then (perm i j (x j)).trans (perm i j (y j)).symm
  else if j ∈ D ∧ i ∉ D then (perm j i (x i)).trans (perm j i (y i)).symm
  else Equiv.refl _

private theorem pack :
    ∃ e : Equiv.Perm (Tape 2 (pairs n)), ∀ a i j h,
      e a (slot i j h) = change D x y i j (a (slot i j h)) := by
  have each (t : Fin (pairs n)) : ∃ p, ∀ i j h, slot i j h = t → p = change D x y i j := by
    obtain ⟨a,b,hab,hb,hp⟩ := exists_pair t.isLt
    let u : Fin n := ⟨a, by omega⟩
    let v : Fin n := ⟨b,hb⟩
    refine ⟨change D x y u v, fun i j h he => ?_⟩
    rcases pairId_inj hab.ne (fun e => h (Fin.ext e)) (hp.trans (congrArg Fin.val he).symm)
      with ⟨e,f⟩ | ⟨e,f⟩
    · rw [show u = i from Fin.ext e, show v = j from Fin.ext f]
    · rw [show u = j from Fin.ext e, show v = i from Fin.ext f]
      by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp [change,hi,hj]
  choose p hp using each
  exact ⟨Equiv.piCongrRight p, fun a i j h =>
    congrArg (fun f : Equiv.Perm (BitVec 2) => f (a (slot i j h))) (hp _ i j h rfl)⟩

/-- A probe of a transmission pays for the sender. When the sender is
already requested as a row, the probe can pay for the other endpoint. -/
theorem simulate (n : ℕ) : (model n).Sim := by
  intro P A _
  change Finset (Label n) at P
  let D := A ∪ P.toLeft
  let pay := fun p : Fin n × Fin n => if p.1 ∈ D then p.2 else p.1
  let B := P.toLeft ∪ P.toRight.image pay
  have sub : D ⊆ A ∪ B :=
    Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left
  have both (i j : Fin n) (h : Sum.inr (i,j) ∈ P) :
      i ∈ A ∪ B ∧ (i ∈ D → j ∈ A ∪ B) := by
    have p : pay (i,j) ∈ A ∪ B := Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem pay (Finset.mem_toRight.mpr h)))
    by_cases hi : i ∈ D
    · exact ⟨sub hi,fun _ => by simpa [pay,hi] using p⟩
    · exact ⟨by simpa [pay,hi] using p,fun e => (hi e).elim⟩
  refine ⟨B,le_trans (Finset.card_union_le _ _)
    ((Nat.add_le_add_left Finset.card_image_le _).trans_eq Finset.card_toLeft_add_card_toRight),
    ?_,fun x y h => ?_⟩
  · rintro (i | ⟨i,j⟩) e
    · exact sub (Finset.mem_union_right _ (Finset.mem_toLeft.mpr e))
    · exact (both i j e).1
  obtain ⟨e,he⟩ := pack D (x 0) (y 0)
  refine ⟨e,fun a => ?_⟩
  change Tape 2 (pairs n) at a
  have row (i : Fin n) (hi : i ∈ D) : see (.inl i) x a y (e a) := by
    intro j hj
    rw [he]
    by_cases hj' : j ∈ D
    · simp [change,hi,hj',h 0 j (sub hj')]
    · rw [change,ite_eq_left ⟨hi,hj'⟩]
      exact ((perm i j (y 0 j)).apply_symm_apply _).symm
  refine ⟨?_,fun i hi => row i (Finset.mem_union_left _ hi)⟩
  rintro (i | ⟨i,j⟩) el
  · exact row i (Finset.mem_union_right _ (Finset.mem_toLeft.mpr el))
  · intro hij
    change a (slot i j hij) = e a (slot i j hij)
    rw [he]
    obtain ⟨hi,hj⟩ := both i j el
    by_cases h1 : i ∈ D
    · simp [change,h1,h 0 j (hj h1)]
    · simp [change,h1,h 0 i hi]

private theorem decode (x : Fin n → BitVec 2) (M : Fin n → Fin n → BitVec 2)
    (hd : ∀ i, M i i = 0)
    (hp : ∀ i j, i < j → M i j ^^^ M j i = (x i &&& x j) <<< 1) :
    ∑ i, x i = xorSum x ^^^ (xorSum (fun i => xorSum (M i)) &&& 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    let f := fun i : Fin m => x i.succ
    let N := fun i j : Fin m => M i.succ j.succ
    have pair : xorSum (fun j : Fin m => M 0 j.succ) ^^^
        xorSum (fun j : Fin m => M j.succ 0) = (x 0 &&& xorSum f) <<< 1 := by
      rw [← xorSum_xor]
      simp_rw [hp _ _ (Fin.succ_pos _)]
      exact xorSum_map (fun z => (x 0 &&& z) <<< 1) (by simp)
        ((by decide : ∀ a b c : BitVec 2, (a &&& (b ^^^ c)) <<< 1 =
          ((a &&& b) <<< 1) ^^^ ((a &&& c) <<< 1)) (x 0)) f
    rw [Fin.sum_univ_succ,ih f N (fun i => hd i.succ)
      (fun i j e => hp i.succ j.succ (Nat.succ_lt_succ e)),xorSum_succ x,xorSum_succ,
      xorSum_succ (M 0),hd]
    simp only [show ∀ z : BitVec 2, 0 ^^^ z = z by decide,
      show ∀ i : Fin m, xorSum (M i.succ) = _ from fun i => xorSum_succ (M i.succ)]
    rw [xorSum_xor,← BitVec.xor_assoc,pair]
    exact (by decide : ∀ a b c : BitVec 2, a + (b ^^^ (c &&& 2)) =
      a ^^^ b ^^^ ((((a &&& b) <<< 1) ^^^ c) &&& 2)) _ _ _

/-- One exchange of all messages converts the shares in either direction. -/
theorem correct (x : Fin n → BitVec 2) (a : Tape 2 (pairs n)) :
    xorSum (result x a) = ∑ i, x i ∧ ∑ i, result x a i = xorSum x := by
  have hd : ∀ i, entry x a i i = 0 := by simp [entry]
  have hp : ∀ i j, i < j → entry x a i j ^^^ entry x a j i = (x i &&& x j) <<< 1 := by
    intro i j h
    simp only [entry,dite_eq_right h.ne,dite_eq_right h.ne',slot_swap h.ne,
      msg,ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
    exact (by decide : ∀ a b r : BitVec 2,
      (b ^^^ r ^^^ ((a &&& (b ^^^ r)) <<< 1)) ^^^ (b ^^^ (r ^^^ ((a &&& r) <<< 1))) =
      (a &&& b) <<< 1) _ _ _
  have eq : xorSum (result x a) =
      xorSum x ^^^ (xorSum (fun i => xorSum (entry x a i)) &&& 2) := by
    unfold result
    rw [xorSum_xor]
    exact congrArg _ (xorSum_map (· &&& (2 : BitVec 2)) rfl (by decide) _)
  refine ⟨eq.trans (decode x _ hd hp).symm,?_⟩
  rw [decode (result x a) _ hd,eq,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  intro i j h
  rw [hp _ _ h]
  exact (by decide : ∀ a b c d : BitVec 2, (a &&& b) <<< 1 =
    ((a ^^^ (c &&& 2)) &&& (b ^^^ (d &&& 2))) <<< 1) _ _ _ _

end Masking.PINIMixed.Pipeline.PairViews
