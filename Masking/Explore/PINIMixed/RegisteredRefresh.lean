/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.WordHPC
public import Masking.Gadgets.Coron17.Uniform
public import Masking.Gadgets.Coron17.Coupling

/-!
# A registered pairwise refresh before recombination

Each row sees its incoming cone and every mask on an incident edge.
For `S.card < n`, assume the inputs agree on the requested rows in
`S`. A permutation fixes every incident mask there. With equal XOR
totals a shift through a free vertex matches the full refreshed vector.
A register on each row isolates the final XOR.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Recombine

open Product
variable {n k d : ℕ}

/-- Symmetric matrix of the independent masks, with zero diagonal. -/
def matrix (r : Tape k (pairs n)) (i j : Fin n) : BitVec k :=
  if h : i = j then 0 else r (slot i j h)

/-- Refresh all shares using the incident masks. -/
def fresh (x : Fin n → BitVec k) (r : Tape k (pairs n)) (i : Fin n) :=
  x i ^^^ xorSum (matrix r i)

/-- Both copies of every mask cancel. -/
theorem total (x : Fin n → BitVec k) (r : Tape k (pairs n)) : xorSum (fresh x r) = xorSum x := by
  have h : xorSum (fun i => xorSum (matrix r i)) = 0 := by
    refine ISW.xorSum_symmetric _ (fun i => by simp [matrix]) ?_
    intro i j
    by_cases e : i = j
    · rw [e]
    simp only [matrix,dite_eq_right e,dite_eq_right (Ne.symm e),slot_swap e]
  unfold fresh
  rw [xorSum_xor, h]
  simp

private theorem shiftAt (p : Fin n) (δ : Fin n → BitVec k) :
    ∃ z : Tape k (pairs n), ∀ i, i ≠ p → ∀ j,
      matrix z i j = if j = p then δ i else 0 := by
  have one (a : Fin (pairs n)) : ∃ z : BitVec k, ∀ i j : Fin n, i ≠ p →
      ∀ h : i ≠ j, slot i j h = a → z = if j = p then δ i else 0 := by
    by_cases h : ∃ i : Fin n, ∃ hi : i ≠ p, slot i p hi = a
    · obtain ⟨i,hi,rfl⟩ := h
      refine ⟨δ i, fun u v hu huv e => ?_⟩
      rcases HPC2.pairId_inj (fun h => huv (Fin.ext h)) (fun h => hi (Fin.ext h))
        (congrArg Fin.val e) with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
      · simp [Fin.ext h₁,Fin.ext h₂]
      · exact absurd (Fin.ext h₁) hu
    · exact ⟨0,fun i j hi hij he => (ite_eq_right
        (show j ≠ p by rintro rfl; exact h ⟨i,hi,he⟩)).symm⟩
  choose z hz using one
  refine ⟨z,fun i hi j => ?_⟩
  by_cases h : i = j
  · subst j
    simp [matrix,hi]
  · rw [matrix,dite_eq_right h]
    exact hz _ i j hi h rfl

/-- Assume fewer than n requested rows and agreement on those inputs.
Fix all their incident masks. A full match also requires equal XOR totals. -/
theorem couple (S : Finset (Fin n)) (hs : S.card < n) (want : Prop)
    (x y : Fin n → BitVec k) (hx : ∀ i ∈ S, x i = y i)
    (he : want → xorSum x = xorSum y) :
    ∃ e : Equiv.Perm (Tape k (pairs n)), ∀ r,
      (∀ i ∈ S, matrix r i = matrix (e r) i) ∧ (want → fresh x r = fresh y (e r)) := by
  by_cases hw : want
  · obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S.card < (Finset.univ : Finset (Fin n)).card by simpa)
    obtain ⟨z,hz⟩ := shiftAt p (fun i => x i ^^^ y i)
    have row (r : Tape k (pairs n)) (i : Fin n) (hi : i ≠ p) :
        matrix (Coron.shift z r) i =
          fun j => matrix r i j ^^^ (if j = p then x i ^^^ y i else 0) := by
      funext j
      rw [← hz i hi j]
      by_cases h : i = j <;> simp [matrix,h,Coron.shift_apply]
    refine ⟨Coron.shift z, fun r => ⟨fun i hi => ?_, fun _ => ?_⟩⟩
    · rw [row r i (fun e => hp (e ▸ hi)), hx i hi]
      simp
    · refine xorEncoding_isCancellative n k _ _ p (fun i hi => ?_) ?_
      · rw [fresh, fresh, row r i hi, xorSum_xor, ISW.xorSum_single]
        rw [BitVec.xor_comm (y i), BitVec.xor_comm (x i) (xorSum _)]
        simp [BitVec.xor_assoc]
      · exact (total _ _).trans ((he hw).trans (total _ _).symm)
  · exact ⟨Equiv.refl _, fun _ => ⟨fun _ _ => rfl,fun h => (hw h).elim⟩⟩

variable {C : Context k} {p : Block C} {S : Rel C}

/-- Attach the incident masks and register one refreshed share. -/
def row (x : C.Run → Fin (n+1) → BitVec k) (r : C.Run → Tape k (pairs (n+1)))
    (i : Fin (n+1)) (a : Pin p (fun u => x u i) d S)
    (b : ∀ j, Pin p (fun u => r u j) 0 (fun u v => r u j = r v j))
    (hs : Safe C S) (hm : ∀ u v, S u v → matrix (r u) i = matrix (r v) i)
    (hd : d+1 ≤ C.limit) :
    Step p (n+1) 1 (fun q => Pin q (fun u => fresh (x u) (r u) i) (d+1)
      (fun u v => fresh (x u) (r u) i = fresh (x v) (r v) i)) := by
  let e := Equiv.swap (0 : Fin (n+1)) i
  let f := fun u (l : Fin n) => matrix (r u) i (e l.succ)
  let w : ∀ l, Pin p (fun u => f u l) 0 S := fun l => by
    have h : i ≠ e l.succ := fun h => Fin.succ_ne_zero l
      (e.injective (h.symm.trans (Equiv.swap_apply_left _ _).symm))
    refine ((b (slot i _ h)).cast (fun u => ?_) rfl).use ?_
    · simp [f,matrix,h]
    · intro u v he
      simpa [matrix,h] using congrFun (hm u v he) (e l.succ)
  let t := foldAt hs a f w (Nat.zero_le _)
  let v : Pin t.next (fun u => fresh (x u) (r u) i) d S := t.result.cast (fun u => by
    rw [fresh, ← xorSum_comp_equiv _ e, xorSum_succ, Function.comp_apply,
      show e 0 = i from Equiv.swap_apply_left _ _, show matrix (r u) i i = 0 by simp [matrix]]
    simp [f]) rfl
  exact t.follow (reg v hd)

/-- Register every row and fold its outputs. All XOR cones after the
registers are covered by equality of the full refreshed vector. -/
def finish (x : C.Run → Fin (n+1) → BitVec k) (r : C.Run → Tape k (pairs (n+1)))
    (s : Fin (n+1) → Rel C) (a : ∀ i, Pin p (fun u => x u i) d (s i))
    (b : ∀ j, Pin p (fun u => r u j) 0 (fun u v => r u j = r v j))
    (hs : ∀ i, Safe C (s i)) (hm : ∀ i u v, s i u v → matrix (r u) i = matrix (r v) i)
    (hd : d+1 ≤ C.limit) (ht : Safe C S)
    (he : ∀ u v, S u v → fresh (x u) (r u) = fresh (x v) (r v)) :
    Step p ((n+1)*(n+1)+n) (n+1) (fun q => Pin q (fun u => xorSum (x u)) (d+1) S) := by
  let z := fun u => fresh (x u) (r u)
  let t := tabulate (f := fun i u => z u i) (s := fun i u v => z u i = z v i)
    p (n+1) 1 (d+1) fun _ keep i => row x r i (keep (a i)) (fun j => keep (b j))
      (hs i) (hm i) hd
  let w := fun i => (t.result i).use (T := S) fun u v h => congrFun (he u v h) i
  let l := foldXor ht (w 0) (fun u (i : Fin n) => z u i.succ) (fun i => w i.succ)
  refine ((t.follow l).cost rfl (Nat.mul_one _)).give (l.result.cast ?_ rfl)
  intro u
  exact (xorSum_succ (z u)).symm.trans (total _ _)

end Masking.PINIMixed.Pipeline.Recombine
