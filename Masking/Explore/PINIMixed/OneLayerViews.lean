/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.OneLayerProduct

/-!
# Coupling all observations in a point function

An input probe fixes a row of masks. Each probe of a coefficient
calculation fixes one mask in every row and the pads of that term.
An output probe fixes its own pads and the registered messages.
The free mask positions can differ from row to row.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.OneLayer
variable {n k : ℕ} {R : Type} [CommRing R]

/-- Three sufficient views for all probes of a point function. -/
inductive Label (n : ℕ)
  /-- Raw input and all its masks. -/
  | sender (i : Fin n)
  /-- The coefficient calculation before the register. -/
  | prep (s : Fin (terms n))
  /-- A row of output logic. -/
  | row (i : Fin n)

/-- A coefficient probe has no data input. Charge it to the distinguished index. -/
def need (o : Fin n) : Label n → Fin n
  | .sender i | .row i => i
  | .prep _ => o

/-- Additional equalities sufficient to match one observation. -/
def see (o : Fin n) (z : R) (v : Fin n → BitVec k) (l : Label n)
    (x : Fin n → BitVec k) (a : Coins n R) (y : Fin n → BitVec k) (b : Coins n R) : Prop :=
  match l with
  | .sender i => a.1 i = b.1 i
  | .prep s => (∀ i, a.1 i (col o (digit s i)) = b.1 i (col o (digit s i))) ∧ a.2 s = b.2 s
  | .row i => address v x a = address v y b ∧ message o z a = message o z b ∧
      ∀ s, a.2 s i = b.2 s i

/-- The message registers and the address registers form one parallel layer. -/
def model (e : R ≃ BitVec k) (o : Fin n) (z : R) (v : Fin n → BitVec k) (g : ℕ) :
    Model n k (Fin 1) (Fin 1) where
  r := words n
  g := g
  q := n + terms n
  d := 1
  run x a _ i := e (output o z v (x 0) (unpack e n a) i)
  Lab := Label n
  need := need o
  out := .row
  index _ := rfl
  view l x a y b := see o z v l (x 0) (unpack e n a) (y 0) (unpack e n b)
  raw j := by
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := n*n) (n := terms n*n)).surjective j
    cases i with
    | inl u =>
      obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := n)).surjective u
      refine ⟨.sender i,fun x a y b h => e.symm.injective ?_⟩
      exact congrFun h j
    | inr u =>
      obtain ⟨⟨s,j⟩,rfl⟩ := (finProdFinEquiv (m := terms n) (n := n)).surjective u
      refine ⟨.prep s,fun x a y b h => e.symm.injective ?_⟩
      exact congrFun h.2 j

/-- A position to avoid for each probe in the choice of a free column. -/
def avoid (o i : Fin n) : Label n → Fin n
  | .prep s => col o (digit s i)
  | _ => o

private theorem free (P : Finset (Label n)) (h : P.card < n) (o i : Fin n) :
    ∃ j, ∀ s, Label.prep s ∈ P → col o (digit s i) ≠ j := by
  have e := lt_of_le_of_lt (Finset.card_image_le (s := P) (f := avoid o i)) h
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (P.image (avoid o i)).card < Finset.univ.card by simpa)
  exact ⟨j, fun s hs he => hj (Finset.mem_image.mpr ⟨.prep s,hs,he⟩)⟩

/-- Change the input masks and then compensate at a free output.
The second translation depends only on the first matrix. -/
theorem couple (o : Fin n) (z : R) (v : Fin n → BitVec k)
    (P : Finset (Label n)) (D : Finset (Fin n)) (hp : P.card < n) (hd : D.card < n)
    (hsub : ∀ l ∈ P, need o l ∈ D) (x y : Fin n → BitVec k) (h : ∀ i ∈ D, x i = y i) :
    ∃ E : Equiv.Perm (Coins n R), ∀ a, (∀ l ∈ P, see o z v l x a y (E a)) ∧
      (∀ i ∈ D, see o z v (.row i) x a y (E a)) := by
  choose t ht using free P hp o
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show D.card < (Finset.univ : Finset (Fin n)).card by simpa)
  let δ := fun i => (if y i = v i then (1 : R) else 0) - (if x i = v i then 1 else 0)
  let M := Equiv.addRight (fun i l => if l = t i then δ i else 0)
  let diff := fun r s => coeff o z (M r) s - coeff o z r s
  let E : Equiv.Perm (Coins n R) := Equiv.prodShear M
    (fun r => Equiv.addRight (fun s l => if l = j then diff r s else 0))
  refine ⟨E,fun a => ?_⟩
  have m (i l : Fin n) : (E a).1 i l = a.1 i l + if l = t i then δ i else 0 := rfl
  have p (s : Fin (terms n)) (l : Fin n) :
      (E a).2 s l = a.2 s l + if l = j then diff a.1 s else 0 := rfl
  have ad : address v x a = address v y (E a) := by
    funext i
    simp only [address,m,Finset.sum_add_distrib]
    simp [δ]
    abel
  have msg : message o z a = message o z (E a) := by
    funext s
    simp only [message,p,Finset.sum_add_distrib]
    change coeff o z a.1 s - _ = coeff o z (M a.1) s - _
    simp [diff]
    abel
  have row (i : Fin n) (hi : i ∈ D) : see o z v (.row i) x a y (E a) := by
    refine ⟨ad,msg,fun s => ?_⟩
    simp [p,show i ≠ j from fun h => hj (h ▸ hi)]
  refine ⟨fun l hl => ?_,row⟩
  cases l with
  | row i => exact row i (hsub _ hl)
  | sender i =>
    change a.1 i = (E a).1 i
    funext l
    simp [m,δ,h i (hsub _ hl)]
  | prep s =>
    have hm (i : Fin n) : a.1 i (col o (digit s i)) = (E a).1 i (col o (digit s i)) := by
      simp [m,ht i s hl]
    have hz : diff a.1 s = 0 := by
      change coeff o z (E a).1 s - coeff o z a.1 s = 0
      simp only [coeff,← hm,sub_self]
    exact ⟨hm,funext fun l => by simp [p,hz]⟩

/-- The joint simulation uses a common permutation for all requested signals. -/
theorem simulate (e : R ≃ BitVec k) (o : Fin n) (z : R) (v : Fin n → BitVec k) (g : ℕ) :
    (model e o z v g).Sim := by
  intro P A h
  change Finset (Label n) at P
  change P.card + A.card < n at h
  let B := P.image (need o)
  have hb : B.card ≤ P.card := Finset.card_image_le
  have sub (l) (hl : l ∈ P) : need o l ∈ A ∪ B :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl)
  refine ⟨B,hb,sub,fun x y hx => ?_⟩
  obtain ⟨E,hE⟩ := couple o z v P (A ∪ B) (by omega)
    ((Finset.card_union_le _ _).trans_lt (by omega)) sub (x 0) (y 0) (hx 0)
  let U := unpack e n
  refine ⟨(U.trans E).trans U.symm,fun a => ?_⟩
  change Tape k (words n) at a
  have he : U (((U.trans E).trans U.symm) a) = E (U a) := U.apply_symm_apply _
  change (∀ l ∈ P, see o z v l (x 0) (U a) (y 0) (U (((U.trans E).trans U.symm) a))) ∧
    (∀ i ∈ A, see o z v (.row i) (x 0) (U a) (y 0) (U (((U.trans E).trans U.symm) a)))
  rw [he]
  exact ⟨(hE (U a)).1,fun i hi => (hE (U a)).2 i (Finset.mem_union_left _ hi)⟩

end Masking.PINIMixed.Pipeline.OneLayer
