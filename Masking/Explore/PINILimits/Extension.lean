/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Triangular
public import Masking.Explore.PINILimits.TailCounts

/-!
# Extending a conversion by Boolean prefix sharings

Keep every final output on every tape. Allow the other prefix values
to be functions of the input and tape. No additional randomness is
available. For full-order PINI the exact condition is a lower bound
on the number of tapes for each attainable output.
-/

@[expose] public section

namespace Masking.PINILimits.PrefixTape

open Joint TailCounts

variable {n k : ℕ} {R W : Type}
  {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W}

/-- Auxiliary prefix sharings on the original tape. The last row is
the actual output at every input and tape. Matching concerns joint support. -/
def Extends (G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W) : Prop :=
  ∃ Y : (Fin (n+1) → BitVec k) → R → Fin (n+1) → Fin (n+1) → BitVec k,
    (∀ x r i, Y x r i (Fin.last n) = G.output (fun _ => x) r 0 i) ∧
    Matches Y ∧ ∀ x r j, xorSum (fun i => Y x r i j) = total x j

/-- Stored prefix wires supply an extension directly. -/
theorem StoresPrefixes.extends (h : StoresPrefixes G) : Extends G := by
  obtain ⟨w,hw,hm,hc⟩ := h
  exact ⟨_,fun x r i => by rw [hw]; rfl,hm,hc⟩

/-- The masks for all prefixes strictly shorter than the input. -/
abbrev Earlier (n k : ℕ) := (j : Fin n) → Fin j.val → EvenWord k

/-- Number of even words needed for all the shorter prefixes. -/
def pairsBefore (n : ℕ) := n * (n-1) / 2

/-- The last row accounts for n of the mask positions. -/
theorem pairs_split (n : ℕ) : n * (n+1) / 2 = n + pairsBefore n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [pairsBefore,Nat.add_sub_cancel]
    rw [show (n+1)*(n+1+1) = (n+1)*n + 2*(n+1) by ring]
    omega

/-- Exact size of the tape for the shorter prefixes. -/
theorem earlier_card (n k : ℕ) :
    Fintype.card (Earlier n k) = (2 ^ (k-1)) ^ pairsBefore n := by
  cases n with
  | zero => simp [Earlier,pairsBefore]
  | succ n =>
    rw [pairsBefore,Nat.add_sub_cancel,Nat.mul_comm]
    exact tape_card n k

private def out (G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W)
    (x : Fin (n+1) → BitVec k) (r : R) := G.output (fun _ => x) r 0

private def tail (G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W)
    (x : Fin (n+1) → BitVec k) (r : R) (j : Fin n) := out G x r j.succ

private theorem last_sum (x : Fin (n+1) → BitVec k) :
    total x (Fin.last n) = ∑ j, x j := by
  simp only [total,Fin.val_last,ite_eq_left (Nat.le_of_lt_succ (Fin.isLt _))]

private theorem earlier_match (i : Fin (n+1)) (x y : Fin (n+1) → BitVec k)
    (h : ∀ j, j ≠ i → x j = y j) (a : Earlier n k) :
    ∃ b : Earlier n k, ∀ l, l ≠ i → ∀ j : Fin n,
      sharing j.castSucc y (b j) l = sharing j.castSucc x (a j) l := by
  suffices ∀ j : Fin n, ∃ v : Fin j.val → EvenWord k, ∀ l, l ≠ i →
      sharing j.castSucc y v l = sharing j.castSucc x (a j) l by
    choose b hb using this
    exact ⟨b,fun l hl j => hb j l hl⟩
  intro j
  let S := Finset.univ.filter fun u => embed j.castSucc u ≠ i
  have hs : S.card ≤ j.val+1 := by simpa using Finset.card_le_univ S
  obtain ⟨e,he⟩ := (simulatable_outputs_of_isPINI (evenMaskA2B_isPINI j.val k _) S hs
    (restricted j.castSucc x) (restricted j.castSucc y)
    (fun _ l hl => h _ (Finset.mem_filter.mp hl).2)).exists_equiv
  refine ⟨e (a j),fun l hl => ?_⟩
  unfold sharing pad
  split
  · rename_i he'
    let u : Fin (j.val+1) := ⟨l.val,Nat.lt_succ_of_le he'⟩
    have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
    exact congrFun (he (a j)) (0,⟨u,hu⟩)
  · rfl

variable [Fintype R] [DecidableEq W]

omit [DecidableEq W] in
private theorem choose_earlier
    (hc : Implements G (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) fun s => s)
    (h : ∀ x r, (2 ^ (k-1)) ^ pairsBefore n ≤ multiplicity G x (tail G x r)) :
    ∃ a : (Fin (n+1) → BitVec k) → R → Earlier n k, ∀ x r b,
      ∃ s, out G x s = out G x r ∧ a x s = b := by
  classical
  let F (x : Fin (n+1) → BitVec k) (u : Fin n → BitVec k) := {s : R // tail G x s = u}
  have get (x u) (hu : ∃ r, tail G x r = u) :
      Nonempty (Earlier n k ↪ F x u) := by
    obtain ⟨r,rfl⟩ := hu
    apply Function.Embedding.nonempty_of_card_le
    rw [earlier_card,Fintype.card_subtype]
    exact h x r
  let f (x u) (hu : ∃ r, tail G x r = u) := Classical.choice (get x u hu)
  let a (x : Fin (n+1) → BitVec k) (r : R) :=
    Function.invFun (f x (tail G x r) ⟨r,rfl⟩) (⟨r,rfl⟩ : F x (tail G x r))
  refine ⟨a,fun x r b => ?_⟩
  let s := f x (tail G x r) ⟨r,rfl⟩ b
  refine ⟨s.val,?_,?_⟩
  · apply MixedPINI.xorEncoding_fixesShare (n+1) k 0
    · exact (hc (fun _ => x) s.val 0).trans (hc (fun _ => x) r 0).symm
    · intro j
      induction j using Fin.cases with
      | zero => simp
      | succ j => exact fun _ => congrFun s.property j
  · have aux (u : Fin n → BitVec k) (hu : ∃ r, tail G x r = u)
        (z : F x u) : a x z.val = Function.invFun (f x u hu) z := by
      obtain ⟨z,hz⟩ := z
      subst u
      rfl
    rw [aux _ ⟨r,rfl⟩ s]
    exact Function.leftInverse_invFun (f x _ ⟨r,rfl⟩).injective b

/-- A large enough fibre for each actual output supplies all earlier
prefix masks while leaving the final sharing unchanged. -/
theorem extends_of_multiplicity
    (hc : Implements G (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) fun s => s)
    (hp : IsPINI G n)
    (h : ∀ x r, (2 ^ (k-1)) ^ pairsBefore n ≤ multiplicity G x
      (fun j => G.output (fun _ => x) r 0 j.succ)) : Extends G := by
  obtain ⟨a,ha⟩ := choose_earlier hc h
  let Y (x : Fin (n+1) → BitVec k) (r : R) (l : Fin (n+1)) :=
    Fin.lastCases (motive := fun _ => BitVec k) (out G x r l)
      (fun j => sharing j.castSucc x (a x r j) l)
  refine ⟨Y,fun _ _ _ => by simp [Y,out],?_,?_⟩
  · intro i x y hx r
    let S := Finset.univ.erase i
    obtain ⟨e,he⟩ := (simulatable_outputs_of_isPINI hp S (by simp [S])
      (fun _ => x) (fun _ => y) (fun _ j hj => hx j (Finset.mem_erase.mp hj).1)).exists_equiv
    obtain ⟨b,hb⟩ := earlier_match i x y hx (a x r)
    obtain ⟨s,hs,hs'⟩ := ha y (e r) b
    refine ⟨s,fun l hl => funext fun j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
      simp only [Y,Fin.lastCases_last,hs]
      exact congrFun (he r) (0,⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩⟩)
    | cast j =>
      simp only [Y,Fin.lastCases_castSucc,hs']
      exact hb _ hl j
  · intro x r j
    induction j using Fin.lastCases with
    | last =>
      simp only [Y,Fin.lastCases_last,last_sum]
      exact hc (fun _ => x) r 0
    | cast j =>
      simp only [Y,Fin.lastCases_castSucc]
      exact sharing_correct _ _ _

/-- The low-bit changes on the tail, as a function of the actual tape. -/
def pattern (G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W)
    (x : Fin (n+1) → BitVec k) (r : R) : Fin n → Bool :=
  changes x (fun j => G.output (fun _ => x) r 0 j.succ)

omit [DecidableEq W] in
/-- Each attainable pattern accounts for the same number of tapes at
every input when the tail counts obey the full-order table law. -/
theorem pattern_count (hk : 1 ≤ k)
    (h : ∀ x u, multiplicity G x u = table G (changes x u))
    (x : Fin (n+1) → BitVec k) (b : Fin n → Bool) :
    count (pattern G x) b = (2 ^ (k-1)) ^ n * table G b := by
  let U := Finset.univ.filter fun u : Fin n → BitVec k => changes x u = b
  have mem (u) : u ∈ U ↔ changes x u = b := by simp [U]
  have hu : U.card = (2 ^ (k-1)) ^ n := by
    have e : U = Fintype.piFinset fun j =>
        Finset.univ.filter fun w : BitVec k => par w = (b j ^^ par (x j.succ)) := by
      ext u
      rw [mem,Fintype.mem_piFinset,funext_iff]
      refine forall_congr' fun j => ?_
      simp only [changes,Finset.mem_filter,Finset.mem_univ,true_and]
      cases b j <;> cases par (x j.succ) <;> cases par (u j) <;> decide
    rw [e,Fintype.card_piFinset]
    simp [card_filter_par hk]
  calc
    count (pattern G x) b = ∑ u ∈ U, multiplicity G x u := by
      change _ = ∑ u ∈ U, (Finset.univ.filter fun r => tail G x r = u).card
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact congrArg Finset.card (Finset.filter_congr fun r _ => (mem _).symm)
    _ = ∑ _u ∈ U, table G b :=
      Finset.sum_congr rfl fun u hu => (h x u).trans (congrArg _ ((mem u).mp hu))
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,hu]

omit [Fintype R] [DecidableEq W] in
private theorem same_pattern
    (hc : Implements G (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) fun s => s)
    (i : Fin (n+1)) {x y : Fin (n+1) → BitVec k} {r s : R}
    (hx : ∀ j, j ≠ i → x j = y j) (he : ∀ j, j ≠ i → out G y s j = out G x r j) :
    pattern G y s = pattern G x r := by
  have update {u v : Fin (n+1) → BitVec k} (h : ∀ j, j ≠ i → u j = v j) :
      par (∑ j, u j) = (par (∑ j, v j) ^^ (par (u i) ^^ par (v i))) := by
    have e : Function.update v i (u i) = u := by
      funext j
      by_cases hji : j = i
      · simp [hji]
      · exact (Function.update_of_ne hji _ _).trans (h j hji).symm
    have h' := sum_update_eq v i (u i)
    rw [e] at h'
    rw [h',par_add,par_sub]
  have par_out (x r) : par (∑ j, out G x r j) = par (∑ j, x j) := by
    rw [← par_xorSum_eq_par_sum]
    exact congrArg par (hc (fun _ => x) r 0)
  have p := update he
  rw [par_out,par_out,update (fun j hj => (hx j hj).symm)] at p
  funext j
  change (par (out G y s j.succ) ^^ par (y j.succ)) =
    (par (out G x r j.succ) ^^ par (x j.succ))
  by_cases hj : j.succ = i
  · rw [hj]
    exact (by decide : ∀ a b c d e : Bool, (a ^^ (b ^^ c)) = (a ^^ (d ^^ e)) →
      (d ^^ b) = (e ^^ c)) _ _ _ _ _ p
  · rw [hx _ hj,he _ hj]

/-- Every positive entry of the tail table pays separately for all
shorter prefixes. Restrict matching to a fixed pattern of low-bit changes. -/
theorem Extends.table_le (hk : 1 ≤ k)
    (hc : Implements G (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) fun s => s)
    (hp : IsPINI G n) (h : Extends G) (b : Fin n → Bool) (hb : 0 < table G b) :
    (2 ^ (k-1)) ^ pairsBefore n ≤ table G b := by
  classical
  obtain ⟨Y,hy,hm,hd⟩ := h
  let F (x : Fin (n+1) → BitVec k) := {r : R // pattern G x r = b}
  have cardF (x) : Fintype.card (F x) = (2 ^ (k-1)) ^ n * table G b := by
    rw [Fintype.card_subtype]
    exact pattern_count hk (a2b G hk hc hp) x b
  let e (x) : F 0 ≃ F x := Fintype.equivOfCardEq ((cardF 0).trans (cardF x).symm)
  have : Nonempty (F 0) := Fintype.card_pos_iff.mp (by rw [cardF]; positivity)
  let Z (x) (r : F 0) := Y x (e x r).val
  have matchZ : Matches Z := by
    intro i x y hx r
    obtain ⟨s,hs⟩ := hm i x y hx (e x r).val
    have same : pattern G y s = b := by
      refine (same_pattern hc i hx ?_).trans (e x r).property
      intro j hj
      simpa only [hy,out] using congrFun (hs j hj) (Fin.last n)
    obtain ⟨t,ht⟩ := (e y).surjective ⟨s,same⟩
    exact ⟨t,fun l hl => by unfold Z; rw [ht]; exact hs l hl⟩
  have le := card Z matchZ (fun x r => hd x (e x r).val)
  rw [cardF,pairs_split,pow_add] at le
  exact Nat.le_of_mul_le_mul_left le (by positivity)

/-- Exact criterion for extension, tested only on the zero-input tail table.
At width zero there is a unique possible value in every cell. -/
theorem extends_iff
    (hc : Implements G (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) fun s => s)
    (hp : IsPINI G n) :
    Extends G ↔ ∀ b, 0 < table G b → (2 ^ (k-1)) ^ pairsBefore n ≤ table G b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ b hb => by simpa using (show 1 ≤ table G b from hb),fun _ => ?_⟩
    exact ⟨fun _ _ _ _ => 0,fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ r => ⟨r,fun _ _ => rfl⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨fun h => h.table_le hk hc hp,fun h => extends_of_multiplicity hc hp ?_⟩
  intro x r
  let u := tail G x r
  change _ ≤ multiplicity G x u
  have pos : 0 < multiplicity G x u :=
    Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  rw [a2b G hk hc hp] at pos ⊢
  exact h _ pos

end Masking.PINILimits.PrefixTape
