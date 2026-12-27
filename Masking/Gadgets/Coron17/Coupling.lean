/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.BCZSimulation

/-!
# The conversion of Coron (CHES 2017): matching of the random values

The proof of security compares two executions with different inputs. It matches the random values
of the two executions by a permutation. This file has the statements about the values only.
It does not use wires.

## The refresh before the compression

A branch of the recursion has the inputs `x₁, …, x_{m+2}` and the random values
`ρ₁, …, ρ_{m+1}`. It computes `c_i = x_i ⊕ ρ_i` for `i ≤ m` and one last share `c_{m+1}`.
The XOR of all the `c_i` is the XOR of all the `x_i`.
`Masking.Coron.solve_items` finds the inputs that a simulator needs for a set of observations.

## The refresh of the shares and a zero

The refresh of `x₁, …, x_n, 0` puts all the random values into the last share.
A permutation of the random values changes this refresh into the refresh of Bettale, Coron and
Zeitoun, which puts them into the first share. Thus `Masking.BCZ.couple` applies.
`Masking.Coron.solve_level` finds the inputs that a simulator needs for one level of the
recursion.
-/

@[expose] public section

namespace Masking.Coron

open BCZ

variable {k n m : ℕ}

private theorem xor_zero_word (a : BitVec k) : a ^^^ 0 = a := by simp

private theorem xorSum_const_zero (n : ℕ) : xorSum (fun _ : Fin n => (0 : BitVec k)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorSum_succ, ih]
    simp

private theorem xorSum_single (j : Fin n) (v : BitVec k) :
    xorSum (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [xorSum_succ]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.succ_ne_zero, ↓reduceIte, xorSum_const_zero]
      simp
    | succ j =>
      simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte, Fin.succ_inj, ih]
      simp

/-- Add a fixed vector to the random values. -/
def shift (δ : Words n k) : Equiv.Perm (Words n k) :=
  Function.Involutive.toPerm (fun ρ i => ρ i ^^^ δ i) (by
    intro ρ
    funext i
    simp [BitVec.xor_assoc])

/-- The value of `shift` at one index. -/
theorem shift_apply (δ ρ : Words n k) (i : Fin n) : shift δ ρ i = ρ i ^^^ δ i := rfl

/-- The XOR of the random values after `shift`. -/
theorem xorSum_shift (δ ρ : Words n k) : xorSum (shift δ ρ) = xorSum ρ ^^^ xorSum δ :=
  xorSum_xor ρ δ

/-! ### The refresh before the compression -/

/-- The last share after the refresh and the compression. -/
def lastShare (x : Words (m + 2) k) (ρ : Words (m + 1) k) : BitVec k :=
  (x (Fin.last m).castSucc ^^^ ρ (Fin.last m)) ^^^ (x (Fin.last (m + 1)) ^^^ xorSum ρ)

/-- The shares after the refresh and the compression. -/
def compressed (x : Words (m + 2) k) (ρ : Words (m + 1) k) : Words (m + 1) k :=
  Fin.snoc (α := fun _ => BitVec k)
    (fun i : Fin m => x i.castSucc.castSucc ^^^ ρ i.castSucc) (lastShare x ρ)

/-- A share before the last share is a refreshed input. -/
theorem compressed_castSucc (x : Words (m + 2) k) (ρ : Words (m + 1) k) (i : Fin m) :
    compressed x ρ i.castSucc = x i.castSucc.castSucc ^^^ ρ i.castSucc :=
  Fin.snoc_castSucc (α := fun _ => BitVec k) _ _ _

/-- The last share after the compression. -/
theorem compressed_last (x : Words (m + 2) k) (ρ : Words (m + 1) k) :
    compressed x ρ (Fin.last m) = lastShare x ρ :=
  Fin.snoc_last (α := fun _ => BitVec k) _ _

/-- An observation in the refresh and the compression of a branch. -/
inductive Item (m : ℕ)
  /-- A value that depends on the random values only. -/
  | mask
  /-- A value that depends on the last input and the random values. -/
  | acc
  /-- A value that depends on the second to last input and the random values. -/
  | pen
  /-- The refreshed share at the index `i`. -/
  | ref (i : Fin m)
  /-- The last share after the compression. -/
  | last
  deriving DecidableEq

/-- The two executions agree on the observation. -/
def Item.Holds (a b : Words (m + 2) k) (ρ σ : Words (m + 1) k) : Item m → Prop
  | mask => ρ = σ
  | acc => a (Fin.last (m + 1)) = b (Fin.last (m + 1)) ∧ ρ = σ
  | pen => a (Fin.last m).castSucc = b (Fin.last m).castSucc ∧ ρ = σ
  | ref i => compressed a ρ i.castSucc = compressed b σ i.castSucc
  | last => compressed a ρ (Fin.last m) = compressed b σ (Fin.last m)

/-- The observation of one share after the compression. -/
def itemOf (i : Fin (m + 1)) : Item m :=
  if h : i.val < m then .ref ⟨i.val, h⟩ else .last

/-- Agreement on the observation `itemOf i` is agreement on share `i`. -/
theorem itemOf_holds {a b : Words (m + 2) k} {ρ σ : Words (m + 1) k} {i : Fin (m + 1)}
    (h : (itemOf i).Holds a b ρ σ) : compressed a ρ i = compressed b σ i := by
  unfold itemOf at h
  split at h
  · exact h
  · have e : i = Fin.last m := Fin.ext (by simp; omega)
    subst i
    exact h

/-- Match all the shares but one. With equal secrets, match all the shares. -/
private theorem match_refresh (a b : Words (m + 2) k) (j : Fin m) :
    ∃ d : Equiv.Perm (Words (m + 1) k), ∀ ρ,
      (∀ i : Fin m, (i ≠ j ∨ xorSum a = xorSum b) →
        compressed a ρ i.castSucc = compressed b (d ρ) i.castSucc) ∧
      compressed a ρ (Fin.last m) = compressed b (d ρ) (Fin.last m) := by
  let z : Words (m + 2) k := fun i => a i ^^^ b i
  let v := xorSum z
  let δ₀ : Fin m → BitVec k := fun i => z i.castSucc.castSucc ^^^ (if i = j then v else 0)
  let δ : Words (m + 1) k := Fin.snoc (α := fun _ => BitVec k) δ₀ 0
  have hδ (i : Fin m) : δ i.castSucc = δ₀ i := Fin.snoc_castSucc (α := fun _ => BitVec k) _ _ _
  have hδ' : δ (Fin.last m) = 0 := Fin.snoc_last (α := fun _ => BitVec k) _ _
  have hv : v = xorSum a ^^^ xorSum b := xorSum_xor a b
  have total : xorSum δ = z (Fin.last m).castSucc ^^^ z (Fin.last (m + 1)) := by
    have e : xorSum δ = xorSum (fun i : Fin m => z i.castSucc.castSucc) ^^^ v := by
      rw [xorSum_castSucc, hδ']
      simp only [hδ, δ₀]
      rw [xorSum_xor, xorSum_single]
      simp
    have e' : v = xorSum (fun i : Fin m => z i.castSucc.castSucc) ^^^
        z (Fin.last m).castSucc ^^^ z (Fin.last (m + 1)) := by
      unfold v
      rw [xorSum_castSucc, xorSum_castSucc]
    rw [e, e', BitVec.xor_assoc (xorSum _), ← BitVec.xor_assoc (xorSum _)]
    simp
  refine ⟨shift δ, fun ρ => ⟨fun i hi => ?_, ?_⟩⟩
  · rw [compressed_castSucc, compressed_castSucc, shift_apply, hδ]
    have hz : (if i = j then v else 0) = 0 := by
      rcases hi with hi | hi
      · simp [hi]
      · simp [hv, hi]
    simp only [δ₀, hz, z]
    have h (a b r : BitVec k) : b ^^^ (r ^^^ (a ^^^ b ^^^ 0)) = a ^^^ r := by
      calc
        _ = a ^^^ r ^^^ (b ^^^ b) := by simp only [xor_zero_word]; ac_rfl
        _ = _ := by simp
    exact (h _ _ _).symm
  · rw [compressed_last, compressed_last]
    unfold lastShare
    rw [shift_apply, hδ', xorSum_shift, total]
    have h (a b c d r s : BitVec k) :
        (b ^^^ (r ^^^ 0)) ^^^ (d ^^^ (s ^^^ (a ^^^ b ^^^ (c ^^^ d)))) =
          (a ^^^ r) ^^^ (c ^^^ s) := by
      calc
        _ = (a ^^^ r) ^^^ (c ^^^ s) ^^^ ((b ^^^ b) ^^^ (d ^^^ d)) := by
          simp only [xor_zero_word]
          ac_rfl
        _ = _ := by simp
    exact (h _ _ _ _ _ _).symm

/-- With equal secrets, match all the shares after the compression. -/
theorem solve_all (hm : 0 < m) (a b : Words (m + 2) k) (h : xorSum a = xorSum b) :
    ∃ d : Equiv.Perm (Words (m + 1) k), ∀ ρ, compressed a ρ = compressed b (d ρ) := by
  obtain ⟨d, hd⟩ := match_refresh a b ⟨0, hm⟩
  refine ⟨d, fun ρ => funext fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => exact (hd ρ).2
  | cast i => exact (hd ρ).1 i (Or.inr h)

/-- The input that an observation needs when the random values are equal. -/
private def Item.index : Item m → Fin (m + 2)
  | mask => 0
  | acc => Fin.last (m + 1)
  | pen => (Fin.last m).castSucc
  | ref i => i.castSucc.castSucc
  | last => 0

private theorem Item.holds_refl {a b : Words (m + 2) k} (ρ : Words (m + 1) k) (e : Item m)
    (he : e ≠ last) (h : e = mask ∨ a e.index = b e.index) : e.Holds a b ρ ρ := by
  cases e with
  | mask => exact rfl
  | acc => exact ⟨h.resolve_left (by simp), rfl⟩
  | pen => exact ⟨h.resolve_left (by simp), rfl⟩
  | ref i =>
    change compressed a ρ i.castSucc = compressed b ρ i.castSucc
    rw [compressed_castSucc, compressed_castSucc]
    exact congrArg (· ^^^ ρ i.castSucc) (h.resolve_left (by simp))
  | last => exact (he rfl).elim

/-- Find the request for a set of observations in a branch. -/
theorem solve_items {p o : ℕ} (hm : 0 < m) (E : Finset (Item m)) (hE : E.card ≤ p)
    (h : p + o ≤ m + 1) : ∃ q : Request (m + 2), Budget (m + 1) p o q ∧
      ∀ a b : Words (m + 2) k, Match q a b → ∃ d : Equiv.Perm (Words (m + 1) k),
        ∀ ρ, ∀ e ∈ E, e.Holds a b ρ (d ρ) := by
  have budget (S : Finset (Fin (m + 2))) (hS : S.card ≤ E.card) :
      Budget (m + 1) p o (some S) := by
    simp only [Budget]
    split <;> omega
  by_cases hl : Item.last ∈ E
  · by_cases hf : ∃ f ∈ E, f ≠ .last ∧ ∀ i, f ≠ .ref i
    · obtain ⟨f, hf, hne, hr⟩ := hf
      let g (e : Item m) : Fin (m + 2) :=
        if e = .last then (Fin.last m).castSucc else if e = f then Fin.last (m + 1) else e.index
      refine ⟨some (E.image g), budget _ Finset.card_image_le,
        fun a b hab => ⟨Equiv.refl _, fun ρ e he => ?_⟩⟩
      have get (e : Item m) (he : e ∈ E) : a (g e) = b (g e) :=
        hab _ (Finset.mem_image_of_mem g he)
      have h₁ : a (Fin.last m).castSucc = b (Fin.last m).castSucc := by
        simpa [g] using get .last hl
      have h₂ : a (Fin.last (m + 1)) = b (Fin.last (m + 1)) := by
        simpa [g, hne] using get f hf
      by_cases hel : e = .last
      · subst e
        change compressed a ρ _ = compressed b ρ _
        rw [compressed_last, compressed_last, lastShare, lastShare, h₁, h₂]
      · refine e.holds_refl ρ hel ?_
        by_cases hef : e = f
        · subst e
          cases f with
          | mask => exact Or.inl rfl
          | acc => exact Or.inr h₂
          | pen => exact Or.inr h₁
          | ref i => exact (hr i rfl).elim
          | last => exact (hne rfl).elim
        · exact Or.inr (by simpa [g, hel, hef] using get e he)
    · have refs (e : Item m) (he : e ∈ E) : e = .last ∨ ∃ i, e = .ref i := by
        by_contra hc
        push Not at hc
        exact hf ⟨e, he, hc.1, hc.2⟩
      by_cases hj : ∃ j : Fin m, Item.ref j ∉ E
      · obtain ⟨j, hj⟩ := hj
        refine ⟨some ∅, budget _ (by simp), fun a b _ => ?_⟩
        obtain ⟨d, hd⟩ := match_refresh a b j
        refine ⟨d, fun ρ e he => ?_⟩
        rcases refs e he with rfl | ⟨i, rfl⟩
        · exact (hd ρ).2
        · exact (hd ρ).1 i (Or.inl fun e => hj (e ▸ he))
      · push Not at hj
        have hc : m + 1 ≤ E.card := by
          have hs : insert Item.last (Finset.univ.image (Item.ref (m := m))) ⊆ E := by
            intro e he
            rcases Finset.mem_insert.mp he with rfl | he
            · exact hl
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
              exact hj i
          have hc := Finset.card_le_card hs
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
            (fun i j h => by simpa using h), Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        refine ⟨none, show p + o = m + 1 by omega, fun a b hab => ?_⟩
        obtain ⟨d, hd⟩ := solve_all hm a b hab
        refine ⟨d, fun ρ e he => ?_⟩
        rcases refs e he with rfl | ⟨i, rfl⟩
        · exact congrFun (hd ρ) _
        · exact congrFun (hd ρ) _
  · refine ⟨some (E.image Item.index), budget _ Finset.card_image_le,
      fun a b hab => ⟨Equiv.refl _, fun ρ e he => ?_⟩⟩
    exact e.holds_refl ρ (fun h => hl (h ▸ he)) (Or.inr (hab _ (Finset.mem_image_of_mem _ he)))

/-! ### The refresh of the shares and a zero -/

/-- The shares and one more share with the value zero. -/
def padZero (x : Words n k) : Words (n + 1) k := Fin.snoc (α := fun _ => BitVec k) x 0

/-- The old shares stay. -/
theorem padZero_castSucc (x : Words n k) (i : Fin n) : padZero x i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => BitVec k) _ _ _

/-- The new share is zero. -/
theorem padZero_last (x : Words n k) : padZero x (Fin.last n) = 0 :=
  Fin.snoc_last (α := fun _ => BitVec k) _ _

/-- The new share does not change the secret. -/
theorem xorSum_padZero (x : Words n k) : xorSum (padZero x) = xorSum x := by
  rw [xorSum_castSucc, padZero_last]
  simp [padZero_castSucc]

/-- The random values of the refresh of Bettale, Coron and Zeitoun with the same result. -/
def turnFn (ρ : Words (n + 1) k) : Words (n + 1) k :=
  Fin.snoc (α := fun _ => BitVec k) (fun i : Fin n => ρ i.succ) (xorSum ρ)

/-- The values of `turnFn` before the last index. -/
theorem turnFn_castSucc (ρ : Words (n + 1) k) (i : Fin n) : turnFn ρ i.castSucc = ρ i.succ :=
  Fin.snoc_castSucc (α := fun _ => BitVec k) _ _ _

/-- The value of `turnFn` at the last index. -/
theorem turnFn_last (ρ : Words (n + 1) k) : turnFn ρ (Fin.last n) = xorSum ρ :=
  Fin.snoc_last (α := fun _ => BitVec k) _ _

/-- The XOR of the values of `turnFn` is the first random value. -/
theorem xorSum_turnFn (ρ : Words (n + 1) k) : xorSum (turnFn ρ) = ρ 0 := by
  rw [xorSum_castSucc, turnFn_last]
  simp only [turnFn_castSucc]
  rw [xorSum_succ, BitVec.xor_comm (ρ 0), ← BitVec.xor_assoc]
  simp

/-- The result of `turnFn` gives all the random values. -/
theorem turnFn_injective : Function.Injective (turnFn (n := n) (k := k)) := by
  intro ρ σ h
  funext i
  cases i using Fin.cases with
  | zero => rw [← xorSum_turnFn ρ, ← xorSum_turnFn σ, h]
  | succ i => rw [← turnFn_castSucc ρ, ← turnFn_castSucc σ, h]

/-- The function `turnFn` as a permutation of the random values. -/
noncomputable def turn : Equiv.Perm (Words (n + 1) k) :=
  Equiv.ofBijective turnFn ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨turnFn_injective, rfl⟩)

/-- The permutation `turn` is the function `turnFn`. -/
theorem turn_apply (ρ : Words (n + 1) k) : turn ρ = turnFn ρ := rfl

private theorem right_at {x y : Words (n + 1) k} {r s : Words n k} (i : Fin n)
    (ha : pivot x r = pivot y s) (hb : rest x r i = rest y s i) :
    right x r i = right y s i := by simp only [right, ha, hb]

/-- Find the inputs that a simulator needs for one level of the recursion with `n + 1` shares.
The set `L` has the observations that depend on the random values only. The set `T` has the
observations of one share together with the first share. The requests `A` and `B` come from the
two branches. -/
theorem solve_level {p o a b u v e : ℕ} (k : ℕ) (L : Finset ℕ) (T : Finset (Fin (n + 1)))
    (A B : Request (n + 1)) (hn : 1 ≤ n) (hp : p + o ≤ n)
    (hpart : L.card + T.card + a + b + e ≤ p)
    (hu : u ≤ o + e) (hv : v ≤ o + e) (huv : u + v ≤ o + e + (n - 1))
    (ha : a + u ≤ n → Budget n a u A) (hb : b + v ≤ n → Budget n b v B) :
    ∃ S : Finset (Fin (n + 1)), S.card ≤ p ∧ ∀ x y : Words (n + 1) k, (∀ i ∈ S, x i = y i) →
      ∃ d : Equiv.Perm (Words (n + 1) k), ∀ ρ, (L.Nonempty → ρ = d ρ) ∧
        TailMatch T (padZero x) (padZero y) (turn ρ) (turn (d ρ)) ∧
        Match A (rest (padZero x) (turn ρ)) (rest (padZero y) (turn (d ρ))) ∧
        Match B (BCZ.right (padZero x) (turn ρ)) (BCZ.right (padZero y) (turn (d ρ))) := by
  by_cases hl : L.card = 0
  · obtain ⟨q, hq, sol⟩ := couple (p := p) (o := o) (m := e) k ∅ (fun _ => 0) T A B
      (show 2 ≤ n + 1 by omega) (by omega) (by simp only [Finset.card_empty]; omega) hu hv
      (by omega) ha hb
    cases q with
    | none =>
      simp only [Budget] at hq
      omega
    | some S =>
      have hS : S.card ≤ p := by
        simp only [Budget] at hq
        split at hq <;> omega
      refine ⟨Finset.univ.filter fun i => i.castSucc ∈ S, ?_, fun x y hxy => ?_⟩
      · refine le_trans ?_ hS
        rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective (n + 1))]
        refine Finset.card_le_card fun i hi => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hj).2
      · obtain ⟨d, hd⟩ := sol (padZero x) (padZero y) (by
          intro i hi
          cases i using Fin.lastCases with
          | last => rw [padZero_last, padZero_last]
          | cast i =>
            rw [padZero_castSucc, padZero_castSucc]
            exact hxy i (by simp [hi]))
        refine ⟨turn.trans (d.trans turn.symm), fun ρ => ?_⟩
        have e : turn ((turn.trans (d.trans turn.symm)) ρ) = d (turn ρ) :=
          turn.apply_symm_apply _
        rw [e]
        exact ⟨fun h => absurd (Finset.card_pos.mpr h) (by omega),
          (hd (turn ρ)).tail, (hd (turn ρ)).left, (hd (turn ρ)).right⟩
  · have ha := ha (by omega)
    have hb := hb (by omega)
    cases A with
    | none =>
      simp only [Budget] at ha
      omega
    | some A =>
      cases B with
      | none =>
        simp only [Budget] at hb
        omega
      | some B =>
        simp only [Budget] at ha hb
        rw [ite_eq_left (by omega)] at ha hb
        let U := insert (0 : Fin (n + 2)) ((T ∪ A ∪ B).image Fin.succ)
        have hU : U.card ≤ p := by
          have h₁ := Finset.card_insert_le (0 : Fin (n + 2)) ((T ∪ A ∪ B).image Fin.succ)
          have h₂ := Finset.card_image_le (s := T ∪ A ∪ B) (f := Fin.succ)
          have h₃ := Finset.card_union_le (T ∪ A) B
          have h₄ := Finset.card_union_le T A
          have h₅ : U.card ≤ ((T ∪ A ∪ B).image Fin.succ).card + 1 := h₁
          omega
        refine ⟨Finset.univ.filter fun i => i.castSucc ∈ U, ?_, fun x y hxy =>
          ⟨Equiv.refl _, fun ρ => ?_⟩⟩
        · refine le_trans ?_ hU
          rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective (n + 1))]
          refine Finset.card_le_card fun i hi => ?_
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
          exact (Finset.mem_filter.mp hj).2
        · have get (i : Fin (n + 2)) (hi : i ∈ U) : padZero x i = padZero y i := by
            cases i using Fin.lastCases with
            | last => rw [padZero_last, padZero_last]
            | cast i =>
              rw [padZero_castSucc, padZero_castSucc]
              exact hxy i (by simp [hi])
          have h₀ : pivot (padZero x) (turn ρ) = pivot (padZero y) (turn ρ) := by
            rw [pivot_eq, pivot_eq, get 0 (by simp [U])]
          have h₁ (i : Fin (n + 1)) (hi : i ∈ T ∪ A ∪ B) :
              rest (padZero x) (turn ρ) i = rest (padZero y) (turn ρ) i := by
            simp only [rest, get i.succ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))]
          refine ⟨fun _ => rfl, fun i hi => ⟨h₀, h₁ i (by simp [hi])⟩, fun i hi =>
            h₁ i (by simp [hi]), fun i hi => right_at i h₀ (h₁ i (by simp [hi]))⟩

end Masking.Coron
