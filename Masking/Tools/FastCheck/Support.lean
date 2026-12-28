/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Tools.FastCheck.Histogram

/-!
# The least set of shares for simulation

Reset one share to a fixed value. This share is necessary exactly when the reset
changes the distribution for some input. Resetting all unnecessary shares shows
that the necessary shares suffice.
-/

@[expose] public section

namespace Masking.FastCheck

variable {ι V D R Ω A B : Type*} {n m a : ℕ}

/-- An array with a lookup function on the original index type. -/
structure Table (A B : Type*) where
  /-- The number of entries. -/
  size : ℕ
  /-- Assign one position to each index. -/
  index : A ≃ Fin size
  /-- The values in index order. -/
  entries : Vector B size

/-- Read the value at an index. -/
def Table.get (t : Table A B) (x : A) : B :=
  t.entries[(t.index x).val]

/-- Compute and store all entries in one pass. -/
def table (index : A ≃ Fin m) (f : A → B) : Table A B :=
  ⟨m, index, Vector.ofFn (fun i => f (index.symm i))⟩

/-- Looking up a stored entry gives the original function value. -/
@[simp] theorem table_get (index : A ≃ Fin m) (f : A → B) (x : A) :
    (table index f).get x = f x := by
  simp only [table, Table.get, Vector.getElem_ofFn, Fin.eta]
  exact congrArg f (index.symm_apply_apply x)

section Reset

variable [DecidableEq ι] [Inhabited V]

/-- Replace share `j` of input `i` by the default value. -/
def reset (x : ι → Fin n → V) (i : ι) (j : Fin n) : ι → Fin n → V :=
  fun k l => if k = i ∧ l = j then default else x k l

/-- For each share, store the pairs of distinct input indices related by a reset. -/
def edges (idx : ι ≃ Fin a) (e : (ι → Fin n → V) ≃ Fin m) :
    Table ι (Table (Fin n) (List (Fin m × Fin m))) :=
  table idx fun i => table (Equiv.refl _) fun j =>
    (List.finRange m).filterMap fun r =>
      let s := e (reset (e.symm r) i j)
      if r = s then none else some (r, s)

/-- Keep shares with a linked pair of entries that compare unequal. -/
def support [BEq D] (links : Table ι (Table (Fin n) (List (Fin m × Fin m))))
    (v : Vector D m) (i : ι) : Finset (Fin n) :=
  Finset.univ.filter fun j => ((links.get i).get j).any fun p =>
    v[p.1.val] != v[p.2.val]

private theorem mem_support [BEq D] [LawfulBEq D] (idx : ι ≃ Fin a)
    (e : (ι → Fin n → V) ≃ Fin m) (v : Vector D m) (i : ι) (j : Fin n) :
    j ∈ support (edges idx e) v i ↔
      ∃ x, v[(e x).val] ≠ v[(e (reset x i j)).val] := by
  rw [support, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  simp only [edges, table_get, true_and, List.any_eq_true, List.mem_filterMap,
    List.mem_finRange, bne_iff_ne]
  constructor
  · rintro ⟨p, ⟨r, he⟩, hv⟩
    split at he
    · contradiction
    · cases Option.some.inj he
      exact ⟨e.symm r, by simpa using hv⟩
  · rintro ⟨x, hx⟩
    have h : e x ≠ e (reset x i j) := by
      intro he
      exact hx (congrArg (fun r : Fin m => v[r.val]) he)
    exact ⟨(e x, e (reset x i j)), ⟨e x, by simp [h]⟩, hx⟩

private theorem reset_induction [Fintype ι] (f : (ι → Fin n → V) → D)
    (S : ι → Finset (Fin n))
    (h : ∀ i j, j ∉ S i → ∀ x, f x = f (reset x i j))
    (x y : ι → Fin n → V) (ha : AgreeOn S x y) : f x = f y := by
  suffices ∀ T : Finset (ι × Fin n), (∀ i j, (i, j) ∉ T → x i j = y i j) → f x = f y from
    this Finset.univ (by simp)
  intro T
  induction T using Finset.induction_on generalizing x y with
  | empty =>
    intro he
    exact congrArg f (funext fun i => funext fun j => he i j (by simp))
  | @insert p T _ ih =>
    obtain ⟨i, j⟩ := p
    intro he
    by_cases hj : j ∈ S i
    · refine ih x y ha fun k l hk => ?_
      by_cases hkl : (k, l) = (i, j)
      · cases Prod.mk.inj hkl with
        | intro h₁ h₂ => subst k l; exact ha i j hj
      · exact he k l (by simp [hkl, hk])
    · rw [h i j hj x, h i j hj y]
      apply ih
      · intro k l hl
        simp [reset, ha k l hl]
      · intro k l hk
        unfold reset
        split
        · rfl
        · rename_i hkl
          exact he k l (by simp [hkl, hk])

/-- A set simulates an observation exactly when it contains the computed support.
The array `v` may use any exact representation of the distributions. -/
theorem simulatable_iff_support [Fintype ι] [Fintype R] [DecidableEq Ω] [BEq D] [LawfulBEq D]
    (idx : ι ≃ Fin a) (e : (ι → Fin n → V) ≃ Fin m)
    (obs : (ι → Fin n → V) → R → Ω) (v : Vector D m)
    (hv : ∀ x y, v[(e x).val] = v[(e y).val] ↔ SameDist (obs x) (obs y))
    (S : ι → Finset (Fin n)) :
    Simulatable obs S ↔ ∀ i, support (edges idx e) v i ⊆ S i := by
  constructor
  · intro hs i j hj
    obtain ⟨x, hx⟩ := (mem_support idx e v i j).mp hj
    by_contra hn
    apply hx
    apply (hv _ _).mpr
    apply hs
    intro k l hl
    have h : ¬ (k = i ∧ l = j) := by rintro ⟨rfl, rfl⟩; exact hn hl
    simp [reset, h]
  · intro hs x y ha
    apply (hv _ _).mp
    refine reset_induction (fun z => v[(e z).val]) S ?_ x y ha
    intro i j hj z
    by_contra hz
    exact hj (hs i ((mem_support idx e v i j).mpr ⟨z, hz⟩))

end Reset

variable [Fintype R] [DecidableEq Ω]

/-- The shares of each input that every simulation of `obs` needs. -/
noncomputable def leastShares (obs : (ι → Fin n → V) → R → Ω) : ι → Finset (Fin n) := by
  classical
  exact fun i => Finset.univ.filter fun j => ∀ S, Simulatable obs S → j ∈ S i

/-- A family simulates the observation exactly when it contains all necessary shares.
The input shares range over the full product, so resetting any other share is valid. -/
theorem simulatable_iff_leastShares [Finite ι] (obs : (ι → Fin n → V) → R → Ω)
    (S : ι → Finset (Fin n)) :
    Simulatable obs S ↔ ∀ i, leastShares obs i ⊆ S i := by
  classical
  constructor
  · exact fun hs _ _ hj => (Finset.mem_filter.mp hj).2 S hs
  · intro h x y ha
    cases isEmpty_or_nonempty V with
    | inl hV =>
      rw [show x = y from funext fun i => funext fun j => isEmptyElim (x i j)]
    | inr hV =>
      let _ := Classical.inhabited_of_nonempty hV
      let _ := Fintype.ofFinite ι
      suffices count (obs x) = count (obs y) from fun v => by rw [this]
      refine reset_induction (fun z => count (obs z)) S ?_ x y ha
      intro i j hj z
      have hn : j ∉ leastShares obs i := fun hm => hj (h i hm)
      simp only [leastShares, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hn
      obtain ⟨T, ht, hT⟩ := hn
      apply funext
      apply SameDist.count_eq
      apply ht
      intro k l hl
      have hkl : ¬ (k = i ∧ l = j) := by rintro ⟨rfl, rfl⟩; exact hT hl
      simp [reset, hkl]

/-- The necessary shares suffice for simulation. -/
theorem simulatable_leastShares [Finite ι] (obs : (ι → Fin n → V) → R → Ω) :
    Simulatable obs (leastShares obs) :=
  (simulatable_iff_leastShares obs _).mpr fun _ => Finset.Subset.refl _

end Masking.FastCheck

namespace Masking

/-- The pointwise intersection of two simulation families still permits simulation. -/
theorem FastCheck.simulatable_inter {ι V R Ω : Type*} {n : ℕ} [Finite ι] [Fintype R] [DecidableEq Ω]
    {obs : (ι → Fin n → V) → R → Ω} {S T : ι → Finset (Fin n)}
    (hs : Simulatable obs S) (ht : Simulatable obs T) :
    Simulatable obs (fun i => S i ∩ T i) := by
  simp only [FastCheck.simulatable_iff_leastShares] at hs ht ⊢
  exact fun i => Finset.subset_inter (hs i) (ht i)

end Masking
