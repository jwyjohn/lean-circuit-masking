/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Tactic.Cases

/-!
# The simulation argument for HPC2 with `n` shares

This file contains the combinatorial part of the proof that the gadget HPC2 with `n` shares is
glitch-robust PINI. It does not use a circuit. The file `Masking.Robust.HPC2` contains the circuit
and the theorems on its security.

The inputs are the shares `a i`, `b i` for `i < n`, and one random bit `ρ {i, j}` for each
unordered pair of different indices.

## The labels

Each glitch-extended probe of the gadget observes a function of one of these two items:

* `out i`: the bits `a i`, `b i`, and `ρ {i, j} ⊕ a i ∧ b j` for each `j ≠ i`.
* `cross i j t`: the bits `a i`, `b i`, and `ρ {i, j}` (for `t = false`) or `ρ {i, j} ⊕ b j` (for
  `t = true`).

## The argument

Let `L` be the labels of the internal probes, and let `A` be the set of the output indices.
The theorem `exists_shift` gives a set `B` with at most one index for each label in `L`.
For two inputs that agree on the indices in `A ∪ B`, there is a shift of the random bits that
keeps all observed bits.

Each label `out i` gives the index `i` to `B`. For the labels `cross` on one pair `{i, j}`:

* If there are two or more labels, two of them give the two indices `i` and `j`.
* If there is one label `cross i j t`, it gives `i`. But if `i` is an output index or the index of a
  label `out i`, it gives `j`.

After this, a pair `{i, j}` with an index outside `A ∪ B` has at most one condition on the shift of
its random bit. If both indices are in `A ∪ B`, the shift `0` obeys all conditions.

This argument is a derivation of this project. It is not from a source.

## Main statements

* `Masking.HPC2.pairId_lt`, `Masking.HPC2.exists_pair`, `Masking.HPC2.pairId_inj`: the numbers of
  the unordered pairs.
* `Masking.HPC2.exists_shift`: the simulation argument.
-/

@[expose] public section

namespace Masking.HPC2

/-! ### The numbers of the unordered pairs -/

/-- The number of the unordered pair `{i, j}`. For `i < j` this number is `j (j - 1) / 2 + i`. -/
def pairId (i j : ℕ) : ℕ := max i j * (max i j - 1) / 2 + min i j

/-- The number of a pair does not depend on the order of the two indices. -/
theorem pairId_comm (i j : ℕ) : pairId i j = pairId j i := by
  rw [pairId, pairId, max_comm, min_comm]

/-- The number of the pair `{i, j}` for `i < j`. -/
theorem pairId_of_lt {i j : ℕ} (h : i < j) : pairId i j = j * (j - 1) / 2 + i := by
  rw [pairId, max_eq_right h.le, min_eq_left h.le]

private theorem tri_succ (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n :=
  Nat.triangle_succ n

private theorem tri_mono {m n : ℕ} (h : m ≤ n) : m * (m - 1) / 2 ≤ n * (n - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

private theorem tri_add_lt {i j n : ℕ} (hi : i < j) (hj : j < n) :
    j * (j - 1) / 2 + i < n * (n - 1) / 2 := by
  have h := tri_mono (show j + 1 ≤ n from hj)
  rw [tri_succ] at h
  omega

/-- The numbers of the pairs with indices below `n` are below `n (n - 1) / 2`. -/
theorem pairId_lt {i j n : ℕ} (hi : i < n) (hj : j < n) (h : i ≠ j) :
    pairId i j < n * (n - 1) / 2 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [pairId_of_lt h]
    exact tri_add_lt h hj
  · rw [pairId_comm, pairId_of_lt h]
    exact tri_add_lt h hi

/-- Each number below `n (n - 1) / 2` is the number of a pair. -/
theorem exists_pair {n p : ℕ} (h : p < n * (n - 1) / 2) :
    ∃ i j, i < j ∧ j < n ∧ pairId i j = p := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [tri_succ] at h
    by_cases hp : p < n * (n - 1) / 2
    · obtain ⟨i, j, hij, hj, e⟩ := ih hp
      exact ⟨i, j, hij, by omega, e⟩
    · refine ⟨p - n * (n - 1) / 2, n, by omega, by omega, ?_⟩
      rw [pairId_of_lt (by omega)]
      omega

private theorem pairId_inj_lt {i j i' j' : ℕ} (h : i < j) (h' : i' < j')
    (e : pairId i j = pairId i' j') : i = i' ∧ j = j' := by
  rw [pairId_of_lt h, pairId_of_lt h'] at e
  rcases Nat.lt_trichotomy j j' with hj | rfl | hj
  · have := tri_add_lt h hj
    omega
  · omega
  · have := tri_add_lt h' hj
    omega

/-- Two pairs with the same number are equal, as unordered pairs. -/
theorem pairId_inj {i j i' j' : ℕ} (h : i ≠ j) (h' : i' ≠ j') (e : pairId i j = pairId i' j') :
    (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  rcases Nat.lt_or_gt_of_ne h with h | h <;> rcases Nat.lt_or_gt_of_ne h' with h' | h'
  · exact .inl (pairId_inj_lt h h' e)
  · exact .inr (pairId_inj_lt h h' (e.trans (pairId_comm _ _)))
  · have := pairId_inj_lt h h' ((pairId_comm _ _).trans e)
    exact .inr ⟨this.2, this.1⟩
  · have := pairId_inj_lt h h' ((pairId_comm _ _).trans (e.trans (pairId_comm _ _)))
    exact .inl ⟨this.2, this.1⟩

/-! ### The labels -/

/-- The kinds of glitch-extended probes. See the module documentation. -/
inductive Label (n : ℕ) where
  /-- The bits `a i`, `b i`, and `ρ {i, j} ⊕ a i ∧ b j` for each `j ≠ i`. -/
  | out (i : Fin n)
  /-- The bits `a i`, `b i`, and `ρ {i, j} ⊕ t ∧ b j`. -/
  | cross (i j : Fin n) (h : i ≠ j) (t : Bool)
  deriving DecidableEq

variable {n : ℕ}

/-- The conditions on a shift `δ` of the random bits, for one label. The inputs change from `a`,
`b` to `a'`, `b'`, and the random bit with the number `p` changes by `δ p`. -/
def Label.Keeps (a b a' b' : Fin n → Bool) (δ : ℕ → Bool) : Label n → Prop
  | .out i => a i = a' i ∧ b i = b' i ∧
      ∀ j, i ≠ j → δ (pairId i j) = (a i && (b j ^^ b' j))
  | .cross i j _ t => a i = a' i ∧ b i = b' i ∧ δ (pairId i j) = (t && (b j ^^ b' j))

/-- The unordered pair of a label `cross`. -/
def Label.pair : Label n → Option (Sym2 (Fin n))
  | .out _ => none
  | .cross i j _ _ => some s(i, j)

/-! ### The simulation argument -/

section Shift

variable (L : Finset (Label n)) (A : Finset (Fin n))

/-- The indices whose output-like bits are observed. -/
private def Obs (i : Fin n) : Prop := i ∈ A ∨ Label.out i ∈ L

open scoped Classical in
/-- One label for each pair that has a label in `L`. -/
private noncomputable def rep (s : Option (Sym2 (Fin n))) (d : Label n) : Label n :=
  if h : ∃ e ∈ L, e.pair = s then h.choose else d

private theorem rep_spec {e : Label n} (he : e ∈ L) (d : Label n) :
    rep L e.pair d ∈ L ∧ (rep L e.pair d).pair = e.pair := by
  have h : ∃ e' ∈ L, e'.pair = e.pair := ⟨e, he, rfl⟩
  rw [rep, dite_eq_left h]
  exact h.choose_spec

private theorem rep_default {e : Label n} (he : e ∈ L) (d d' : Label n) :
    rep L e.pair d = rep L e.pair d' := by
  have h : ∃ e' ∈ L, e'.pair = e.pair := ⟨e, he, rfl⟩
  rw [rep, rep, dite_eq_left h, dite_eq_left h]

open scoped Classical in
/-- The index for a label that is the only label of its pair. -/
private noncomputable def main : Label n → Fin n
  | .out i => i
  | .cross i j _ _ => if Obs L A i then j else i

open scoped Classical in
/-- The index that a label gives to the set `B`. -/
private noncomputable def give (e : Label n) : Fin n :=
  if rep L e.pair e = e then main L A e else
    match e with
    | .out i => i
    | .cross i j _ _ => if main L A (rep L (some s(i, j)) e) = i then j else i

/-- The index set of the simulation. -/
private noncomputable def index : Finset (Fin n) := L.image (give L A)

private theorem main_mem {i j : Fin n} {e : Label n} (h : e.pair = some s(i, j)) :
    main L A e = i ∨ main L A e = j := by
  cases e with
  | out k => exact absurd h (by simp [Label.pair])
  | cross k l hk t =>
    rcases Sym2.eq_iff.mp (Option.some.inj h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [main] <;> split <;> simp

/-- For each label `cross i j t` in `L`: the index `i` is in `A ∪ B`. If the index `j` is not in
`A ∪ B`, this label is the only label of its pair, and no output-like bits of `i` and `j` are
observed. -/
private theorem cross_index {i j : Fin n} {h : i ≠ j} {t : Bool} (he : Label.cross i j h t ∈ L) :
    (i ∈ A ∪ index L A ∧ j ∈ A ∪ index L A) ∨
      (i ∈ A ∪ index L A ∧ ¬ Obs L A i ∧ ¬ Obs L A j ∧
        ∀ e ∈ L, e.pair = some s(i, j) → e = Label.cross i j h t) := by
  classical
  have give_mem {e : Label n} (he : e ∈ L) : give L A e ∈ A ∪ index L A :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have obs_mem {k : Fin n} (hk : Obs L A k) : k ∈ A ∪ index L A := by
    rcases hk with hk | hk
    · exact Finset.mem_union_left _ hk
    · have hg : give L A (.out k) = k := by
        simp only [give, main]
        split <;> rfl
      have := give_mem hk
      rwa [hg] at this
  let e := Label.cross i j h t
  let e₀ := rep L (some s(i, j)) e
  have h₀ : e₀ ∈ L ∧ e₀.pair = some s(i, j) := rep_spec L he e
  have g₀ : give L A e₀ = main L A e₀ := by
    have : rep L e₀.pair e₀ = e₀ := by
      rw [h₀.2]
      exact rep_default L he e₀ e
    unfold give
    exact ite_eq_left this
  by_cases hu : ∃ e₁ ∈ L, e₁.pair = some s(i, j) ∧ e₁ ≠ e₀
  · -- Two different labels give the two indices of the pair.
    left
    obtain ⟨e₁, h₁, hp, hne⟩ := hu
    have hr : rep L (some s(i, j)) e₁ = e₀ := rep_default L he e₁ e
    have g₁ : (main L A e₀ = i → give L A e₁ = j) ∧ (main L A e₀ = j → give L A e₁ = i) := by
      cases e₁ with
      | out k => exact absurd hp (by simp [Label.pair])
      | cross k l hk t' =>
        have hp' : s(k, l) = s(i, j) := Option.some.inj hp
        have hn : ¬ rep L (Label.cross k l hk t').pair (.cross k l hk t') = .cross k l hk t' := by
          rw [hp, hr]
          exact fun h => hne h.symm
        rw [give, ite_eq_right hn]
        simp only [hp', hr]
        rcases Sym2.eq_iff.mp hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right fun h' => hk (h'.symm.trans h)⟩
        · exact ⟨fun h => ite_eq_right fun h' => hk (h'.symm.trans h), fun h => ite_eq_left h⟩
    have m₀ := give_mem h₀.1
    have m₁ := give_mem h₁
    rw [g₀] at m₀
    rcases main_mem L A h₀.2 with hm | hm
    · rw [hm] at m₀
      rw [g₁.1 hm] at m₁
      exact ⟨m₀, m₁⟩
    · rw [hm] at m₀
      rw [g₁.2 hm] at m₁
      exact ⟨m₁, m₀⟩
  · -- The label is the only label of its pair.
    have uniq (e₁ : Label n) (h₁ : e₁ ∈ L) (hp : e₁.pair = some s(i, j)) : e₁ = e₀ := by
      by_contra hne
      exact hu ⟨e₁, h₁, hp, hne⟩
    have ee : e = e₀ := uniq e he rfl
    have m₀ := give_mem h₀.1
    rw [g₀, ← ee] at m₀
    by_cases hi : Obs L A i
    · left
      simp only [e, main, ite_eq_left hi] at m₀
      exact ⟨obs_mem hi, m₀⟩
    · simp only [e, main, ite_eq_right hi] at m₀
      by_cases hj : Obs L A j
      · exact .inl ⟨m₀, obs_mem hj⟩
      · exact .inr ⟨m₀, hi, hj, fun e₁ h₁ hp => (uniq e₁ h₁ hp).trans ee.symm⟩

/-- The simulation argument. There is a set `B` with at most one index for each label in `L`. For
two inputs that agree on the indices in `A ∪ B`, one shift of the random bits keeps the observed
bits of all labels in `L` and of the labels `out i` for `i ∈ A`. -/
theorem exists_shift : ∃ B : Finset (Fin n), B.card ≤ L.card ∧
    ∀ a b a' b' : Fin n → Bool, (∀ i ∈ A ∪ B, a i = a' i ∧ b i = b' i) →
      ∃ δ : ℕ → Bool, (∀ e ∈ L, e.Keeps a b a' b' δ) ∧
        ∀ i ∈ A, (Label.out i).Keeps a b a' b' δ := by
  classical
  refine ⟨index L A, Finset.card_image_le, fun a b a' b' hK => ?_⟩
  have obs_mem {k : Fin n} (hk : Obs L A k) : k ∈ A ∪ index L A := by
    rcases hk with hk | hk
    · exact Finset.mem_union_left _ hk
    · have hg : give L A (.out k) = k := by
        simp only [give, main]
        split <;> rfl
      have := Finset.mem_image_of_mem (give L A) hk
      rw [hg] at this
      exact Finset.mem_union_right _ this
  -- The conditions on the shift `d` of the random bit for the pair `{i, j}`.
  let Ok (i j : Fin n) (d : Bool) : Prop :=
    (∀ h t, Label.cross i j h t ∈ L → d = (t && (b j ^^ b' j))) ∧
      (Obs L A i → d = (a i && (b j ^^ b' j)))
  have one (i j : Fin n) (hij : i ≠ j) : ∃ d, Ok i j d ∧ Ok j i d := by
    by_cases hb : i ∈ A ∪ index L A ∧ j ∈ A ∪ index L A
    · refine ⟨false, ?_⟩
      simp [Ok, (hK i hb.1).2, (hK j hb.2).2]
    by_cases hc : (∃ h t, Label.cross i j h t ∈ L) ∨ ∃ h t, Label.cross j i h t ∈ L
    · -- One label, and no output-like bits.
      rcases hc with ⟨h, t, he⟩ | ⟨h, t, he⟩
      · obtain ⟨_, hi, hj, hu⟩ := (cross_index L A he).resolve_left hb
        refine ⟨t && (b j ^^ b' j), ⟨fun h' t' he' => ?_, fun h => absurd h hi⟩,
          ⟨fun h' t' he' => ?_, fun h => absurd h hj⟩⟩
        · have := hu _ he' rfl
          simp only [Label.cross.injEq, true_and] at this
          rw [this]
        · have := hu _ he' (congrArg some Sym2.eq_swap)
          simp only [Label.cross.injEq] at this
          exact absurd this.1.symm hij
      · obtain ⟨_, hj, hi, hu⟩ := (cross_index L A he).resolve_left fun h => hb h.symm
        refine ⟨t && (b i ^^ b' i), ⟨fun h' t' he' => ?_, fun h => absurd h hi⟩,
          ⟨fun h' t' he' => ?_, fun h => absurd h hj⟩⟩
        · have := hu _ he' (congrArg some Sym2.eq_swap)
          simp only [Label.cross.injEq] at this
          exact absurd this.1 hij
        · have := hu _ he' rfl
          simp only [Label.cross.injEq, true_and] at this
          rw [this]
    · -- No label for this pair.
      rw [not_or] at hc
      have c₁ (h t) (he : Label.cross i j h t ∈ L) (d : Bool) : d = (t && (b j ^^ b' j)) :=
        absurd ⟨h, t, he⟩ hc.1
      have c₂ (h t) (he : Label.cross j i h t ∈ L) (d : Bool) : d = (t && (b i ^^ b' i)) :=
        absurd ⟨h, t, he⟩ hc.2
      by_cases hi : Obs L A i
      · exact ⟨a i && (b j ^^ b' j), ⟨fun h t he => c₁ h t he _, fun _ => rfl⟩,
          ⟨fun h t he => c₂ h t he _, fun hj => absurd ⟨obs_mem hi, obs_mem hj⟩ hb⟩⟩
      · exact ⟨a j && (b i ^^ b' i), ⟨fun h t he => c₁ h t he _, fun h => absurd h hi⟩,
          ⟨fun h t he => c₂ h t he _, fun _ => rfl⟩⟩
  have all (p : ℕ) : ∃ d, ∀ i j : Fin n, i ≠ j → pairId i j = p → Ok i j d := by
    by_cases hp : ∃ i j : Fin n, i ≠ j ∧ pairId i j = p
    · obtain ⟨i, j, hij, rfl⟩ := hp
      obtain ⟨d, h₁, h₂⟩ := one i j hij
      refine ⟨d, fun i' j' hij' e => ?_⟩
      rcases pairId_inj (fun h => hij' (Fin.ext h)) (fun h => hij (Fin.ext h)) e with
        ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rwa [Fin.ext e₁, Fin.ext e₂]
      · rwa [Fin.ext e₁, Fin.ext e₂]
    · exact ⟨false, fun i j hij e => absurd ⟨i, j, hij, e⟩ hp⟩
  choose δ hδ using all
  have hout (i : Fin n) (hi : Obs L A i) : (Label.out i).Keeps a b a' b' δ :=
    ⟨(hK i (obs_mem hi)).1, (hK i (obs_mem hi)).2, fun j hj => (hδ _ i j hj rfl).2 hi⟩
  refine ⟨δ, fun e he => ?_, fun i hi => hout i (.inl hi)⟩
  cases e with
  | out i => exact hout i (.inr he)
  | cross i j h t =>
    have hi : i ∈ A ∪ index L A := (cross_index L A he).elim (·.1) (·.1)
    exact ⟨(hK i hi).1, (hK i hi).2, (hδ _ i j h rfl).1 h t he⟩

end Shift

end Masking.HPC2
