/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# The masked matrix gadget over an additive group

The full refresh and the multiplication of Ishai, Sahai and Wagner have the same structure.
A matrix `m i j` depends on the input shares. Each pair `i < j` has one random value `r i j`.
The gadget computes the masked matrix

* `s i i = m i i`,
* `s i j = r i j` for `i < j`,
* `s j i = (m i j - r i j) + m j i` for `i < j`,

and output share `i` is the sum of row `i`. This file proves:

* `Masking.MaskedMatrix.sum_entry`: in each additive commutative group, the sum of all entries of
  `s` is the sum of all entries of `m`;
* `Masking.MaskedMatrix.gadget_isSNI`: in each finite additive commutative group, the gadget is
  `(n - 1)`-SNI under the condition `Masking.MaskedMatrix.Local`.

The condition `Local` fixes for each input `u` either the row index or the column index, the same
choice for all entries. If two inputs agree on the selected shares of an entry `m i j`, they give
the same entry. It is not sufficient that each entry reads the share `i` or the share `j`: the
matrix `m x i j = x 0 (min i j)` does not satisfy the condition for `n ≥ 2` and a group with two
or more elements.

## The proof

The proof has the structure of the proof of `Masking.iswMul_isSNI` for words. That proof uses
special properties of XOR, thus it is not generic. In a group, the signs are important.

For two inputs `x` and `y`, the proof gives a matrix `q` such that the random values `r + q` with
the input `y` give the same probed values as the random values `r` with the input `x`.

## Implementation notes

The wire `acc i T` carries the sum of the entries `s i j` with `j ∈ T`, for each set `T`.
A program computes these sums for some sets `T` only. The larger set of wires makes the statement
stronger, and it removes the sequence of the additions from the proof.
-/

@[expose] public section

namespace Masking

namespace MaskedMatrix

variable {ι : Type} {n : ℕ} {V : Type*} [AddCommGroup V]

/-- The index pairs `i < j`. Each pair has one random value. -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- A function on the index pairs, as a function of two indices. -/
def ext (r : Pair n → V) (i j : Fin n) : V := if h : i < j then r ⟨(i, j), h⟩ else 0

/-- The entries of the masked matrix. -/
def entry (m r : Fin n → Fin n → V) (i j : Fin n) : V :=
  if i = j then m i i else if i < j then r i j else (m j i - r j i) + m i j

/-- A sum of entries of row `i`. -/
def acc (m r : Fin n → Fin n → V) (i : Fin n) (T : Finset (Fin n)) : V :=
  ∑ j ∈ T, entry m r i j

theorem acc_insert (m r : Fin n → Fin n → V) {i j : Fin n} {T : Finset (Fin n)} (h : j ∉ T) :
    acc m r i (insert j T) = acc m r i T + entry m r i j := by
  rw [acc, Finset.sum_insert h, add_comm]
  rfl

theorem acc_singleton (m r : Fin n → Fin n → V) (i : Fin n) : acc m r i {i} = m i i := by
  simp [acc, entry]

/-- The masks cancel: the sum of all entries does not depend on the random values. -/
theorem sum_entry (m r : Fin n → Fin n → V) :
    ∑ i, acc m r i Finset.univ = ∑ i, ∑ j, m i j := by
  let g := fun i j => if i < j then r i j - m i j else 0
  have he : ∀ i j, entry m r i j = m i j + (g i j - g j i) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [entry, g, h, h.ne, h.not_gt]
    · simp [entry]
    · simp [entry, g, h, h.ne', h.not_gt]
      abel
  simp only [acc, he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => g j i)]
  simp

/-- The wires of the masked matrix gadget. -/
inductive Wire (ι : Type) (n : ℕ)
  /-- The constant wire with the value zero. -/
  | zero
  /-- Share `i` of input `u`. -/
  | share (u : ι) (i : Fin n)
  /-- The random value of a pair. -/
  | rand (p : Pair n)
  /-- The entry `m i j`. -/
  | prod (i j : Fin n)
  /-- The value `m i j - r i j`. -/
  | half (p : Pair n)
  /-- The value `(m i j - r i j) + m j i`. -/
  | full (p : Pair n)
  /-- The sum of the entries of row `i` with an index in `T`. -/
  | acc (i : Fin n) (T : Finset (Fin n))
  deriving DecidableEq

/-- The value of a wire. -/
def value (m : (ι → Fin n → V) → Fin n → Fin n → V) (x : ι → Fin n → V) (r : Pair n → V) :
    Wire ι n → V
  | .zero => 0
  | .share u i => x u i
  | .rand p => r p
  | .prod i j => m x i j
  | .half p => m x p.1.1 p.1.2 - r p
  | .full p => (m x p.1.1 p.1.2 - r p) + m x p.1.2 p.1.1
  | .acc i T => acc (m x) (ext r) i T

/-- The masked matrix gadget. Output share `i` is the sum of row `i`. -/
def gadget (m : (ι → Fin n → V) → Fin n → Fin n → V) :
    Gadget ι (Fin 1) n n V (Pair n → V) (Wire ι n) where
  wire w x r := value m x r w
  out _ i := .acc i Finset.univ

/-- For each input `u`, the function `row` fixes either the row index (`row u = true`) or the
column index (`row u = false`) for all entries. Agreement on these selected shares implies
agreement on the entry `m i j`. -/
structure Local (m : (ι → Fin n → V) → Fin n → Fin n → V) (row : ι → Bool) : Prop where
  /-- Equal shares give equal entries. -/
  eq : ∀ x y i j, (∀ u, x u (if row u then i else j) = y u (if row u then i else j)) →
    m x i j = m y i j

/-! ### The coupling of the random values -/

section Coupling

/-- The classes of wires. A row covers all its partial sums. -/
inductive Tag (n : ℕ)
  | row (i : Fin n)
  | prod (i j : Fin n)
  | rand (i j : Fin n)
  | half (i j : Fin n)
  | full (i j : Fin n)
  deriving DecidableEq

variable (m : (ι → Fin n → V) → Fin n → Fin n → V) (x y : ι → Fin n → V)

/-- The difference of the entries of the two inputs. -/
def diff (i j : Fin n) : V := m y i j - m x i j

/-- The difference of the sum of two symmetric entries. -/
def cross (i j : Fin n) : V := diff m x y i j + diff m x y j i

/-- The difference of the entries of the masked matrix, when `q` is the shift of the random
values. -/
def entryDiff (q : Fin n → Fin n → V) (i j : Fin n) : V :=
  if i = j then diff m x y i i else if i < j then q i j else cross m x y j i - q j i

/-- The wires in the class do not change. -/
def Safe (q : Fin n → Fin n → V) : Tag n → Prop
  | .row i => (∀ u, x u i = y u i) ∧ ∀ j, entryDiff m x y q i j = 0
  | .prod i j => diff m x y i j = 0
  | .rand i j => q i j = 0
  | .half i j => diff m x y i j - q i j = 0
  | .full i j => cross m x y i j - q i j = 0

variable (row : ι → Bool) (P : Finset (Tag n))

/-- The share of input `u` that the simulation of a class of wires uses. -/
def demand (u : ι) : Tag n → Fin n
  | .row i => i
  | .prod i j => if row u then i else j
  | .rand i j | .half i j =>
      if .row i ∈ P then j else if .row j ∈ P then i else if row u then i else j
  | .full i j =>
      if .row i ∈ P then j else if .row j ∈ P then i else if row u then j else i

/-- The first choice of the shift. It makes all probed classes safe. -/
def baseline (i j : Fin n) : V :=
  if .row i ∈ P ∨ .rand i j ∈ P ∨ .half i j ∈ P then 0 else cross m x y i j

variable {m x y row P}

private theorem equal (hm : Local m row) {i j : Fin n}
    (h : ∀ u, x u (if row u then i else j) = y u (if row u then i else j)) :
    diff m x y i j = 0 := by
  rw [diff, hm.eq x y i j h, sub_self]

private theorem equal_both (hm : Local m row) {i j : Fin n} (hi : ∀ u, x u i = y u i)
    (hj : ∀ u, x u j = y u j) : diff m x y i j = 0 ∧ cross m x y i j = 0 := by
  have h₁ : diff m x y i j = 0 := equal hm fun u => by split <;> simp [hi, hj]
  have h₂ : diff m x y j i = 0 := equal hm fun u => by split <;> simp [hi, hj]
  exact ⟨h₁, by simp [cross, h₁, h₂]⟩

theorem baseline_safe (hm : Local m row)
    (hx : AgreeOn (fun u => P.image (demand row P u)) x y) :
    ∀ t ∈ P, Safe m x y (baseline m x y P) t := by
  have read (t) (ht : t ∈ P) (u) := hx u _ (Finset.mem_image_of_mem (demand row P u) ht)
  have known (i) (hi : Tag.row i ∈ P) (u) : x u i = y u i := read _ hi u
  -- A probe on a pair and a probe on one of its rows give the shares of both rows.
  have both (t i j) (ht : t ∈ P) (hd : t = .rand i j ∨ t = .half i j ∨ t = .full i j)
      (h : Tag.row i ∈ P ∨ Tag.row j ∈ P) :
      diff m x y i j = 0 ∧ cross m x y i j = 0 := by
    have hij (u) : x u i = y u i ∧ x u j = y u j := by
      by_cases hi : Tag.row i ∈ P
      · refine ⟨known _ hi _, ?_⟩
        rcases hd with rfl | rfl | rfl <;> simpa [demand, hi] using read _ ht u
      · have hj := h.resolve_left hi
        refine ⟨?_, known _ hj _⟩
        rcases hd with rfl | rfl | rfl <;> simpa [demand, hi, hj] using read _ ht u
    exact equal_both hm (fun u => (hij u).1) fun u => (hij u).2
  have front (t i j) (ht : t ∈ P) (hd : t = .rand i j ∨ t = .half i j) :
      diff m x y i j = 0 := by
    by_cases h : Tag.row i ∈ P ∨ Tag.row j ∈ P
    · exact (both t i j ht (by tauto) h).1
    · simp only [not_or] at h
      refine equal hm fun u => ?_
      rcases hd with rfl | rfl <;> simpa [demand, h.1, h.2] using read _ ht u
  intro t ht
  cases t with
  | prod i j => exact equal hm fun u => by simpa [demand] using read _ ht u
  | rand i j => simp [Safe, baseline, ht]
  | half i j => simp [Safe, baseline, ht, front _ i j ht (.inr rfl)]
  | row i =>
    refine ⟨known i ht, fun j => ?_⟩
    unfold entryDiff
    split
    · exact (equal_both hm (known i ht) (known i ht)).1
    split
    · simp [baseline, ht]
    unfold baseline
    split
    · rename_i h
      have hc : cross m x y j i = 0 := by
        rcases h with h | h | h
        · exact (equal_both hm (known _ h) (known _ ht)).2
        · exact (both _ j i h (.inl rfl) (.inr ht)).2
        · exact (both _ j i h (.inr (.inl rfl)) (.inr ht)).2
      simp [hc]
    · simp
  | full i j =>
    change cross m x y i j - baseline m x y P i j = 0
    by_cases h : Tag.row i ∈ P ∨ Tag.row j ∈ P
    · simp [baseline, (both _ i j ht (.inr (.inr rfl)) h).2]
    have h' := not_or.mp h
    have rev : diff m x y j i = 0 :=
      equal hm fun u => by simpa [demand, h'.1, h'.2] using read _ ht u
    unfold baseline
    split
    · rename_i hh
      rcases hh with hi | hr | hp
      · exact (h'.1 hi).elim
      · simp [cross, rev, front _ i j hr (.inl rfl)]
      · simp [cross, rev, front _ i j hp (.inr rfl)]
    · simp

/-- The row that a probe blocks, when `O` is the set of the observed output shares. -/
def blocked (O : Finset (Fin n)) : Tag n → Fin n
  | .row i => i
  | .prod i _ => i
  | .rand i j | .half i j | .full i j => if i ∈ O then j else i

/-- One free row corrects all observed output shares. -/
theorem coupling (hm : Local m row) (O : Finset (Fin n)) (h : P.card + O.card < n)
    (hx : AgreeOn (fun u => P.image (demand row P u)) x y) :
    ∃ q : Fin n → Fin n → V, (∀ t ∈ P, Safe m x y q t) ∧
      ∀ i ∈ O, ∑ j, entryDiff m x y q i j = 0 := by
  have hc : (P.image (blocked O) ∪ O).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le _)) h
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  rw [Finset.mem_union, not_or] at ha
  have free (t) (ht : t ∈ P) : blocked O t ≠ a :=
    fun e => ha.1 (Finset.mem_image.mpr ⟨t, ht, e⟩)
  let q := baseline m x y P
  let c := fun i => if i ∈ O then ∑ j, entryDiff m x y q i j else 0
  let q' := fun i j => q i j - (if j = a then c i else 0) + (if i = a then c j else 0)
  have change (i j) (hi : i ≠ a) :
      entryDiff m x y q' i j = entryDiff m x y q i j - (if j = a then c i else 0) := by
    by_cases he : i = j
    · subst j
      simp [entryDiff, hi]
    by_cases hij : i < j
    · simp [entryDiff, he, hij, q', hi]
    · simp only [entryDiff, he, hij, q', hi, ↓reduceIte, sub_zero]
      abel
  refine ⟨q', ?_, ?_⟩
  · intro t ht
    have ht' : Safe m x y q t := baseline_safe hm hx _ ht
    have pair (i j) (hf : (if i ∈ O then j else i) ≠ a) : q' i j = q i j := by
      by_cases hi : i ∈ O
      · have hij : j ≠ a := by simpa [hi] using hf
        have hia : i ≠ a := fun hia => ha.2 (hia ▸ hi)
        simp [q', hij, hia]
      · have hia : i ≠ a := by simpa [hi] using hf
        simp [q', hia, c, hi]
    cases t with
    | prod i j => exact ht'
    | row i =>
      have hi : i ≠ a := free _ ht
      have hc' : c i = 0 := by simp [c, ht'.2]
      refine ⟨ht'.1, fun j => ?_⟩
      rw [change i j hi, ht'.2 j, hc']
      simp
    | rand i j | half i j | full i j =>
      simp only [Safe, pair i j (free _ ht)] at ht' ⊢
      exact ht'
  · intro i hi
    have hia : i ≠ a := fun hia => ha.2 (hia ▸ hi)
    simp only [change i _ hia, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    simp [c, hi]

end Coupling

/-! ### Security -/

section Security

variable {m : (ι → Fin n → V) → Fin n → Fin n → V} {row : ι → Bool}

/-- The shift of the random values. -/
def shift (q : Fin n → Fin n → V) (r : Pair n → V) : Pair n → V := fun p => r p + q p.1.1 p.1.2

theorem entry_shift (x y : ι → Fin n → V) (q : Fin n → Fin n → V) (r : Pair n → V)
    (i j : Fin n) :
    entry (m y) (ext (shift q r)) i j = entry (m x) (ext r) i j + entryDiff m x y q i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [entry, entryDiff, ext, shift, h, h.ne]
  · simp [entry, entryDiff, diff]
  · simp [entry, entryDiff, ext, shift, h, h.ne', h.not_gt, cross, diff]
    abel

/-- The class of a wire. The constant wire has no class of its own. -/
def Wire.tag (i₀ : Fin n) : Wire ι n → Tag n
  | .zero => .row i₀
  | .share _ i => .row i
  | .rand p => .rand p.1.1 p.1.2
  | .prod i j => .prod i j
  | .half p => .half p.1.1 p.1.2
  | .full p => .full p.1.1 p.1.2
  | .acc i _ => .row i

theorem value_shift (i₀ : Fin n) (x y : ι → Fin n → V) (q : Fin n → Fin n → V)
    (r : Pair n → V) (w : Wire ι n) (h : Safe m x y q (w.tag i₀)) :
    value m y (shift q r) w = value m x r w := by
  cases w with
  | zero => rfl
  | share u i => exact (h.1 u).symm
  | rand p => exact (congrArg (r p + ·) h).trans (add_zero _)
  | prod i j => exact sub_eq_zero.mp h
  | half p =>
    have h' : m y p.1.1 p.1.2 - m x p.1.1 p.1.2 - q p.1.1 p.1.2 = 0 := h
    rw [← sub_eq_zero, ← h']
    simp only [value, shift]
    abel
  | full p =>
    have h' : m y p.1.1 p.1.2 - m x p.1.1 p.1.2 + (m y p.1.2 p.1.1 - m x p.1.2 p.1.1) -
      q p.1.1 p.1.2 = 0 := h
    rw [← sub_eq_zero, ← h']
    simp only [value, shift]
    abel
  | acc i T =>
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [entry_shift x y, h.2 j, add_zero]

/-- For a finite additive commutative group and a matrix with the property `Local`, the masked
matrix gadget is `(n - 1)`-SNI. -/
theorem gadget_isSNI [DecidableEq ι] [Fintype V] [DecidableEq V] (hm : Local m row) :
    IsSNI (gadget m) (n - 1) := by
  by_cases hn : n = 0
  · rw [show n - 1 = 0 by omega]
    exact isSNI_zero _
  intro P O h
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let T := P.image (Wire.tag i₀)
  let A := O.image Prod.snd
  have hT : T.card ≤ P.card := Finset.card_image_le
  have hA : A.card ≤ O.card := Finset.card_image_le
  refine ⟨fun u => T.image (demand row T u), fun _ => Finset.card_image_le.trans hT, ?_⟩
  intro x y hx
  obtain ⟨q, ht, hout⟩ := coupling hm A (by omega) hx
  let e : (Pair n → V) ≃ (Pair n → V) := Equiv.addRight fun p => q p.1.1 p.1.2
  refine sameDist_of_equiv e fun r => ?_
  funext w
  obtain ⟨w, hw⟩ := w
  change value m y (shift q r) w = value m x r w
  rcases Finset.mem_union.mp hw with hp | hp
  · exact value_shift i₀ x y q r w (ht _ (Finset.mem_image_of_mem _ hp))
  · obtain ⟨⟨k, i⟩, hi, rfl⟩ := Finset.mem_image.mp hp
    change ∑ j, entry (m y) (ext (shift q r)) i j = ∑ j, entry (m x) (ext r) i j
    simp only [entry_shift x y, Finset.sum_add_distrib]
    rw [hout i (Finset.mem_image_of_mem Prod.snd hi), add_zero]

end Security

end MaskedMatrix

end Masking
