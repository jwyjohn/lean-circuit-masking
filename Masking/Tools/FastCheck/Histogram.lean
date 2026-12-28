/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations

/-!
# Exact histograms of probe values

An enumeration fixes the order of the samples. A list of wires fixes the order of the
digits of a joint observation. Each sample increments one bin in a vector of counts.
-/

@[expose] public section

namespace Masking.FastCheck

variable {R S : Type*} {W V T : Type} {q d : ℕ}

/-- An ordered enumeration of a finite type. -/
structure Samples (R : Type*) where
  /-- The sample points. -/
  values : List R
  /-- Each point occurs at most once. -/
  nodup : values.Nodup
  /-- Each point occurs at least once. -/
  mem : ∀ r, r ∈ values

/-- Enumerate the inverse images of the consecutive indices. -/
def Samples.ofIndex (e : R ≃ Fin d) : Samples R where
  values := List.ofFn e.symm
  nodup := List.nodup_ofFn.mpr e.symm.injective
  mem r := List.mem_ofFn.mpr ⟨e r, e.symm_apply_apply _⟩

/-- Transport a sample list along a bijection. -/
def Samples.map (l : Samples R) (e : R ≃ S) : Samples S where
  values := l.values.map e
  nodup := l.nodup.map e.injective
  mem s := List.mem_map.mpr ⟨e.symm s, l.mem _, e.apply_symm_apply _⟩

/-- Enumerate independent pairs of samples. -/
def Samples.prod (l : Samples R) (m : Samples S) : Samples (R × S) where
  values := l.values ×ˢ m.values
  nodup := l.nodup.product m.nodup
  mem x := List.mem_product.mpr ⟨l.mem x.1, m.mem x.2⟩

/-- Select the samples that satisfy a predicate. -/
def Samples.select (l : Samples R) (p : R → Prop) [DecidablePred p] :
    Samples {r // p r} where
  values := (l.values.filter fun r => decide (p r)).attachWith p
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  nodup := List.nodup_attachWith.mpr (l.nodup.filter _)
  mem r := (List.mem_attachWith _ _).mpr
    (List.mem_filter.mpr ⟨l.mem _, decide_eq_true r.property⟩)

/-- The sample list has the cardinality of the sample space. -/
theorem Samples.length [Fintype R] (l : Samples R) : l.values.length = Fintype.card R := by
  have h : (⟨l.values, l.nodup⟩ : Finset R) = Finset.univ :=
    Finset.eq_univ_of_forall l.mem
  exact congrArg Finset.card h

/-- Encode a tuple of probe values as digits in base `q`. -/
def pack (e : V ≃ Fin q) (f : W → V) : (ws : List W) → Fin (q ^ ws.length)
  | [] => ⟨0, by simp⟩
  | w :: ws =>
    let tail := pack e f ws
    ⟨(e (f w)).val + q * tail.val, by
      rw [List.length_cons, pow_succ]
      have h := Nat.mul_le_mul_right q tail.isLt
      rw [Nat.succ_mul, Nat.mul_comm tail.val] at h
      have := (e (f w)).isLt
      omega⟩

/-- A complete digit list distinguishes all observations. -/
theorem pack_injective (e : V ≃ Fin q) (l : Samples W) :
    Function.Injective (fun f : W → V => pack e f l.values) := by
  suffices ∀ (ws : List W) (f g : W → V), pack e f ws = pack e g ws →
      ∀ w ∈ ws, f w = g w from fun f g h => funext fun w => this _ f g h w (l.mem w)
  intro ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    intro f g h a ha
    have he : finProdFinEquiv (pack e f ws, e (f w)) =
        finProdFinEquiv (pack e g ws, e (g w)) := by
      apply Fin.ext
      exact congrArg Fin.val h
    obtain ⟨ht, hw⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact e.injective hw
    · exact ih f g ht a ha

/-- Accumulate one count per sample. -/
def histogram (key : T → Fin d) (rows : List T) : Vector ℕ d :=
  rows.foldl (fun v r => v.modify (key r).val Nat.succ) (Vector.replicate d 0)

private theorem histogram_get (key : T → Fin d) (rows : List T) (j : Fin d) :
    (histogram key rows)[j.val] = rows.countP (fun r => decide (key r = j)) := by
  suffices ∀ v : Vector ℕ d,
      (rows.foldl (fun v r => v.modify (key r).val Nat.succ) v)[j.val] =
        v[j.val] + rows.countP (fun r => decide (key r = j)) by
    simpa only [histogram, Vector.getElem_replicate, Nat.zero_add] using
      this (Vector.replicate d 0)
  induction rows with
  | nil => simp
  | cons r rows ih =>
    intro v
    rw [List.foldl_cons, ih, Vector.getElem_modify, List.countP_cons]
    by_cases h : key r = j
    · simp [h, Nat.add_assoc, Nat.add_comm 1]
    · simp [h, Fin.val_ne_of_ne h]

/-- Add counts bin by bin when two batches form one list of samples.
Distinct assignments can give identical rows. Each occurrence contributes once. -/
theorem histogram_append (key : T → Fin d) (xs ys : List T) :
    histogram key (xs ++ ys) =
      Vector.zipWith (· + ·) (histogram key xs) (histogram key ys) := by
  apply Vector.ext
  intro i hi
  let j : Fin d := ⟨i, hi⟩
  rw [Vector.getElem_zipWith, histogram_get _ _ j, histogram_get _ _ j,
    histogram_get _ _ j, List.countP_append]

/-- A bin counts exactly the samples whose key is its index. -/
theorem histogram_count [Fintype R] (key : T → Fin d) (l : Samples R) (f : R → T)
    (j : Fin d) : (histogram key (l.values.map f))[j.val] = count (key ∘ f) j := by
  rw [histogram_get, List.countP_map]
  have h : (⟨l.values, l.nodup⟩ : Finset R) = Finset.univ :=
    Finset.eq_univ_of_forall l.mem
  unfold count
  rw [← h]
  exact (Multiset.coe_countP (fun r => key (f r) = j) l.values).symm.trans
    (Multiset.countP_eq_card_filter _ _)

private theorem sameDist_pack [Fintype R] [Fintype S] [DecidableEq T]
    (f : R → T) (g : S → T) (p : T → Fin d) (hp : Function.Injective p) :
    SameDist (p ∘ f) (p ∘ g) ↔ SameDist f g := by
  constructor
  · intro h v
    simpa [count, hp.eq_iff] using h (p v)
  · intro h
    let _ := Fintype.ofInjective p hp
    exact h.comp p

variable [DecidableEq V]

/-- Read the wires chosen for a probe and count the resulting tuples. -/
def frequencies (e : V ≃ Fin q) (read : T → W → V) (P : Finset W) (ws : Samples P)
    (rows : List T) : Vector ℕ (q ^ ws.values.length) :=
  histogram (fun row => pack e (fun w : P => read row w.val) ws.values) rows

/-- Cross multiplication compares histograms even for empty or unequal sample spaces. -/
theorem frequencies_scaled [Fintype R] [Fintype S] (e : V ≃ Fin q) (read : T → W → V)
    (P : Finset W) (ws : Samples P) (l : Samples R) (m : Samples S)
    (f : R → T) (g : S → T) :
    (frequencies e read P ws (l.values.map f)).map (· * m.values.length) =
      (frequencies e read P ws (m.values.map g)).map (· * l.values.length) ↔
    SameDist (fun r (w : P) => read (f r) w.val) (fun s (w : P) => read (g s) w.val) := by
  rw [← sameDist_pack _ _ _ (pack_injective e ws), l.length, m.length]
  unfold frequencies
  constructor
  · intro h j
    have he := congrArg (fun v : Vector ℕ (q ^ ws.values.length) => v[j.val]) h
    simp only [Vector.getElem_map, histogram_count] at he
    exact he
  · intro h
    apply Vector.ext
    intro i hi
    let j : Fin (q ^ ws.values.length) := ⟨i, hi⟩
    rw [Vector.getElem_map, Vector.getElem_map, histogram_count _ _ _ j, histogram_count _ _ _ j]
    exact h j

/-- On a common sample space the histograms can be compared directly. -/
theorem frequencies_eq [Fintype R] (e : V ≃ Fin q) (read : T → W → V)
    (P : Finset W) (ws : Samples P) (l : Samples R) (f g : R → T) :
    frequencies e read P ws (l.values.map f) = frequencies e read P ws (l.values.map g) ↔
    SameDist (fun r (w : P) => read (f r) w.val) (fun r (w : P) => read (g r) w.val) := by
  constructor
  · intro h
    exact (frequencies_scaled e read P ws l l f g).mp (by rw [h])
  · intro h
    rw [← sameDist_pack _ _ _ (pack_injective e ws)] at h
    unfold frequencies
    apply Vector.ext
    intro i hi
    let j : Fin (q ^ ws.values.length) := ⟨i, hi⟩
    rw [histogram_count _ _ _ j, histogram_count _ _ _ j]
    exact h.count_eq j

end Masking.FastCheck
