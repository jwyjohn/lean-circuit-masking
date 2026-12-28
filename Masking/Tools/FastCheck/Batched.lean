/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Tools.FastCheck.Circuit
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.PNat.Defs

/-!
# SNI with bounded batches of circuit rows and probe sets

For one input assignment, generate a consecutive interval of random assignments.
Share the resulting rows across a group of probes. Only the histograms survive
the step to the next interval. Each group of probes uses a fresh pass over the rows.
-/

@[expose] public section

namespace Masking.FastCheck

namespace Batch

variable {T W V R : Type} {r b q : ℕ}

/-- An observation key and the counts accumulated for it so far. -/
structure Counts (T : Type) where
  /-- The number of bins. -/
  size : ℕ
  /-- The bin for a row of the circuit. -/
  key : T → Fin size
  /-- The number of samples in each bin. -/
  bins : Vector ℕ size

/-- Add the counts of the next batch to the running histogram. -/
def Counts.add (xs : List T) (c : Counts T) : Counts T :=
  { c with bins := Vector.zipWith (· + ·) c.bins (histogram c.key xs) }

private theorem add_add (c : Counts T) (xs ys : List T) :
    Counts.add ys (Counts.add xs c) = Counts.add (xs ++ ys) c := by
  unfold Counts.add
  rw [histogram_append]
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_zipWith, Nat.add_assoc]

/-- Generate only the rows at indices in the interval `[start, start + len)`. -/
def interval (row : Fin r → T) (start len : ℕ) (h : start + len ≤ r) : List T :=
  List.ofFn fun i : Fin len => row ⟨start + i.val, by omega⟩

private theorem interval_add (row : Fin r → T) (start a d : ℕ) (h : start + (a + d) ≤ r) :
    interval row start (a + d) h =
      interval row start a (by omega) ++ interval row (start + a) d (by omega) := by
  unfold interval
  rw [List.ofFn_add]
  simp only [Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

/-- Consume disjoint consecutive intervals. Each step shares one list of rows
across all the histograms in the current group. -/
def collect (size : ℕ+) (row : Fin r → T) (start left : ℕ) (h : start + left ≤ r)
    (acc : Vector (Counts T) b) : Vector (Counts T) b :=
  if hz : left = 0 then acc else
    let len := min size.val left
    let rows := interval row start len (by omega)
    collect size row (start + len) (left - len) (by omega) (acc.map (Counts.add rows))
termination_by left
decreasing_by
  have hp := Nat.pos_of_ne_zero hz
  exact Nat.sub_lt hp (lt_min size.property hp)

private theorem collect_eq (size : ℕ+) (row : Fin r → T) (start left : ℕ)
    (h : start + left ≤ r) (acc : Vector (Counts T) b) :
    collect size row start left h acc = acc.map (Counts.add (interval row start left h)) := by
  induction left using Nat.strong_induction_on generalizing start acc with
  | ind left ih =>
    rw [collect]
    split
    · subst left
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_map, interval, List.ofFn_zero, Counts.add, histogram,
        List.foldl_nil]
      cases acc[i]
      congr 1
      apply Vector.ext
      intro j hj
      simp
    · let len := min size.val left
      have hlen : len ≤ left := min_le_right _ _
      have hp := size.property
      have hleft : 0 < left := by omega
      rw [ih (left - len) (Nat.sub_lt hleft (lt_min hp hleft)), Vector.map_map]
      have he : interval row start left h =
          interval row start len (by omega) ++
          interval row (start + len) (left - len) (by omega) := by
        have eq := interval_add row start len (left - len) (by omega)
        simpa only [Nat.add_sub_of_le hlen] using eq
      rw [he]
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_map, Function.comp_apply, add_add, len]

/-- The key and the zero counts for one set of wires. -/
def initial [DecidableEq W] (digit : V ≃ Fin q) (read : T → W → V)
    (wires : Samples W) (P : Finset W) : Counts T :=
  let ws : Samples P := wires.select (· ∈ P)
  ⟨q ^ ws.values.length, fun row => pack digit (fun w : P => read row w.val) ws.values,
    Vector.replicate _ 0⟩

/-- Compute one histogram per probe set for a fixed input. -/
def distributions [DecidableEq W] (size : ℕ+) (digit : V ≃ Fin q) (read : T → W → V)
    (wires : Samples W) (rand : R ≃ Fin r) (run : R → T) (ps : Vector (Finset W × ℕ) b) :
    Vector (Array ℕ) b :=
  let acc := ps.map fun p => initial digit read wires p.1
  (collect size (run ∘ rand.symm) 0 r (by omega) acc).map fun c => c.bins.toArray

/-- Each final histogram counts the full random sample space. -/
theorem distributions_get [DecidableEq W] (size : ℕ+) (digit : V ≃ Fin q)
    (read : T → W → V) (wires : Samples W) (rand : R ≃ Fin r) (run : R → T)
    (ps : Vector (Finset W × ℕ) b) (j : Fin b) :
    (distributions size digit read wires rand run ps)[j.val] =
      (frequencies digit read ps[j.val].1 (wires.select (· ∈ ps[j.val].1))
        ((Samples.ofIndex rand).values.map run)).toArray := by
  have he : interval (run ∘ rand.symm) 0 r (by omega) =
      (Samples.ofIndex rand).values.map run := by
    simp [interval, Samples.ofIndex, Function.comp_def]
  simp only [distributions, collect_eq, he, Vector.map_map, Vector.getElem_map,
    Function.comp_apply, Counts.add, initial, frequencies]
  apply Vector.toArray_inj.mpr
  apply Vector.ext
  intro i hi
  simp

variable {ι κ A : Type*} {n o a m : ℕ}

/-- Test consecutive groups of a list, including the last partial group. -/
def allGroups (size : ℕ+) (test : List A → Bool) : List A → Bool
  | [] => true
  | x :: xs =>
    test (x :: xs.take (size.val - 1)) && allGroups size test (xs.drop (size.val - 1))
termination_by xs => xs.length
decreasing_by simp

private theorem allGroups_iff (size : ℕ+) (test : List A → Bool) (p : A → Prop)
    (ht : ∀ xs, test xs = true ↔ ∀ x ∈ xs, p x) (xs : List A) :
    allGroups size test xs = true ↔ ∀ x ∈ xs, p x := by
  induction xs using allGroups.induct size with
  | case1 => simp [allGroups]
  | case2 x xs ih =>
    rw [allGroups, Bool.and_eq_true, ht, ih, ← List.forall_mem_append, List.cons_append,
      List.take_append_drop]

variable [DecidableEq W] [Fintype ι] [DecidableEq ι] [Inhabited V]

/-- Check the input budget of each probe set using one pass over the random
assignments per input. The second component of each pair is its budget. -/
def check (size : ℕ+) (e : (ι → Fin n → V) ≃ Fin m) (digit : V ≃ Fin q)
    (wires : Samples W) (rand : R ≃ Fin r) (run : (ι → Fin n → V) → R → T)
    (read : T → W → V) (links : Table ι (Table (Fin n) (List (Fin m × Fin m))))
    (ps : Vector (Finset W × ℕ) b) : Bool :=
  let laws := Vector.ofFn fun i => distributions size digit read wires rand (run (e.symm i)) ps
  (List.finRange b).all fun j =>
    let v := laws.map fun ds => ds[j.val]
    decide (∀ i, (support links v i).card ≤ ps[j.val].2)

variable [Fintype R] [DecidableEq V]

private def fits (G : Gadget ι κ n o V R W) (p : Finset W × ℕ) : Prop :=
  ∃ S : ι → Finset (Fin n), (∀ i, (S i).card ≤ p.2) ∧ Simulatable (G.obs p.1) S

private theorem check_iff (size : ℕ+) (G : Gadget ι κ n o V R W) (idx : ι ≃ Fin a)
    (e : (ι → Fin n → V) ≃ Fin m) (digit : V ≃ Fin q)
    (wires : Samples W) (rand : R ≃ Fin r) (run : (ι → Fin n → V) → R → T)
    (read : T → W → V) (hrun : ∀ x ρ w, read (run x ρ) w = G.wire w x ρ)
    (ps : Vector (Finset W × ℕ) b) :
    check size e digit wires rand run read (edges idx e) ps = true ↔
      ∀ j : Fin b, fits G ps[j.val] := by
  simp only [check, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  apply forall_congr'
  intro j
  let laws := Vector.ofFn fun i => distributions size digit read wires rand (run (e.symm i)) ps
  let v := laws.map fun ds => ds[j.val]
  have hs := simulatable_iff_support idx e (G.obs ps[j.val].1) v (by
    intro x y
    simp only [v, laws, Vector.getElem_map, Vector.getElem_ofFn, Fin.eta,
      Equiv.symm_apply_apply, distributions_get, Vector.toArray_inj, frequencies_eq, hrun]
    rfl)
  constructor
  · exact fun h => ⟨support (edges idx e) v, h, (hs _).mpr fun _ => Finset.Subset.refl _⟩
  · rintro ⟨S, hS, h⟩ i
    exact (Finset.card_le_card ((hs S).mp h i)).trans (hS i)

/-- Enumerate subsets of a given size in the order of the sample list. -/
def subsets [DecidableEq A] (l : Samples A) (k : ℕ) : List (Finset A) :=
  (l.values.sublistsLen k).map List.toFinset

private theorem mem_subsets [DecidableEq A] (l : Samples A) (k : ℕ) (s : Finset A) :
    s ∈ subsets l k ↔ s.card = k := by
  rw [subsets, List.mem_map]
  constructor
  · rintro ⟨xs, hx, rfl⟩
    obtain ⟨h, he⟩ := List.mem_sublistsLen.mp hx
    exact (List.toFinset_card_of_nodup (l.nodup.sublist h)).trans he
  · intro h
    let xs := l.values.filter fun x => decide (x ∈ s)
    have he : xs.toFinset = s := by ext; simp [xs, l.mem]
    refine ⟨xs, List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩, he⟩
    rw [← List.toFinset_card_of_nodup (show xs.Nodup from l.nodup.filter _), he, h]

variable [Fintype W] [Fintype κ] [FinEnum κ]

/-- Pair each SNI observation with its internal probe count.
At a fixed internal set only the largest feasible output sets are needed. -/
def requests (G : Gadget ι κ n o V R W) (wires : Samples W) (t : ℕ) :
    List (Finset W × ℕ) :=
  let outputs : Samples (κ × Fin o) := Samples.ofIndex FinEnum.equiv
  (List.range (min t (Fintype.card W) + 1)).flatMap fun k =>
    let os := subsets outputs (min (t - k) (Fintype.card (κ × Fin o)))
    (subsets wires k).flatMap fun P => os.map fun O => (P ∪ G.outWires O, k)

omit [Fintype ι] [DecidableEq ι] [Inhabited V] in
private theorem requests_iff (G : Gadget ι κ n o V R W) (wires : Samples W) (t : ℕ) :
    (∀ p ∈ requests G wires t, fits G p) ↔ IsSNI G t := by
  simp only [requests, List.forall_mem_flatMap, List.forall_mem_map, mem_subsets,
    List.mem_range, Nat.lt_succ_iff]
  constructor
  · intro h P O ho
    obtain ⟨U, hsub, _, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ O)
      (le_min (show O.card ≤ t - P.card by omega) O.card_le_univ) (min_le_right _ _)
    obtain ⟨S, hS, hs⟩ := h P.card (le_min (by omega) P.card_le_univ) P rfl U hcard
    exact ⟨S, hS, hs.restrict_obs
      (Finset.union_subset_union (Finset.Subset.refl _) (G.outWires_mono hsub))⟩
  · rintro h k hk P rfl O hO
    exact h P O (by omega)

end Batch

open Cslib.Circuits

variable {σ : Signature.{0}} {ι κ : Type*} {V : Type} {n o q : ℕ}
variable [Fintype ι] [DecidableEq ι] [FinEnum ι] [Fintype κ] [FinEnum κ]
variable [Inhabited V] [Fintype V] [DecidableEq V]

/-- Check SNI in the supplied interpretation with bounded row and probe batches. -/
def batchedSNI (c : MaskedCircuit σ ι κ n o) (I : Interpretation σ V) (digit : V ≃ Fin q)
    (t : ℕ) (rowSize probeSize : ℕ+) : Bool :=
  let e := functionIndex (FinEnum.equiv (α := ι)) (functionIndex (Equiv.refl (Fin n)) digit)
  let links := edges FinEnum.equiv e
  let ws := wires c.inputCount c.size
  let rand := functionIndex (Equiv.refl (Fin c.randCount)) digit
  Batch.allGroups probeSize (fun ps =>
    Batch.check rowSize e digit ws rand (execute c I) Row.read links ps.toArray.toVector)
    (Batch.requests (c.toGadget I) ws t)

/-- Batching preserves the SNI decision for every positive pair of batch sizes. -/
theorem batchedSNI_iff (c : MaskedCircuit σ ι κ n o) (I : Interpretation σ V)
    (digit : V ≃ Fin q) (t : ℕ) (rowSize probeSize : ℕ+) :
    batchedSNI c I digit t rowSize probeSize = true ↔ IsSNI (c.toGadget I) t := by
  unfold batchedSNI
  refine (Batch.allGroups_iff _ _ (Batch.fits (c.toGadget I)) ?_ _).trans
    (Batch.requests_iff _ _ _)
  intro ps
  rw [Batch.check_iff _ _ _ _ _ _ _ _ _ (execute_get c I)]
  rw [List.forall_mem_iff_forall_getElem]
  simp [Fin.forall_iff]

end Masking.FastCheck
