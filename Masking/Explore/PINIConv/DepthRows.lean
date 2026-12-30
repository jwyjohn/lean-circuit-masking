/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DepthTrace

/-!
# Maximum depth of a list of wires

XOR and shifts are free for the nonlinear cost. Pairwise refreshes
use only XOR and random words. These facts apply to arbitrary depths
on the input wires.
-/

@[expose] public section

namespace Masking.PINIConv.Depth

open Cslib.Circuits PINIJoined

variable {k N n a b d : ℕ} {e : Env k N} {xs ys : List WireId} {α : Type}

/-- Largest wire depth in the list, or zero for the empty list. -/
def Env.peak (e : Env k N) (xs : List WireId) := xs.foldr (fun i z => max (e.v i) z) 0

/-- The empty list has peak zero. -/
@[simp] theorem peak_nil : e.peak [] = 0 := rfl

/-- Include the depth of the head when taking a peak. -/
@[simp] theorem peak_cons {x : WireId} :
    e.peak (x :: xs) = max (e.v x) (e.peak xs) := rfl

/-- Concatenating two lists takes the larger peak. -/
@[simp] theorem peak_append :
    e.peak (xs ++ ys) = max (e.peak xs) (e.peak ys) := by
  induction xs <;> simp_all [max_assoc]

/-- A peak bound is equivalent to a bound at every wire. -/
theorem peak_le : e.peak xs ≤ d ↔ ∀ x ∈ xs, e.v x ≤ d := by
  induction xs <;> simp_all

/-- Fold the depth function directly over a list of indices. -/
theorem peak_map {f : α → WireId} {l : List α} :
    e.peak (l.map f) = l.foldr (fun i z => max (e.v (f i)) z) 0 := by
  induction l <;> simp_all

/-- Size and maximum of a returned list. -/
structure Rows (e : Env k N) (n a : ℕ) (xs : List WireId) : Prop where
  /-- Number of shares. -/
  len : xs.length = n
  /-- Exact maximum. -/
  eq : e.peak xs = a

/-- Each member has depth at most the peak. -/
theorem Rows.le (h : Rows e n a xs) {x : WireId} (hx : x ∈ xs) : e.v x ≤ a :=
  peak_le.mp h.eq.le x hx

/-- Padding with a wire of depth zero preserves the peak. -/
theorem Rows.pad (h : Rows e n a xs) {z : ℕ} (hz : e.v z = 0) (m : ℕ) :
    Rows e (n + m) a (xs ++ List.replicate m z) := by
  have hz' : e.peak (List.replicate m z) ≤ 0 :=
    peak_le.mpr fun i hi => by rw [List.eq_of_mem_replicate hi, hz]
  exact ⟨by simp [h.len], by simp [h.eq, Nat.eq_zero_of_le_zero hz']⟩

/-- A prefix of wires at depth zero has depth zero. -/
theorem Rows.take_zero (h : Rows e n 0 xs) (m : ℕ) (hm : m ≤ n) : Rows e m 0 (xs.take m) :=
  ⟨by simp [h.len, hm], Nat.eq_zero_of_le_zero (peak_le.mpr
    fun _ hi => h.le (List.mem_of_mem_take hi))⟩

/-- A suffix of wires at depth zero has depth zero. -/
theorem Rows.drop_zero (h : Rows e n 0 xs) (m : ℕ) : Rows e (n - m) 0 (xs.drop m) :=
  ⟨by simp [h.len], Nat.eq_zero_of_le_zero (peak_le.mpr
    fun _ hi => h.le (List.mem_of_mem_drop hi))⟩

/-- Read a list entry at a known position. -/
theorem get (e : Env k N) (xs : List WireId) (i : ℕ) (hi : i < xs.length) :
    Check e d (getWire xs i) (fun x => x = xs[i]) := by
  have h : (getWire xs i : BuildM (wordSignature k) N _) = pure xs[i] := by
    funext s; simp [getWire, hi]; rfl
  rw [h]
  exact ret rfl

/-- Maximum of the images of a monadic map. -/
theorem tabulate (e : Env k N) (l : List α) (f : α → BuildM (wordSignature k) N WireId)
    [∀ x, Back (f x)] (v : α → ℕ) (h : ∀ i ∈ l, Check e d (f i) (fun w => e.v w = v i)) :
    Check e d (l.mapM f) (Rows e l.length (l.foldr (fun i z => max (v i) z) 0)) := by
  induction l with
  | nil =>
    rw [List.mapM_nil]
    exact ret ⟨rfl, rfl⟩
  | cons i l ih =>
    rw [List.mapM_cons]
    refine (h i (by simp)).bind fun w hw => ?_
    refine (ih (fun j hj => h _ (by simp [hj]))).bind fun ws hw' => ?_
    exact ret ⟨by simp [hw'.len], by simp [hw, hw'.eq]⟩

instance (xs ys : List WireId) :
    Back (xorSharesM (k := k) (inputCount := N) xs ys) := by
  unfold xorSharesM; infer_instance

instance (xs : List WireId) (i : ℕ) :
    Back (shlSharesByM (k := k) (inputCount := N) i xs) := by
  unfold shlSharesByM; infer_instance

instance (xs : List WireId) :
    Back (shlSharesM (k := k) (inputCount := N) xs) := by
  unfold shlSharesM; infer_instance

/-- Shifting all shares preserves their peak nonlinear depth. -/
theorem shifts (i : ℕ) (h : Rows e n a xs) (ha : a ≤ d) :
    Check e d (shlSharesByM i xs) (Rows e n a) := by
  have t := tabulate e xs (fun x => Word.shl x i) e.v
    (fun _ hx => shl e _ _ ((h.le hx).trans ha))
  change Check e d _ (Rows e xs.length (e.peak xs)) at t
  rw [h.len, h.eq] at t
  exact t

private theorem zip_peak (e : Env k N) (h : xs.length = ys.length) :
    (xs.zip ys).foldr (fun p z => max (max (e.v p.1) (e.v p.2)) z) 0 =
      max (e.peak xs) (e.peak ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, List.foldr_cons, peak_cons, ih h]
      omega

/-- A sharewise XOR retains the larger peak. -/
theorem xors (h : Rows e n a xs) (l : Rows e n b ys) (hd : max a b ≤ d) :
    Check e d (xorSharesM xs ys) (Rows e n (max a b)) := by
  have t := tabulate e (xs.zip ys) (fun p => Word.xor p.1 p.2)
    (fun p => max (e.v p.1) (e.v p.2)) (fun p hp => xor e _ _ ((max_le_max
      (h.le (List.of_mem_zip hp).1) (l.le (List.of_mem_zip hp).2)).trans hd))
  rw [zip_peak e (h.len.trans l.len.symm), h.eq, l.eq, List.length_zip, h.len, l.len,
    min_self] at t
  exact t

/-- An XOR fold takes the maximum over all of its arguments. -/
theorem fold (e : Env k N) (x : WireId) (xs : List WireId) (hd : max (e.v x) (e.peak xs) ≤ d) :
    Check e d (xs.foldlM (fun w y => Word.xor w y) x)
      (fun z => e.v z = max (e.v x) (e.peak xs)) := by
  induction xs generalizing x with
  | nil => rw [List.foldlM_nil]; exact ret (by simp)
  | cons y ys ih =>
    rw [List.foldlM_cons]
    rw [peak_cons] at hd ⊢
    refine (xor e x y (by omega)).bind fun w hw => ?_
    exact (ih w (by omega)).post fun _ h => by omega

instance (n i : ℕ) (xs : List WireId) (j : ℕ) :
    Back (refreshRowM (k := k) (N := N) n i xs j) := by
  unfold refreshRowM; infer_instance

instance (base : ℕ) (xs : List WireId) :
    Back (rowRefreshM (k := k) (N := N) base xs) := by
  constructor
  intro e s h
  let u := (freshRands (σ := wordSignature k) base (xs.length * (xs.length - 1) / 2) s).2
  exact Back.old (f := freshRands base (xs.length * (xs.length - 1) / 2)) e s
    (Back.old (f := (List.range xs.length).mapM
      (refreshRowM xs.length (base + s.nextRand) xs)) e u h)

/-- Every pairwise refresh row retains its input depth. -/
theorem row_refresh (h : Rows e n a xs) (hd : a ≤ d) :
    Check e d (rowRefreshM e.base xs) (Rows e n a) := by
  intro s hok
  let u := (freshRands (σ := wordSignature k) e.base (n * (n - 1) / 2) s).2
  let f := refreshRowM (k := k) (N := N) n (e.base + s.nextRand) xs
  have eq : rowRefreshM e.base xs s = (List.range n).mapM f u := by
    simp only [rowRefreshM, h.len]; rfl
  rw [eq] at hok ⊢
  have hu := Back.old (f := (List.range n).mapM f) e u hok
  have space : e.base + s.nextRand + n * (n - 1) / 2 ≤ N := by
    rw [Nat.add_assoc]; exact hu.room
  let v := fun i => e.v (xs.getD i 0)
  have row (i : ℕ) (hi : i ∈ List.range n) : Check e d (f i) (fun w => e.v w = v i) := by
    have il := List.mem_range.mp hi
    have li : i < xs.length := by rw [h.len]; exact il
    let rs := ((List.range n).filter (· ≠ i)).map fun j =>
      e.base + s.nextRand + pairOffset n i j
    have r0 : e.peak rs ≤ 0 := by
      apply peak_le.mpr
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      simp at hj
      have lt : pairOffset n i j < n * (n - 1) / 2 := by
        rw [← CGV.pairs_length, pairOffset]
        exact List.idxOf_lt_length_of_mem (ISW.mem_pairs.mpr
          ⟨by omega, max_lt il hj.1⟩)
      exact (e.rand _ (by omega) (by omega)).le
    have lx := (h.le (List.getElem_mem li)).trans hd
    unfold f refreshRowM
    refine (get e xs i li).bind fun x hx => ?_
    subst x
    exact (fold e _ rs (by omega)).post fun w hw => by
      unfold v
      rw [← List.getElem_eq_getD (h := li)]
      omega
  have res := tabulate e _ f v row
  have ev : (List.range n).map (fun i => xs.getD i 0) = xs := by
    apply List.ext_getElem <;> simp [h.len]
    intro i hi
    rw [List.getElem?_eq_getElem (show i < xs.length by rw [h.len]; exact hi)]
    rfl
  have pv := peak_map (e := e) (f := fun i => xs.getD i 0) (l := List.range n)
  rw [ev, h.eq] at pv
  rw [List.length_range, ← show a = (List.range n).foldr (fun i z => max (v i) z) 0 from pv] at res
  have q := res u hok
  exact ⟨Back.old (f := rowRefreshM e.base xs) e s (by rw [eq]; exact hok), q.2⟩

end Masking.PINIConv.Depth
