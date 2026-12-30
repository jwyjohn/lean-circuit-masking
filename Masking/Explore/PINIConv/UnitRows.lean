/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitTrace

/-!
# Depth of row operations with unit gate weights
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Depth (Env Rows peak_le peak_cons peak_map)
open PINIJoined

variable {k N n a b d : ℕ} {e : Env k N} {xs ys : List WireId} {α : Type}

/-- An interval for the peak of a list of a given length. -/
def Range (e : Env k N) (n l u : ℕ) (xs : List WireId) :=
  ∃ a, Rows e n a xs ∧ l ≤ a ∧ a ≤ u

/-- Bound an array of rows by a uniform upper bound and an individual lower bound. -/
theorem tabulate (e : Env k N) (l : List α) (f : α → BuildM (wordSignature k) N WireId)
    [∀ x, Back (f x)] (v : α → ℕ)
    (h : ∀ i ∈ l, Check e d (f i) (fun w => v i ≤ e.v w ∧ e.v w ≤ b)) :
    Check e d (l.mapM f) (Range e l.length (l.foldr (fun i z => max (v i) z) 0) b) := by
  induction l with
  | nil =>
    rw [List.mapM_nil]
    exact ret ⟨0,⟨rfl,rfl⟩,le_rfl,Nat.zero_le _⟩
  | cons i l ih =>
    rw [List.mapM_cons]
    refine (h i (by simp)).bind fun w hw => ?_
    refine (ih (fun j hj => h _ (by simp [hj]))).bind fun ws hw' => ?_
    obtain ⟨a,r,lo,hi⟩ := hw'
    exact ret ⟨_,⟨by simp [r.len],(peak_cons ..).trans (by rw [r.eq])⟩,
      max_le_max hw.1 lo, max_le hw.2 hi⟩

/-- The initial accumulator passes through every XOR. -/
theorem fold (e : Env k N) (x : WireId) (xs : List WireId)
    (hd : max (e.v x) (e.peak xs) + xs.length ≤ d) :
    Check e d (xs.foldlM (fun w y => Word.xor w y) x)
      (fun z => e.v x + xs.length ≤ e.v z ∧
        e.v z ≤ max (e.v x) (e.peak xs) + xs.length) := by
  induction xs generalizing x with
  | nil => rw [List.foldlM_nil]; exact ret (by simp)
  | cons y ys ih =>
    rw [List.foldlM_cons]
    rw [peak_cons,List.length_cons] at hd ⊢
    refine (xor e x y (by omega)).bind fun w hw => ?_
    exact (ih w (by omega)).post fun _ h => by omega

private theorem raise_peak (l : List α) (v : α → ℕ) (m : ℕ) (hl : 0 < l.length) :
    l.foldr (fun i z => max (v i + m) z) 0 =
      l.foldr (fun i z => max (v i) z) 0 + m := by
  induction l with
  | nil => simp at hl
  | cons x xs ih =>
    rw [List.foldr_cons,List.foldr_cons]
    cases xs with
    | nil => simp
    | cons y ys => rw [ih (by simp)]; omega

/-- Restrict through a sharewise XOR. -/
instance (xs ys : List WireId) :
    Back (xorSharesM (k := k) (inputCount := N) xs ys) := by
  unfold xorSharesM; infer_instance

/-- Restrict through a simultaneous shift by a fixed distance. -/
instance (xs : List WireId) (i : ℕ) :
    Back (shlSharesByM (k := k) (inputCount := N) i xs) := by
  unfold shlSharesByM; infer_instance

/-- Restrict through a shift by one. -/
instance (xs : List WireId) :
    Back (shlSharesM (k := k) (inputCount := N) xs) := by
  unfold shlSharesM; infer_instance

/-- A shift increases the peak by one. -/
theorem shifts (i : ℕ) (h : Rows e n a xs) (hn : 0 < n) (ha : a+1 ≤ d) :
    Check e d (shlSharesByM i xs) (Rows e n (a+1)) := by
  have t := tabulate (b := a+1) e xs (fun x => Word.shl x i) (fun x => e.v x+1)
    (fun _ hx => (shl e _ _ ((Nat.succ_le_succ (h.le hx)).trans ha)).post
      fun _ eq => ⟨eq.ge,eq.le.trans (Nat.succ_le_succ (h.le hx))⟩)
  rw [raise_peak xs e.v 1 (h.len.symm ▸ hn), h.len] at t
  exact t.post fun _ ⟨c,r,l,u⟩ => ⟨r.len,r.eq.trans (le_antisymm u (h.eq ▸ l))⟩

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

/-- A row of parallel XORs adds one stage. -/
theorem xors (h : Rows e n a xs) (l : Rows e n b ys) (hn : 0 < n) (hd : max a b + 1 ≤ d) :
    Check e d (xorSharesM xs ys) (Rows e n (max a b+1)) := by
  let v := fun p : WireId × WireId => max (e.v p.1) (e.v p.2)
  have t := tabulate (b := max a b+1) e (xs.zip ys) (fun p => Word.xor p.1 p.2)
    (fun p => v p + 1) (fun p hp => by
      have hv := Nat.succ_le_succ (max_le_max
        (h.le (List.of_mem_zip hp).1) (l.le (List.of_mem_zip hp).2))
      exact (xor e _ _ (hv.trans hd)).post fun _ eq => ⟨eq.ge,eq.le.trans hv⟩)
  have len : (xs.zip ys).length = n := by simp [h.len,l.len]
  rw [raise_peak _ v 1 (by rw [len]; exact hn),len] at t
  unfold v at t
  rw [zip_peak e (h.len.trans l.len.symm), h.eq, l.eq] at t
  exact t.post fun _ ⟨c,r,m,u⟩ => ⟨r.len,r.eq.trans (le_antisymm u m)⟩

/-- The row omits just the diagonal column. -/
theorem other_length {i : ℕ} (hi : i ∈ List.range n) :
    ((List.range n).filter (· ≠ i)).length = n - 1 := by
  have h := List.length_erase_of_mem hi
  rw [List.nodup_range.erase_eq_filter, List.length_range] at h
  simpa [bne_eq, Bool.beq_eq_decide_eq] using h

/-- The peak of the indexed entries of a nonempty row after a common increment. -/
theorem indices (x : Rows e n a xs) (hn : 0 < n) (m : ℕ) :
    (List.range n).foldr (fun i z => max (e.v (xs.getD i 0)+m) z) 0 = a+m := by
  have ev : (List.range n).map (fun i => xs.getD i 0) = xs := by
    apply List.ext_getElem <;> simp [x.len]
    intro i hi
    rw [List.getElem?_eq_getElem (show i < xs.length by rw [x.len]; exact hi)]
    rfl
  rw [raise_peak _ (fun i => e.v (xs.getD i 0)) m (by simpa),
    ← peak_map (f := fun i => xs.getD i 0),ev,x.eq]

/-- Restrict through one refresh row. -/
instance (n i : ℕ) (xs : List WireId) (j : ℕ) :
    Back (refreshRowM (k := k) (N := N) n i xs j) := by
  unfold refreshRowM; infer_instance

/-- Restrict through all refresh rows. -/
instance (base : ℕ) (xs : List WireId) :
    Back (rowRefreshM (k := k) (N := N) base xs) := by
  constructor
  intro e s h
  let u := (freshRands (σ := wordSignature k) base (xs.length * (xs.length - 1) / 2) s).2
  exact Back.old (f := freshRands base (xs.length * (xs.length - 1) / 2)) e s
    (Back.old (f := (List.range xs.length).mapM
      (refreshRowM xs.length (base + s.nextRand) xs)) e u h)

/-- Each row of the pairwise refresh has exactly one XOR per other row. -/
theorem row_refresh (h : Rows e n a xs) (hn : 0 < n) (hd : a+(n-1) ≤ d) :
    Check e d (rowRefreshM e.base xs) (Rows e n (a+(n-1))) := by
  intro s hok
  let u := (freshRands (σ := wordSignature k) e.base (n * (n - 1) / 2) s).2
  let f := refreshRowM (k := k) (N := N) n (e.base + s.nextRand) xs
  have eq : rowRefreshM e.base xs s = (List.range n).mapM f u := by
    simp only [rowRefreshM, h.len]; rfl
  rw [eq] at hok ⊢
  have hu := Back.old (f := (List.range n).mapM f) e u hok
  have space : e.base + s.nextRand + n * (n - 1) / 2 ≤ N := by
    rw [Nat.add_assoc]; exact hu.room
  have row (i : ℕ) (hi : i ∈ List.range n) : Check e d (f i)
      (fun w => e.v (xs.getD i 0)+(n-1) ≤ e.v w ∧ e.v w ≤ a+(n-1)) := by
    have il := List.mem_range.mp hi
    have li : i < xs.length := by rw [h.len]; exact il
    let rs := ((List.range n).filter (· ≠ i)).map fun j =>
      e.base + s.nextRand + pairOffset n i j
    have len : rs.length = n-1 := by rw [List.length_map,other_length hi]
    have r0 : e.peak rs ≤ 0 := by
      apply peak_le.mpr
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      simp at hj
      have lt : pairOffset n i j < n * (n - 1) / 2 := by
        rw [← CGV.pairs_length, pairOffset]
        exact List.idxOf_lt_length_of_mem (ISW.mem_pairs.mpr ⟨by omega, max_lt il hj.1⟩)
      exact (e.rand _ (by omega) (by omega)).le
    have lx := h.le (List.getElem_mem li)
    unfold f refreshRowM
    refine (get e xs i li).bind fun x hx => ?_
    subst x
    rw [← List.getElem_eq_getD (h := li)]
    exact (fold e _ rs (by omega)).post fun _ hw => by omega
  have res := tabulate e _ f _ row
  rw [List.length_range,indices h hn] at res
  have q := res u hok
  obtain ⟨c,r,l,v⟩ := q.2.2.2
  exact ⟨Back.old (f := rowRefreshM e.base xs) e s (by rw [eq]; exact hok),
    q.2.1,q.2.2.1,r.len,r.eq.trans (le_antisymm v l)⟩

end Masking.PINIConv.UnitDepth
