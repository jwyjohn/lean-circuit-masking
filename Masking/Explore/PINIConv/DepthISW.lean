/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DepthRows

/-!
# Nonlinear depth of a product

Every cross term has depth at most one above the input maximum.
Each input occurs in its diagonal product. Its row retains that
depth through the final XOR fold.
-/

@[expose] public section

namespace Masking.PINIConv.Depth

variable {k N n a b d : ℕ} {e : Env k N} {xs ys : List WireId}

instance (base : ℕ) (xs ys : List WireId) (l : List (ℕ × ℕ)) :
    Back (iswPairsM (k := k) (inputCount := N) base xs ys l) := by
  induction l with
  | nil => rw [iswPairsM]; infer_instance
  | cons p l ih => cases p; rw [iswPairsM]; infer_instance

instance (base : ℕ) (xs ys : List WireId) :
    Back (iswMulM (k := k) (inputCount := N) base xs ys) := by
  unfold iswMulM; infer_instance

private def Below (e : Env k N) (d : ℕ) (t : List ((ℕ × ℕ) × WireId)) : Prop :=
  ∀ p w, t.lookup p = some w → e.v w ≤ d

private theorem below_cons {t : List ((ℕ × ℕ) × WireId)} (h : Below e d t)
    (p : ℕ × ℕ) {x : ℕ} (hx : e.v x ≤ d) : Below e d ((p, x) :: t) := by
  intro q w hw
  by_cases hq : q = p
  · simp [hq] at hw
    exact hw ▸ hx
  have hp : (q == p) = false := by simp [hq]
  exact h q w (by simpa [List.lookup, hp] using hw)

private theorem entry (e : Env k N) (l : List WireId) (i : ℕ) (hi : i < l.length) :
    Check e d (getWire l i) (fun x => x ∈ l) :=
  (get e l i hi).post fun _ he => he.symm ▸ List.getElem_mem hi

private theorem pairs (x : Rows e n a xs) (y : Rows e n b ys)
    (l : List (ℕ × ℕ)) (hl : l ⊆ iswPairs n) :
    Check e (max a b + 1) (iswPairsM e.base xs ys l) (Below e (max a b + 1)) := by
  induction l with
  | nil =>
    rw [iswPairsM]
    exact ret (by simp [Below])
  | cons p l ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨hij,hj⟩ := ISW.mem_pairs.mp (hl (by simp : (i,j) ∈ (i,j) :: l))
    rw [iswPairsM]
    refine (entry e xs i (by rw [x.len]; omega)).bind fun ai hai => ?_
    refine (entry e xs j (by rw [x.len]; omega)).bind fun aj haj => ?_
    refine (entry e ys i (by rw [y.len]; omega)).bind fun bi hbi => ?_
    refine (entry e ys j (by rw [y.len]; omega)).bind fun bj hbj => ?_
    refine (fresh e).bind fun r hr => ?_
    have ht := max_le_max (x.le hai) (y.le hbj)
    have hv := max_le_max (x.le haj) (y.le hbi)
    refine (and e ai bj (Nat.succ_le_succ ht)).bind fun t et => ?_
    refine (xor e r t (by omega)).bind fun u eu => ?_
    refine (and e aj bi (Nat.succ_le_succ hv)).bind fun v ev => ?_
    refine (xor e u v (by omega)).bind fun w ew => ?_
    refine (ih (List.subset_cons_of_subset _ (List.Subset.refl _) |>.trans hl)).bind
      fun tail h => ?_
    exact ret (below_cons (below_cons h (j,i) (x := w) (by omega)) (i,j) (by omega))

private theorem pred_bound (hx : Rows e n a xs)
    (h : ∀ i ∈ List.range n, e.v (xs.getD i 0) + 1 ≤ d) (hn : 0 < n) : a + 1 ≤ d := by
  have := h 0 (List.mem_range.mpr hn)
  have l : e.peak xs ≤ d - 1 := by
    apply peak_le.mpr
    intro x he
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    have ht := h i (List.mem_range.mpr (hi.trans_eq hx.len))
    rw [← List.getElem_eq_getD (h := hi)] at ht
    omega
  rw [hx.eq] at l
  omega

/-- The product raises the maximum by one for every positive row count. -/
theorem mul (x : Rows e n a xs) (y : Rows e n b ys) (hn : 0 < n) (hd : max a b + 1 ≤ d) :
    Check e d (iswMulM e.base xs ys) (Rows e n (max a b + 1)) := by
  refine Check.raise ?_ hd
  unfold iswMulM
  rw [x.len]
  refine (pairs x y _ (List.Subset.refl _)).bind fun table ht => ?_
  let rs := fun i => ((List.range n).filter (· ≠ i)).filterMap fun j => table.lookup (i, j)
  let diag := fun i => max (e.v (xs.getD i 0)) (e.v (ys.getD i 0)) + 1
  let v := fun i => max (diag i) (e.peak (rs i))
  let f (i : ℕ) : BuildM (wordSignature k) N WireId := do
    let ai ← getWire xs i
    let bi ← getWire ys i
    let c ← Word.and ai bi
    (rs i).foldlM (fun c r => Word.xor c r) c
  have upper (i) (hi : i ∈ List.range n) : v i ≤ max a b + 1 := by
    have hx := (List.mem_range.mp hi).trans_eq x.len.symm
    have hy := (List.mem_range.mp hi).trans_eq y.len.symm
    apply max_le
    · unfold diag
      rw [← List.getElem_eq_getD (h := hx), ← List.getElem_eq_getD (h := hy)]
      exact Nat.succ_le_succ (max_le_max (x.le (List.getElem_mem hx)) (y.le (List.getElem_mem hy)))
    · apply peak_le.mpr
      intro w hw
      obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hw
      exact ht _ _ hj
  have row (i) (hi : i ∈ List.range n) :
      Check e (max a b + 1) (f i) (fun w => e.v w = v i) := by
    have hx := (List.mem_range.mp hi).trans_eq x.len.symm
    have hy := (List.mem_range.mp hi).trans_eq y.len.symm
    have h := upper i hi
    unfold f
    refine (get e xs i hx).bind fun ai hai => ?_
    refine (get e ys i hy).bind fun bi hbi => ?_
    have eq : max (e.v ai) (e.v bi) + 1 = diag i := by
      unfold diag
      rw [← List.getElem_eq_getD (h := hx), ← List.getElem_eq_getD (h := hy), hai, hbi]
    unfold v at h
    refine (and e ai bi (eq.le.trans ((le_max_left _ _).trans h))).bind fun w hw => ?_
    exact (fold e w (rs i) (by rw [hw, eq]; exact h)).post
      fun _ l => l.trans (by rw [hw, eq])
  have peak : (List.range n).foldr (fun i z => max (v i) z) 0 = max a b + 1 := by
    have le (l : List ℕ) (m : ℕ) :
        l.foldr (fun i z => max (v i) z) 0 ≤ m ↔ ∀ i ∈ l, v i ≤ m := by
      induction l with
      | nil => simp
      | cons i l ih => simp [ih]
    apply le_antisymm ((le _ _).mpr upper)
    generalize hh : (List.range n).foldr (fun i z => max (v i) z) 0 = M
    have h := (le _ _).mp hh.le
    have ha := pred_bound (d := M) x (fun i hi => by
      have := h i hi; unfold v diag at this; omega) hn
    have hb := pred_bound (d := M) y (fun i hi => by
      have := h i hi; unfold v diag at this; omega) hn
    omega
  have h := tabulate e _ f v row
  rw [List.length_range, peak] at h
  exact h

end Masking.PINIConv.Depth
