/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitCall

/-!
# Unit depth of the complete pairwise refresh

Count the remaining occurrences of each index in the nested loops.
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Depth (Env Rows)

variable {k N n a d : ℕ} {e : Env k N} {xs : List WireId}

/-- Restrict through one inner loop of the complete refresh. -/
instance (base i m : ℕ) (xs : List WireId) :
    Back (fullRefreshInnerM (k := k) (inputCount := N) base i m xs) := by
  induction m generalizing xs with
  | zero => rw [fullRefreshInnerM]; infer_instance
  | succ m ih => rw [fullRefreshInnerM]; infer_instance

/-- Restrict through the outer loop of the complete refresh. -/
instance (base m : ℕ) (xs : List WireId) :
    Back (fullRefreshOuterM (k := k) (inputCount := N) base m xs) := by
  induction m generalizing xs with
  | zero => rw [fullRefreshOuterM]; infer_instance
  | succ m ih => rw [fullRefreshOuterM]; infer_instance

private def Left (e : Env k N) (n d : ℕ) (f r : ℕ → ℕ) (xs : List WireId) :=
  xs.length = n ∧ ∀ j (h : j < xs.length), e.v xs[j] + r j = f j ∧ f j ≤ d

private def innerLeft (n i m j : ℕ) := if j = i then m else if n-m ≤ j then 1 else 0

private theorem inner (i m : ℕ) (hi : i+m < n) (f : ℕ → ℕ)
    (h : Left e n d f (innerLeft n i m) xs) :
    Check e d (fullRefreshInnerM e.base i m xs) (Left e n d f (fun _ => 0)) := by
  induction m generalizing xs with
  | zero =>
    rw [fullRefreshInnerM]
    refine ret ⟨h.1,fun j hj => ?_⟩
    simpa [innerLeft,show ¬ n ≤ j by rw [← h.1]; omega] using h.2 j hj
  | succ m ih =>
    let j := n - (m+1)
    have li : i < xs.length := by rw [h.1]; omega
    have lj : j < xs.length := by rw [h.1]; unfold j; omega
    have ij : i < j := by unfold j; omega
    have a := h.2 i li
    have b := h.2 j lj
    simp only [innerLeft,↓reduceIte,show j ≠ i by omega,show n-(m+1) ≤ j from le_rfl] at a b
    rw [fullRefreshInnerM,h.1]
    refine (fresh e).bind fun r hr => ?_
    refine (get e xs i li).bind fun x hx => ?_
    refine (xor e x r (by subst x; omega)).bind fun u hu => ?_
    refine (get e xs j lj).bind fun y hy => ?_
    refine (xor e y r (by subst y; omega)).bind fun v hv => ?_
    subst x y
    refine ih (by omega) ⟨by simp [h.1],fun t ht => ?_⟩
    have lt : t < xs.length := by simpa using ht
    have eq := h.2 t lt
    rw [List.getElem_set]
    split
    · subst t
      change e.v v + innerLeft n i m j = f j ∧ f j ≤ d
      rw [innerLeft,ite_eq_right (show j ≠ i by omega),
        ite_eq_right (show ¬ n-m ≤ j by unfold j; omega)]
      omega
    rw [List.getElem_set]
    split
    · subst t
      simp only [innerLeft,↓reduceIte]
      omega
    have same : innerLeft n i m t = innerLeft n i (m+1) t := by
      unfold innerLeft j at *
      split_ifs <;> omega
    rw [same]
    exact eq

private def outerLeft (n m j : ℕ) := if n-m ≤ j then m-1 else 0

private theorem outer (m : ℕ) (hm : m ≤ n) (f : ℕ → ℕ)
    (h : Left e n d f (outerLeft n m) xs) :
    Check e d (fullRefreshOuterM e.base m xs) (Left e n d f (fun _ => 0)) := by
  induction m generalizing xs with
  | zero =>
    rw [fullRefreshOuterM]
    exact ret (by simpa [Left,outerLeft] using h)
  | succ m ih =>
    rw [fullRefreshOuterM,h.1]
    let g := fun j => f j - outerLeft n m j
    have id (j : ℕ) (hj : j < n) : outerLeft n (m+1) j =
        innerLeft n (n-(m+1)) m j + outerLeft n m j := by
      unfold outerLeft innerLeft
      split_ifs <;> omega
    have a : Left e n d g (innerLeft n (n-(m+1)) m) xs := by
      refine ⟨h.1,fun j hj => ?_⟩
      have b := h.2 j hj
      rw [id j (hj.trans_eq h.1)] at b
      unfold g
      omega
    refine (inner _ _ (by omega) g a).bind fun ys hy => ?_
    refine ih (by omega) ⟨hy.1,fun j hj => ?_⟩
    have b := h.2 j (by rw [h.1,← hy.1]; exact hj)
    rw [id j (hj.trans_eq hy.1)] at b
    have c := hy.2 j hj
    simp only [g,Nat.add_zero] at c
    omega

/-- A complete refresh adds exactly n-1 stages for arbitrary incoming depths. -/
theorem refresh (k a : ℕ) (hn : 0 < n) :
    Cert (fullRefresh n k) a (a+(n-1)) (a+(n-1)) := by
  apply certify (fullRefresh_buildOk n k)
  intro e he h
  unfold fullRefreshBody fullRefreshM
  rw [← he,h.len]
  let f := fun i => e.v ((shareIds n 0).getD i 0)+(n-1)
  have init : Left e n (a+(n-1)) f (outerLeft n n) (shareIds n 0) := by
    refine ⟨h.len,fun i hi => ?_⟩
    unfold f
    rw [← List.getElem_eq_getD (h := hi)]
    exact ⟨by simp [outerLeft],Nat.add_le_add_right (h.le (List.getElem_mem hi)) _⟩
  refine (outer n le_rfl f init).bind fun ys hy => ?_
  have out : Rows e n (e.peak ys) ys := ⟨hy.1,rfl⟩
  have eq : e.peak ys = a+(n-1) := by
    have r := indices out hn 0
    have s := indices h hn (n-1)
    have t : (List.range n).map (fun i => e.v (ys.getD i 0)+0) = (List.range n).map f := by
      apply List.map_congr_left
      intro i hi
      have il := (List.mem_range.mp hi).trans_eq hy.1.symm
      rw [← List.getElem_eq_getD (h := il)]
      exact (hy.2 i il).1
    have z := congrArg (List.foldr max 0) t
    rw [List.foldr_map,List.foldr_map] at z
    exact r.symm.trans (z.trans s)
  exact ret ⟨ys,rfl,_,out,eq.ge,eq.le⟩

end Masking.PINIConv.UnitDepth
