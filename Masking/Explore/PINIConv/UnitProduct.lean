/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitRows

/-!
# Unit depth interval of an ISW product

The diagonal has one AND followed by all the row XORs. The cross terms
can use two more XORs before they enter the same row.
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Depth (Env Rows peak_le)

variable {k N n a b d : ℕ} {e : Env k N} {xs ys : List WireId}

/-- Restrict through the cross terms of an ISW product. -/
instance (base : ℕ) (xs ys : List WireId) (l : List (ℕ × ℕ)) :
    Back (iswPairsM (k := k) (inputCount := N) base xs ys l) := by
  induction l with
  | nil => rw [iswPairsM]; infer_instance
  | cons p l ih => cases p; rw [iswPairsM]; infer_instance

/-- Restrict through an entire ISW product. -/
instance (base : ℕ) (xs ys : List WireId) :
    Back (iswMulM (k := k) (inputCount := N) base xs ys) := by
  unfold iswMulM; infer_instance

private def Entries (e : Env k N) (d : ℕ) (l : List (ℕ × ℕ))
    (t : List ((ℕ × ℕ) × WireId)) :=
  ∀ i j, (i,j) ∈ l ∨ (j,i) ∈ l → ∃ w, t.lookup (i,j) = some w ∧ e.v w ≤ d

private theorem pairs (x : Rows e n a xs) (y : Rows e n b ys)
    (l : List (ℕ × ℕ)) (hl : l ⊆ iswPairs n) :
    Check e (max a b + 3) (iswPairsM e.base xs ys l) (Entries e (max a b + 3) l) := by
  induction l with
  | nil =>
    rw [iswPairsM]
    exact ret (by simp [Entries])
  | cons p l ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨hij,hj⟩ := ISW.mem_pairs.mp (hl (by simp : (i,j) ∈ (i,j) :: l))
    have xi : i < xs.length := by rw [x.len]; omega
    have xj : j < xs.length := by rw [x.len]; omega
    have yi : i < ys.length := by rw [y.len]; omega
    have yj : j < ys.length := by rw [y.len]; omega
    rw [iswPairsM]
    refine (get e xs i xi).bind fun ai hai => ?_
    refine (get e xs j xj).bind fun aj haj => ?_
    refine (get e ys i yi).bind fun bi hbi => ?_
    refine (get e ys j yj).bind fun bj hbj => ?_
    subst ai aj bi bj
    refine (fresh e).bind fun r hr => ?_
    have ht := max_le_max (x.le (List.getElem_mem xi)) (y.le (List.getElem_mem yj))
    have hv := max_le_max (x.le (List.getElem_mem xj)) (y.le (List.getElem_mem yi))
    refine (and e xs[i] ys[j] (by omega)).bind fun t et => ?_
    refine (xor e r t (by omega)).bind fun u eu => ?_
    refine (and e xs[j] ys[i] (by omega)).bind fun v ev => ?_
    refine (xor e u v (by omega)).bind fun w ew => ?_
    refine (ih (List.subset_cons_of_subset _ (List.Subset.refl _) |>.trans hl)).bind
      fun tail h => ?_
    apply ret
    intro s t hs
    by_cases h₁ : (s,t) = (i,j)
    · exact ⟨r,by rw [h₁]; simp,by omega⟩
    have ne₁ : ((s,t) == (i,j)) = false := by simp [h₁]
    by_cases h₂ : (s,t) = (j,i)
    · exact ⟨w,by simp only [List.lookup,ne₁]; rw [h₂]; simp,by omega⟩
    have ne₂ : ((s,t) == (j,i)) = false := by simp [h₂]
    have ne₃ : (t,s) ≠ (i,j) := fun h => h₂ (congrArg Prod.swap h)
    simp only [List.mem_cons,h₁,ne₃,false_or] at hs
    simpa only [List.lookup,ne₁,ne₂,Bool.false_eq_true,↓reduceIte] using h s t hs

private theorem row_data (t : List ((ℕ × ℕ) × WireId)) (i : ℕ) (l : List ℕ)
    (h : ∀ j ∈ l, ∃ w, t.lookup (i,j) = some w ∧ e.v w ≤ d) :
    let r := l.filterMap fun j => t.lookup (i,j)
    r.length = l.length ∧ e.peak r ≤ d := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨w,hw,hv⟩ := h j (by simp)
    obtain ⟨a,b⟩ := ih fun j hj => h _ (by simp [hj])
    simp [hw,a,hv,b]

/-- Each product increases the peak by at least n and at most n + 2. -/
theorem mul (x : Rows e n a xs) (y : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + n + 2 ≤ d) :
    Check e d (iswMulM e.base xs ys) (Range e n (max a b + n) (max a b + n + 2)) := by
  unfold iswMulM
  rw [x.len]
  refine ((pairs x y _ (List.Subset.refl _)).raise (by omega)).bind fun table ht => ?_
  let rs := fun i => ((List.range n).filter (· ≠ i)).filterMap fun j => table.lookup (i,j)
  let v := fun i => max (e.v (xs.getD i 0)) (e.v (ys.getD i 0)) + n
  let f (i : ℕ) : BuildM (wordSignature k) N WireId := do
    let ai ← getWire xs i
    let bi ← getWire ys i
    let c ← Word.and ai bi
    (rs i).foldlM (fun c r => Word.xor c r) c
  have row (i) (hi : i ∈ List.range n) :
      Check e d (f i) (fun w => v i ≤ e.v w ∧ e.v w ≤ max a b + n + 2) := by
    have il := List.mem_range.mp hi
    have hx := il.trans_eq x.len.symm
    have hy := il.trans_eq y.len.symm
    have h : (rs i).length = n-1 ∧ e.peak (rs i) ≤ max a b + 3 := by
      rw [← other_length hi]
      apply row_data
      intro j hj
      simp at hj
      exact ht i j (by rw [ISW.mem_pairs,ISW.mem_pairs]; omega)
    have ub := max_le_max (x.le (List.getElem_mem hx)) (y.le (List.getElem_mem hy))
    unfold f v
    rw [← List.getElem_eq_getD (h := hx), ← List.getElem_eq_getD (h := hy)]
    refine (get e xs i hx).bind fun ai hai => ?_
    refine (get e ys i hy).bind fun bi hbi => ?_
    subst ai bi
    refine (and e xs[i] ys[i] (by omega)).bind fun w hw => ?_
    exact (fold e w (rs i) (by omega)).post fun _ hl => by omega
  have t := tabulate e _ f v row
  rw [List.length_range] at t
  refine t.post fun _ ⟨m,r,l,u⟩ => ⟨m,r,?_,u⟩
  have cmp (w : ℕ → ℕ) (h : ∀ i, w i ≤ v i) (l : List ℕ) :
      l.foldr (fun i z => max (w i) z) 0 ≤ l.foldr (fun i z => max (v i) z) 0 := by
    induction l with
    | nil => exact le_rfl
    | cons i l ih => exact max_le_max (h i) ih
  have h₁ := (cmp (fun i => e.v (xs.getD i 0)+n) (fun _ =>
    Nat.add_le_add_right (le_max_left _ _) _) _).trans l
  have h₂ := (cmp (fun i => e.v (ys.getD i 0)+n) (fun _ =>
    Nat.add_le_add_right (le_max_right _ _) _) _).trans l
  rw [indices x hn] at h₁
  rw [indices y hn] at h₂
  omega

end Masking.PINIConv.UnitDepth
