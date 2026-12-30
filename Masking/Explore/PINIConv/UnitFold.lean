/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitTree

/-!
# Unit depth of the shrinking recombination

The last share passes through all mask XORs. Each of the remaining
shares passes through only one before the next recursive call.
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Depth (Env Rows peak_cons)

variable {k N n a d : ℕ} {e : Env k N} {xs : List WireId}

private def pair (e : Env k N) (b : List WireId × WireId) (x : WireId) :
    BuildM (wordSignature k) N (List WireId × WireId) := do
  let r ← freshRand e.base
  let y ← Word.xor x r
  let z ← Word.xor b.2 r
  pure (b.1 ++ [y], z)

private instance (e : Env k N) (b : List WireId × WireId) (x : WireId) :
    Back (pair e b x) := by unfold pair; infer_instance

private theorem accumulate (e : Env k N) (xs : List WireId) (b : List WireId × WireId)
    (h : e.peak xs + 1 ≤ d) (l : e.v b.2 + xs.length ≤ d) :
    Check e d (xs.foldlM (pair e) b) (fun u =>
      u.1.length = b.1.length + xs.length ∧
      max (e.peak b.1) (e.peak xs) ≤ e.peak u.1 ∧
      e.peak u.1 ≤ max (e.peak b.1) (e.peak xs+1) ∧ e.v u.2 = e.v b.2+xs.length) := by
  induction xs generalizing b with
  | nil => rw [List.foldlM_nil]; exact ret (by simp)
  | cons x xs ih =>
    rw [List.foldlM_cons]
    rw [peak_cons] at h
    rw [List.length_cons] at l
    have hp : Check e d (pair e b x) (fun u => u.1.length = b.1.length + 1 ∧
        e.peak u.1 = max (e.peak b.1) (e.v x+1) ∧ e.v u.2 = e.v b.2+1) := by
      unfold pair
      refine (fresh e).bind fun r hr => ?_
      refine (xor e x r (by omega)).bind fun y hy => ?_
      refine (xor e b.2 r (by omega)).bind fun z hz => ?_
      exact ret (by simp [hy,hz,hr])
    refine hp.bind fun u hu => ?_
    refine (ih u (by omega) (by omega)).post fun v hv => ?_
    simp only [List.length_cons, peak_cons]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Restrict through the refresh of the last position. -/
instance (base : ℕ) (xs : List WireId) :
    Back (refreshLastM (k := k) (inputCount := N) base xs) := by
  unfold refreshLastM
  split <;> infer_instance

private theorem last (h : Rows e (n+2) a xs) (hd : a+(n+1) ≤ d) :
    Check e d (refreshLastM e.base xs) (fun ys =>
      ∃ us z, ys = us ++ [z] ∧ us.length = n+1 ∧ a ≤ max (e.peak us) (e.v z) ∧
        e.peak us ≤ a+1 ∧ e.v z ≤ a+(n+1)) := by
  have hne : xs ≠ [] := by intro he; have := h.len; simp [he] at this
  obtain ⟨ys,z,rfl⟩ : ∃ ys z, xs = ys ++ [z] := ⟨_,_,(List.dropLast_append_getLast hne).symm⟩
  have l : ys.length = n+1 := by simpa using h.len
  have q : max (e.peak ys) (e.v z) = a := by simpa using h.eq
  unfold refreshLastM
  simp only [List.getLast?_concat, List.dropLast_concat]
  refine (accumulate e ys ([],z) (d := d) (by omega) (by simp; omega)).bind fun u hu => ?_
  simp only [List.length_nil,Depth.peak_nil,Nat.zero_add] at hu
  exact ret ⟨_,_,rfl,by omega,by omega,by omega,by omega⟩

/-- Restrict through the final bare XOR. -/
instance (base : ℕ) (xs : List WireId) : Back (recombineM (k := k) (N := N) base 0 xs) := by
  rw [recombineM]; infer_instance

/-- Restrict through the shrinking recombination. -/
instance (base m : ℕ) (xs : List WireId) : Back (Direct.fold (k := k) (N := N) base m xs) := by
  induction m generalizing xs with
  | zero => rw [Direct.fold]; infer_instance
  | succ m ih => rw [Direct.fold]; split <;> infer_instance

private theorem all_xor (e : Env k N) (x : WireId) (xs : List WireId)
    (h : max (e.v x) (e.peak xs) + xs.length ≤ d) :
    Check e d (xs.foldlM (fun w y => Word.xor w y) x)
      (fun z => max (e.v x) (e.peak xs) ≤ e.v z ∧
        e.v z ≤ max (e.v x) (e.peak xs) + xs.length) := by
  induction xs generalizing x with
  | nil => rw [List.foldlM_nil]; exact ret (by simp)
  | cons y ys ih =>
    rw [List.foldlM_cons]
    rw [peak_cons,List.length_cons] at h ⊢
    refine (xor e x y (by omega)).bind fun w hw => ?_
    exact (ih w (by omega)).post fun _ h => by omega

private theorem bare (h : Rows e (n+1) a xs) (hd : a+2*n ≤ d) :
    Check e d (recombineM e.base 0 xs) (fun w => a ≤ e.v w ∧ e.v w ≤ a+2*n) := by
  cases xs with
  | nil => have := h.len; simp at this
  | cons x xs =>
    rw [recombineM]
    refine (get e (x::xs) 0 (by simp)).bind fun y hy => ?_
    have eq : max (e.v y) (e.peak xs) = a := by rw [hy]; exact h.eq
    have len : xs.length = n := by simpa using h.len
    exact (all_xor e y xs (d := d) (by omega)).post fun _ t => by omega

/-- The shrinking fold adds at most two gate layers per removed share. -/
theorem recombine (h : Rows e (n+1) a xs) (hd : a+2*n ≤ d) :
    Check e d (Direct.fold e.base n xs) (fun w => a ≤ e.v w ∧ e.v w ≤ a+2*n) := by
  induction n generalizing xs a with
  | zero => rw [Direct.fold]; exact bare h hd
  | succ n ih =>
    rw [Direct.fold]
    split
    · exact bare h hd
    refine (last h (by omega)).bind fun ys hy => ?_
    obtain ⟨us,z,rfl,len,lo,up,uz⟩ := hy
    have lt : n+1 < (us ++ [z]).length := by simp [len]
    refine (get e _ (n+1) lt).bind fun b hb => ?_
    have eq : b = z := by rw [hb,List.getElem_append_right (by omega)]; simp [len]
    have take : (us ++ [z]).take (n+1) = us := by rw [← len,List.take_left]
    rw [take,eq]
    refine (ih ⟨len,rfl⟩ (by omega)).bind fun w hw => ?_
    exact (xor e w z (d := d) (by omega)).post fun _ t => by omega

end Masking.PINIConv.UnitDepth
