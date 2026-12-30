/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DepthTree

/-!
# Depth of the mask conversion and the shrinking fold

The XOR fold retains the maximum at every list length. Negating
the independent random masks costs one nonlinear level. The prefix
addition on the converted masks reaches at least that depth.
-/

@[expose] public section

namespace Masking.PINIConv

namespace Depth

open PINIModQ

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
    (h : max (e.peak xs) (e.v b.2) ≤ d) :
    Check e d (xs.foldlM (pair e) b) (fun u =>
      u.1.length = b.1.length + xs.length ∧ e.peak u.1 = max (e.peak b.1) (e.peak xs) ∧
      e.v u.2 = e.v b.2) := by
  induction xs generalizing b with
  | nil => rw [List.foldlM_nil]; exact ret (by simp)
  | cons x xs ih =>
    rw [List.foldlM_cons]
    rw [peak_cons] at h
    have hp : Check e d (pair e b x) (fun u => u.1.length = b.1.length + 1 ∧
        e.peak u.1 = max (e.peak b.1) (e.v x) ∧ e.v u.2 = e.v b.2) := by
      unfold pair
      refine (fresh e).bind fun r hr => ?_
      refine (xor e x r (by omega)).bind fun y hy => ?_
      refine (xor e b.2 r (by omega)).bind fun z hz => ?_
      exact ret (by simp [hy,hz,hr])
    refine hp.bind fun u hu => ?_
    refine (ih u (by omega)).post ?_
    rintro v ⟨l,q,r⟩
    simp only [List.length_cons, peak_cons]
    exact ⟨by omega, by omega, by omega⟩

instance (base : ℕ) (xs : List WireId) :
    Back (refreshLastM (k := k) (inputCount := N) base xs) := by
  unfold refreshLastM
  split <;> infer_instance

private theorem last_refresh (h : Rows e (n+1) a xs) (hd : a ≤ d) :
    Check e d (refreshLastM e.base xs) (Rows e (n+1) a) := by
  have hne : xs ≠ [] := by intro he; have := h.len; simp [he] at this
  obtain ⟨ys,z,rfl⟩ : ∃ ys z, xs = ys ++ [z] := ⟨_,_,(List.dropLast_append_getLast hne).symm⟩
  have l : ys.length = n := by simpa using h.len
  have q : max (e.peak ys) (e.v z) = a := by simpa using h.eq
  unfold refreshLastM
  simp only [List.getLast?_concat, List.dropLast_concat]
  refine (accumulate e ys ([],z) (d := d) (by simp [q,hd])).bind fun u hu => ?_
  exact ret ⟨by simp [hu.1,l], by simp [hu.2.1,hu.2.2,q]⟩

instance (base : ℕ) (xs : List WireId) : Back (recombineM (k := k) (N := N) base 0 xs) := by
  rw [recombineM]; infer_instance

instance (base m : ℕ) (xs : List WireId) : Back (Direct.fold (k := k) (N := N) base m xs) := by
  induction m generalizing xs with
  | zero => rw [Direct.fold]; infer_instance
  | succ m ih => rw [Direct.fold]; split <;> infer_instance

private theorem bare (h : Rows e (n+1) a xs) (hd : a ≤ d) :
    Check e d (recombineM e.base 0 xs) (fun w => e.v w = a) := by
  cases xs with
  | nil => have := h.len; simp at this
  | cons x xs =>
    rw [recombineM]
    refine (get e (x::xs) 0 (by simp)).bind fun y hy => ?_
    have eq : max (e.v y) (e.peak xs) = a := by rw [hy]; exact h.eq
    exact (fold e y xs (d := d) (eq.le.trans hd)).post fun _ h => h.trans eq

/-- Recombination achieves the input maximum even when some rows are shorter. -/
theorem recombine (h : Rows e (n+1) a xs) (hd : a ≤ d) :
    Check e d (Direct.fold e.base n xs) (fun w => e.v w = a) := by
  induction n generalizing xs a with
  | zero => rw [Direct.fold]; exact bare h hd
  | succ n ih =>
    rw [Direct.fold]
    split
    · exact bare h hd
    refine (last_refresh h hd).bind fun ys hy => ?_
    have lt : n + 1 < ys.length := by rw [hy.len]; omega
    refine (get e ys (n+1) lt).bind fun b hb => ?_
    have len : (ys.take (n+1)).length = n + 1 := by simp [hy.len]
    have eq : max (e.peak (ys.take (n+1))) (e.v b) = a := by
      have drop : ys.drop (n+1) = [b] := by
        rw [hb]
        apply List.ext_getElem
        · simp [hy.len]
        intro i hi hj
        have : i = 0 := by simpa using hj
        subst i; simp [List.getElem_drop]
      have q := congrArg e.peak (List.take_append_drop (n+1) ys)
      simpa [drop,hy.eq] using q
    refine (ih ⟨len,rfl⟩ (by omega)).bind fun w hw => ?_
    exact (xor e w b (d := d) (by omega)).post fun _ h => h.trans (by omega)

instance (base z n : ℕ) (rs xs : List WireId) :
    Back (Direct.addMasks (k := k) (N := N) base z n rs xs) := by
  unfold Direct.addMasks; infer_instance

instance (base z n : ℕ) (xs : List WireId) :
    Back (Direct.convert (k := k) (N := N) base z n xs) := by
  unfold Direct.convert; infer_instance

private theorem fresh_list (e : Env k N) (n : ℕ) :
    Check e d (freshRands e.base n) (Rows e n 0) := by
  intro s h
  have room : e.base + (s.nextRand + n) ≤ N := h.room
  refine ⟨Back.old e s h, le_rfl, fun _ h l => absurd h (not_le_of_gt l), by
    simp [freshRands], Nat.eq_zero_of_le_zero (peak_le.mpr ?_)⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have := List.mem_range.mp hi
  exact (e.rand (e.base + s.nextRand + i) (by omega) (by omega)).le

private theorem negs {z : ℕ} (hz : e.v z = 0) (h : Rows e n 0 xs) (hd : 1 ≤ d) :
    Check e d (xs.mapM (Word.sub z)) (fun ns => ns.length = n ∧ e.peak ns ≤ d) := by
  have t := tabulate e xs (Word.sub z) (fun _ => 1) (fun i hi =>
    sub hz (Nat.eq_zero_of_le_zero (h.le hi)) hd)
  refine t.post fun ns hn => ⟨hn.len.trans h.len, ?_⟩
  rw [hn.eq]
  suffices ∀ l : List WireId, l.foldr (fun _ z => max 1 z) 0 ≤ d from this xs
  intro l
  induction l <;> simp_all

private theorem convert {z : ℕ} (hz : e.v z = 0) (h : Rows e (n+1) 0 xs)
    (hd : d = Nat.clog 2 n * linear k + linear k) :
    Check e d (Direct.convert e.base z n xs) (Rows e (n+1) d) := by
  have step : 1 ≤ linear k := Nat.le_add_left _ _
  unfold Direct.convert
  refine (fresh_list e n).bind fun rs hr => ?_
  refine (negs hz hr (by omega)).bind fun ns hn => ?_
  have a : Check e d (Direct.addMasks e.base z n rs xs) (Rows e (n+1) d) := by
    unfold Direct.addMasks
    refine (first (dense_cert n k) hz hr (n := n+1) (by omega) (by omega)).bind fun ms hm => ?_
    exact (compact_add hm h (by omega) (d := d) (by omega)).post
      fun _ l => ⟨l.len, l.eq.trans (by omega)⟩
  refine a.bind fun ys hy => ?_
  refine (recombine hy le_rfl).bind fun w hw => ?_
  exact ret ⟨by simp [hn.1], by rw [peak_cons,hw,max_eq_left hn.2]⟩

/-- At two or more shares the mask tree has one fewer leaf.
The last addition contributes `linear k` nonlinear layers. -/
def mask (n k : ℕ) :=
  if 2 ≤ n then Nat.clog 2 (n-1) * linear k + linear k else 0

/-- The B2A outputs attain the nonlinear depth of the mask tree and the final adder. -/
theorem mask_cert (n k : ℕ) : Cert (piniRecB2A n k) 0 (mask n k) := by
  apply certify (piniRecB2A_buildOk n k)
  intro e he h
  by_cases hn : 2 ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [piniRecB2ABody, ite_eq_left hn, Nat.add_sub_cancel, ← he]
    refine (const e _).bind fun z hz => ?_
    refine (convert hz h (by rw [mask, ite_eq_left hn,Nat.add_sub_cancel])).bind fun ds hd => ?_
    exact ret ⟨ds,rfl,hd⟩
  rw [piniRecB2ABody, ite_eq_right hn, mask, ite_eq_right hn]
  exact ret ⟨_,rfl,h⟩

end Depth

/-- Exact nonlinear depth of the mask conversion, addition and fold. -/
theorem piniRecB2A_nonlinearDepth (n k : ℕ) :
    (piniRecB2A n k).depth nonlinearCost = Depth.mask n k :=
  (Depth.mask_cert n k).depth

end Masking.PINIConv
