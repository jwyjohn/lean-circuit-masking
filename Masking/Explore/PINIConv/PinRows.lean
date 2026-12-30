/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PinHeight

/-!
# Parallel emission and serial accumulation
-/

@[expose] public section

namespace Masking.PINIConv.Heights

open PINIMixed PINIMixed.Pipeline

variable {k g q d m u z : ℕ} {C : Context k} {p : Block C}
  {v : C.Run → BitVec k} {S : Rel C}

/-- Independent rows preserve a common depth bound. -/
theorem tab {f : Fin m → C.Run → BitVec k} {s : Fin m → Rel C}
    (p : Block C) (g q d : ℕ)
    (row : ∀ b, Lift p b → ∀ i, Step b g q (fun r => Pin r (f i) d (s i)))
    (P : Fin m → ℕ → Prop)
    (h : ∀ b (l : Lift p b), Same l → ∀ i, Track (row b l i) u ∧ P i (ht (row b l i).result)) :
    Track (tabulate p g q d row) u ∧ ∀ i, P i (ht ((tabulate p g q d row).result i)) := by
  induction m generalizing p with
  | zero => exact ⟨⟨fun _ => rfl,id⟩,fun i => i.elim0⟩
  | succ m ih =>
    let a := row p (fun x => x) 0
    obtain ⟨ha,pa⟩ := h p (fun x => x) (fun _ => rfl) 0
    let tail := fun (b : Block C) (l : Lift a.next b) (i : Fin m) =>
      row b (fun x => l (a.keep x)) i.succ
    obtain ⟨hb,pb⟩ := ih (f := fun i => f i.succ) (s := fun i => s i.succ) a.next tail
      (fun i => P i.succ) (fun b l hl i =>
        h b (fun x => l (a.keep x)) (fun x => (hl _).trans (ha.old x)) i.succ)
    refine ⟨⟨(ha.follow hb).old,(ha.follow hb).bound⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change P 0 (ht ((tabulate a.next g q d tail).keep a.result))
      rw [hb.old]
      exact pa
    | succ i => exact pb i

/-- The serial XOR path carries the initial height across every column. -/
theorem fold (hs : Safe C S) (x : Pin p v d S) (f : C.Run → Fin m → BitVec k)
    (w : ∀ i, Pin p (fun u => f u i) d S) (hx : ht x ≤ z)
    (hw : ∀ i, ht (w i) ≤ z) (hu : z+m ≤ u) :
    Track (foldXor hs x f w) u ∧ ht x+m ≤ ht (foldXor hs x f w).result ∧
      ht (foldXor hs x f w).result ≤ z+m := by
  induction m generalizing p v z with
  | zero => exact ⟨⟨fun _ => rfl,id⟩,le_rfl,hx⟩
  | succ m ih =>
    let a := binary .xor hs x (w 0)
    have h₀ := hw 0
    have ha : Track a u := binary_ok _ _ _ _ (by omega)
    let y := a.result.cast (f' := fun t => v t ^^^ f t 0) (fun _ => rfl) (max_self _)
    have e : ht y = max (ht x) (ht (w 0))+1 := binary_ht ..
    obtain ⟨hb,lb,ub⟩ := ih (z := z+1) y (fun t i => f t i.succ) (fun i => a.keep (w i.succ))
      (by omega) (fun i => by rw [ha.old]; exact (hw _).trans (Nat.le_succ z)) (by omega)
    refine ⟨⟨(ha.follow hb).old,(ha.follow hb).bound⟩,?_,?_⟩
    · exact le_trans (by rw [e]; omega : ht x+(m+1) ≤ ht y+m) lb
    exact ub.trans (by omega)

/-- A delay contributes no word gates. -/
theorem delay (x : Pin p v d S) (m : ℕ) (hd : d+m ≤ C.limit) (hx : ht x ≤ u) :
    Track (delayPin x m hd) u ∧ ht (delayPin x m hd).result = ht x := by
  induction m with
  | zero => exact ⟨⟨fun _ => rfl,id⟩,rfl⟩
  | succ m ih =>
    obtain ⟨h,e⟩ := ih (by omega)
    have r := reg_ok _ hd (e.le.trans hx)
    exact ⟨⟨(h.follow r).old,(h.follow r).bound⟩,(reg_ht _ hd).trans e⟩

end Masking.PINIConv.Heights
