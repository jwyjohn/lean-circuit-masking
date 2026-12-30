/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitProduct

/-!
# Gate depth of the prefix computation

The generate state passes through a shift, one whole product and one XOR
in each round. The propagate state can pass through two products.
-/

@[expose] public section

namespace Masking.PINIConv.UnitDepth

open Depth (Env Rows peak_le)
open PINIJoined PINIModQ

variable {k N n a b d : ℕ} {e : Env k N} {xs ys : List WireId}

/-- Restrict through a generate update. -/
instance (base i : ℕ) (xs ys : List WireId) :
    Back (ksGenM (k := k) (inputCount := N) base i xs ys) := by
  unfold ksGenM; infer_instance

/-- Restrict through the compact propagate update. -/
instance (base i : ℕ) (xs : List WireId) :
    Back (compactPropM (k := k) (N := N) base i xs) := by
  unfold compactPropM; infer_instance

/-- Restrict through the remaining compact rounds. -/
instance (base i m : ℕ) (xs ys : List WireId) :
    Back (compactLoopM (k := k) (N := N) base m i xs ys) := by
  induction m generalizing i xs ys with
  | zero => rw [compactLoopM]; infer_instance
  | succ m ih => rw [compactLoopM]; infer_instance

/-- Restrict through the compact prefix addition. -/
instance (base : ℕ) (xs ys : List WireId) :
    Back (prefixM (k := k) (N := N) base xs ys) := by
  unfold prefixM; infer_instance

/-- Restrict through the initial sparse propagate word. -/
instance (m : ℕ) (xs ys : List WireId) :
    Back (Direct.propagate (k := k) (N := N) m xs ys) := by
  unfold Direct.propagate; infer_instance

/-- The generate path crosses all n gates in the diagonal row. -/
theorem gen (i : ℕ) (p : Rows e n a xs) (g : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + (2*n+5) ≤ d) :
    Check e d (ksGenM e.base i xs ys) (Range e n (b+(n+2)) (max a b+(2*n+5))) := by
  unfold ksGenM
  refine (shifts i g hn (by omega)).bind fun hs h => ?_
  refine (mul p h hn (by omega)).bind fun us u => ?_
  obtain ⟨c,r,l,t⟩ := u
  exact (xors g r hn (d := d) (by omega)).post fun _ w => ⟨_,w,by omega,by omega⟩

/-- Bounds after all full rounds and the last generate update. -/
def Last (e : Env k N) (n m a b : ℕ) :=
  Range e n (b+(n+2)*(m+1)) (max a b+(2*n+5)*(m+1))

/-- The compact loop has linear depth in the product of rounds and shares. -/
theorem compact_loop (m i : ℕ) (p : Rows e n a xs) (g : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + (2*n+5)*(m+1) ≤ d) :
    Check e d (compactLoopM e.base m i xs ys) (Last e n m a b) := by
  induction m generalizing i a b xs ys with
  | zero =>
    rw [compactLoopM]
    simpa [Last] using gen i p g hn (d := d) (by simpa using hd)
  | succ m ih =>
    rw [compactLoopM]
    rw [Nat.mul_succ] at hd
    refine (gen i p g hn (by omega)).bind fun gs' g' => ?_
    obtain ⟨v,rv,lv,uv⟩ := g'
    have step : Check e d (compactPropM e.base i xs) (Range e n (a+n+n) (a+n+n+2)) := by
      unfold compactPropM
      refine (shifts i p hn (by omega)).bind fun qs q => ?_
      refine (row_refresh q hn (by omega)).bind fun rs r => ?_
      have eq : max a (a+1+(n-1)) = a+n := by omega
      simpa only [eq] using mul p r hn (d := d) (by omega)
    refine step.bind fun ps' p' => ?_
    obtain ⟨w,rw',lw,uw⟩ := p'
    refine (ih (2*i) rw' rv (by omega)).post fun _ h => ?_
    obtain ⟨c,r,l,u⟩ := h
    unfold Last
    rw [Nat.mul_succ (n+2) (m+1),Nat.mul_succ (2*n+5) (m+1)]
    exact ⟨c,r,by omega,by omega⟩

/-- Lower increment of a complete addition. -/
def lower (n k : ℕ) := (n+2)*(ksRounds k+1)

/-- Upper increment of a complete addition. -/
def upper (n k : ℕ) := n+4+(2*n+5)*ksRounds k

/-- Combine two input lists with the initial propagate and the given loop. -/
theorem addition {init : BuildM (wordSignature k) N (List WireId)}
    (loop : List WireId → List WireId → BuildM (wordSignature k) N (List WireId))
    [∀ x y, Back (loop x y)]
    (x : Rows e n a xs) (y : Rows e n b ys) (hn : 0 < n)
    (hd : max a b + upper n k ≤ d)
    (hp : Check e d init (Range e n 0 (max a b+1)))
    (hl : ∀ {u v : ℕ} {ps gs}, Rows e n u ps → Rows e n v gs →
      max u v + (2*n+5)*ksRounds k ≤ d →
      Check e d (loop ps gs) (Last e n (ksRounds k-1) u v)) :
    Check e d (do
      let ps ← init
      let gs ← iswMulM e.base xs ys
      let ds ← loop ps gs
      let cs ← shlSharesByM 1 ds
      xorSharesM ps cs) (Range e n (max a b+lower n k) (max a b+upper n k)) := by
  unfold upper lower at *
  refine hp.bind fun ps p => ?_
  obtain ⟨u,rp,_,up⟩ := p
  refine (mul x y hn (by omega)).bind fun gs g => ?_
  obtain ⟨v,rg,lg,ug⟩ := g
  refine (hl rp rg (by omega)).bind fun ds h => ?_
  unfold Last at h
  rw [Nat.sub_add_cancel (one_le_ksRounds k)] at h
  obtain ⟨w,rw',lw,uw⟩ := h
  refine (shifts 1 rw' hn (by omega)).bind fun cs c => ?_
  rw [Nat.mul_succ]
  exact (xors rp c hn (d := d) (by omega)).post fun _ z => ⟨_,z,by omega,by omega⟩

/-- Unit depth interval for either direct core at a nontrivial split. -/
theorem direct {op : Direct.Core k} (kind : op = Direct.dense k ∨ op = Direct.sparse k)
    (m : ℕ) (hm : m < n) (x : Rows e n a xs) (y : Rows e n b ys)
    (hd : max a b + upper n k ≤ d) :
    Check e d (op.run e.base m xs ys) (Range e n (max a b+lower n k) (max a b+upper n k)) := by
  have hn : 0 < n := by omega
  have hl : ∀ {u v : ℕ} {ps gs}, Rows e n u ps → Rows e n v gs →
      max u v + (2*n+5)*ksRounds k ≤ d →
      Check e d (compactLoopM e.base (ksRounds k-1) 1 ps gs) (Last e n (ksRounds k-1) u v) :=
    fun p g h => compact_loop _ _ p g hn (by rw [Nat.sub_add_cancel (one_le_ksRounds k)]; exact h)
  have h : max a b + 1 ≤ d := by unfold upper at hd; omega
  rcases kind with rfl | rfl
  · exact addition _ x y hn hd ((xors x y hn h).post fun _ r => ⟨_,r,Nat.zero_le _,le_rfl⟩) hl
  refine addition (init := Direct.propagate m xs ys) _ x y hn hd ?_ hl
  have u : Rows e (n-m) (e.peak (xs.drop m)) (xs.drop m) := ⟨by simp [x.len],rfl⟩
  have v : Rows e (n-m) (e.peak (ys.drop m)) (ys.drop m) := ⟨by simp [y.len],rfl⟩
  have l : max (e.peak (xs.take m)) (e.peak (xs.drop m)) = a := by
    rw [← Depth.peak_append,List.take_append_drop,x.eq]
  have r : e.peak (ys.drop m) ≤ b := peak_le.mpr fun _ i => y.le (List.mem_of_mem_drop i)
  unfold Direct.propagate
  refine (xors u v (by omega) (by omega)).bind fun zs z => ?_
  exact ret ⟨_,⟨by rw [List.length_append,List.length_take,x.len,z.len]; omega,rfl⟩,
    Nat.zero_le _,by rw [Depth.peak_append,z.eq]; omega⟩

end Masking.PINIConv.UnitDepth
