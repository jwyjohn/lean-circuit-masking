/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.OneLayerViews
public import Masking.Explore.PINIModQ.Lookup

/-!
# Local functions of a tuple of words

Nested tables implement a function at the maximum input depth. Every
address and every value uses the same observation condition. The sum
of a nonempty list of ring values uses binary local tables.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.OneLayer
open PINIModQ
variable {n k m d : ℕ} {R : Type} [CommRing R] {C : Context k} {p : Block C} {S : Rel C}

/-- Exact number of gates for a local function of m words. -/
def lookupGates (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => 2^k*(lookupGates k m + 8) + (2^k-1)

/-- Compute any function of words covered by one common probe label. -/
def lookup (p : Block C) (hs : Safe C S) (m : ℕ) (f : (Fin m → BitVec k) → BitVec k)
    (x : C.Run → Fin m → BitVec k) (d : Fin m → ℕ)
    (w : ∀ i, Pin p (fun u => x u i) (d i) S) :
    Step p (lookupGates k m) 0 (fun b => Pin b (fun u => f (x u)) (Finset.univ.sup d) S) := by
  induction m generalizing p with
  | zero =>
    let z := Table.lit p hs (f Fin.elim0)
    exact z.give (z.result.cast (fun u => congrArg f (Subsingleton.elim _ _)) (by simp))
  | succ m ih =>
    let y := fun u (j : Fin m) => x u j.succ
    let h := fun j : Fin m => d j.succ
    have dep : max (d 0) (Finset.univ.sup h) = Finset.univ.sup d := by
      rw [Fin.univ_succ,Finset.sup_cons,Finset.sup_map]
      rfl
    let t := tabulate (m := 2^k)
      (f := fun i u => if i = (x u 0).toFin then f (x u) else 0)
      (s := fun _ => S) p (lookupGates k m+8) 0 (Finset.univ.sup d) fun b keep i => by
        let l := ih b (fun a => f (Fin.cons (BitVec.ofFin i) a)) y h
          (fun j => keep (w j.succ))
        let a := Table.select hs (l.keep (keep (w 0))) (BitVec.ofFin i) l.result
        refine (l.follow a).give (a.result.cast ?_ dep)
        intro u
        rw [Lookup.selected (x u 0) (fun v => f (Fin.cons v (y u))) i]
        have he : Fin.cons (x u 0) (y u) = x u := by
          funext j
          cases j using Fin.cases <;> simp [y]
        rw [he]
    let z := Table.collect (a := fun u => (x u 0).toFin) (v := fun u => f (x u))
      (Nat.two_pow_pos k) hs t.result
    exact (t.follow z).cost rfl (by simp)

/-- Gate count of the local addition of two encoded ring elements. -/
def pairCost (k : ℕ) := 2^k*(Lookup.cost k+8)+(2^k-1)

/-- Addition on the word representation of the output ring. -/
def plus (e : R ≃ BitVec k) (x y : BitVec k) := e (e.symm x + e.symm y)

/-- Sum one or more encoded ring elements at the same depth. -/
def sumPin (e : R ≃ BitVec k) (hs : Safe C S) (x : C.Run → Fin m → R)
    (w : ∀ i, Pin p (fun u => e (x u i)) d S) (hm : 0 < m) :
    Step p ((m-1)*pairCost k) 0 (fun b => Pin b (fun u => e (∑ i, x u i)) d S) := by
  induction m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m ih =>
    cases m with
    | zero =>
      exact (stay p (F := fun b => Pin b (fun u => e (∑ i, x u i)) d S)
        ((w 0).cast (by simp) rfl)).cost (by simp) rfl
    | succ m =>
      let t := ih (fun u i => x u i.succ) (fun i => w i.succ) (by omega)
      let z := Lookup.binary (plus e) hs (t.keep (w 0)) t.result
      let q := t.follow z
      exact (q.cost (a := (m+2-1)*pairCost k) (by simp [pairCost,Nat.succ_mul]) rfl).give
        (z.result.cast (by intro u; simp [plus,Fin.sum_univ_succ (x u)]) rfl)

end Masking.PINIMixed.Pipeline.OneLayer
