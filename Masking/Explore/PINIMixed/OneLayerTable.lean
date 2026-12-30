/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.OneLayerStage
public import Masking.Explore.PINIMixed.StageFacts
public import Masking.Explore.PINIMixed.IndexedMarks
public import Masking.Explore.PINIMixed.Robust

/-!
# A depth-one program for an arbitrary word function

The output is shared by addition in any commutative ring in bijection
with the words. One independent point program runs for each input tuple.
All final additions are local to the output index.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.OneLayer
open PINIModQ
variable {n k m : ℕ} {R : Type} [CommRing R]

/-- Decoding by summing the ring elements represented by the words. -/
def decode (e : R ≃ BitVec k) (x : Fin n → BitVec k) := ∑ i, e.symm (x i)

/-- The exact gate count of m parallel point programs followed by local additions. -/
def gates (n k m : ℕ) := m*pointGates n k + (m-1)*(n*pairCost k)

/-- A common depth and the exact resources for a sum of point functions. -/
structure Family (e : R ≃ BitVec k) (f : (Fin n → BitVec k) → R) (m : ℕ) where
  /-- Program implementing the function. -/
  stage : Stage n k (Fin 1) (Fin 1)
  /-- Decoding on any tape. -/
  correct : ∀ x a, decode e (stage.run x a 0) = f (x 0)
  /-- Point gates and local additions. -/
  size : stage.g = gates n k m
  /-- One parallel bank per point. -/
  regs : stage.q = m*(n+terms n)
  /-- Disjoint tapes for all points. -/
  tape : stage.r = m*words n
  /-- Every output passes through a register. -/
  depth : stage.d = 1

/-- A single summand. -/
def single (e : R ≃ BitVec k) (o : Fin n) (z : R) (v : Fin n → BitVec k) :
    Family e (fun x => if x = v then z else 0) 1 := by
  refine ⟨point e o z v,?_,?_,?_,?_,rfl⟩
  · intro x a
    change (∑ i, e.symm (e (output o z v (x 0) (unpack e n a) i))) = _
    simp only [Equiv.symm_apply_apply]
    exact correct ..
  · exact (show pointGates n k = gates n k 1 by simp [gates])
  · exact (Nat.one_mul _).symm
  · exact (Nat.one_mul _).symm

/-- The next summand runs at the same depth with independent coins. -/
def prepend {e : R ≃ BitVec k} {f g : (Fin n → BitVec k) → R}
    (A : Family e f 1) (B : Family e g (m+1)) :
    Family e (fun x => f x+g x) (m+2) := by
  let P := A.stage.fork B.stage pairIdx (A.depth.trans B.depth.symm)
  let J := Lookup.localPair n (plus e)
  refine ⟨P.seq J,?_,?_,?_,?_,?_⟩
  · intro x a
    let t := splitTape A.stage.r B.stage.r (splitTape P.r J.r a).1
    change (∑ i, e.symm (plus e (A.stage.run x t.1 0 i) (B.stage.run x t.2 0 i))) = _
    simp only [plus,Equiv.symm_apply_apply,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (A.correct x t.1) (B.correct x t.2)
  · change A.stage.g+B.stage.g+n*pairCost k = _
    rw [A.size,B.size]
    simp only [gates,Nat.add_sub_cancel,Nat.sub_self,show m+2-1 = m+1 by omega]
    ring
  · change A.stage.q+B.stage.q+n*0 = _
    rw [A.regs,B.regs]
    ring
  · change A.stage.r+B.stage.r+0 = _
    rw [A.tape,B.tape]
    ring
  · exact A.depth

/-- Sum the point functions for a nonempty list of targets. -/
def gather (e : R ≃ BitVec k) (o : Fin n) (f : (Fin n → BitVec k) → R)
    (m : ℕ) (v : Fin m → Fin n → BitVec k) (hm : 0 < m) :
    Family e (fun x => ∑ i, if x = v i then f (v i) else 0) m := by
  induction m with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m ih =>
    cases m with
    | zero =>
      have h : (fun x => ∑ i, if x = v i then f (v i) else 0) =
          (fun x => if x = v 0 then f (v 0) else 0) := by
        funext x
        exact Fin.sum_univ_one _
      rw [h]
      exact single e o _ _
    | succ m =>
      have h : (fun x => ∑ i, if x = v i then f (v i) else 0) =
          (fun x => (if x = v 0 then f (v 0) else 0) +
            ∑ i : Fin (m+1), if x = v i.succ then f (v i.succ) else 0) := by
        funext x
        exact Fin.sum_univ_succ _
      rw [h]
      exact prepend (single e o _ _) (ih (fun i => v i.succ) (by omega))

/-- Number of input tuples. -/
def points (n k : ℕ) := (2^k)^n

/-- Base-2^k enumeration of the input tuples. -/
def enumeration (n k : ℕ) : (Fin n → BitVec k) ≃ Fin (points n k) :=
  (Equiv.arrowCongr (Equiv.refl _) BitVec.equivFin.toEquiv).trans finFunctionFinEquiv

/-- A complete table with one nonzero candidate per input. -/
@[irreducible] def table (e : R ≃ BitVec k) (o : Fin n) (f : (Fin n → BitVec k) → R) :
    Family e f (points n k) := by
  let v := (enumeration n k).symm
  have eq : (fun x => ∑ i, if x = v i then f (v i) else 0) = f := by
    funext x
    obtain ⟨i,rfl⟩ := v.surjective x
    simp only [v.injective.eq_iff]
    simp
  exact Eq.mp (congrArg (fun g => Family e g (points n k)) eq)
    (gather e o f _ v (by unfold points; positivity))

end Masking.PINIMixed.Pipeline.OneLayer
