/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.OneLayerLookup

/-!
# The two kinds of registered messages for a point function

The address logic reads one data input and its own mask row. The
coefficient logic reads one mask per input and the pads of one term.
It uses no data inputs. The registers isolate both kinds of logic.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.OneLayer
variable {n k d : ℕ} {R : Type} [CommRing R] {C : Context k} {p : Block C}

/-- The ambient data, tape, depth allowance and safety certificates. -/
structure Args (n : ℕ) (R : Type) [CommRing R] (C : Context k) (d : ℕ) where
  /-- Word representation of the output ring. -/
  e : R ≃ BitVec k
  /-- Distinguished output. -/
  o : Fin n
  /-- Target value. -/
  z : R
  /-- Target input tuple. -/
  v : Fin n → BitVec k
  /-- Input tuple in a run of the enclosing program. -/
  x : C.Run → Fin n → BitVec k
  /-- Independent word tape. -/
  a : C.Run → Tape k (words n)
  /-- Incoming cone certificates. -/
  s : Fin n → Rel C
  /-- Room for one stage. -/
  depth : d+1 ≤ C.limit
  /-- Safety of the three categories of views. -/
  safe : ∀ l, Safe C (fun u w => s (need o l) u w ∧
    see o z v l (x u) (unpack e n (a u)) (x w) (unpack e n (a w)))

namespace Args
variable (F : Args n R C d)

/-- The matrices read from the flat tape. -/
def coins (u : C.Run) := unpack F.e n (F.a u)

/-- A full observation condition, including incoming cones. -/
def rel (l : Label n) : Rel C :=
  fun u w => F.s (need F.o l) u w ∧ see F.o F.z F.v l (F.x u) (F.coins u) (F.x w) (F.coins w)

/-- The encoded residual of one input. -/
def addr (i : Fin n) (u : C.Run) := F.e (address F.v (F.x u) (F.coins u) i)

/-- The encoded masked coefficient of one term. -/
def msg (t : Fin (terms n)) (u : C.Run) := F.e (message F.o F.z (F.coins u) t)

/-- Pin certificates for the primary tape wires. -/
abbrev TapePins (p : Block C) := ∀ j, Pin p (fun u => F.a u j) 0
  (fun u w => F.a u j = F.a w j)

/-- Register an input indicator after subtracting its whole mask row. -/
def send (i : Fin n) (x : Pin p (fun u => F.x u i) d (F.s i)) (a : F.TapePins p) :
    Step p (lookupGates k (n+1)+1) 1 (fun b => Pin b (F.addr i) (d+1)
      (fun u w => F.addr i u = F.addr i w)) := by
  let y : C.Run → Fin (n+1) → BitVec k :=
    fun u => Fin.cons (F.x u i) (fun j => F.a u (maskPort i j))
  let h : Fin (n+1) → ℕ := Fin.cons d (fun _ => 0)
  let f := fun w : Fin (n+1) → BitVec k =>
    F.e ((if w 0 = F.v i then 1 else 0) - ∑ j : Fin n, F.e.symm (w j.succ))
  have pins : ∀ j, Pin p (fun u => y u j) (h j) (F.rel (.sender i)) := by
    intro j
    cases j using Fin.cases with
    | zero => exact x.use fun _ _ he => he.1
    | succ j =>
      simp only [y,h,Fin.cons_succ]
      exact (a (maskPort i j)).use fun _ _ he => F.e.symm.injective (congrFun he.2 j)
  have hd : Finset.univ.sup h = d := by
    rw [Fin.univ_succ,Finset.sup_cons,Finset.sup_map]
    simp [h,Function.comp_def]
  let t := lookup p (F.safe (.sender i)) _ f y h pins
  have eq (u) : f (y u) = F.addr i u := by
    simp only [f,y,Fin.cons_zero,Fin.cons_succ]
    rfl
  exact t.follow (reg (t.result.cast eq hd) F.depth)

/-- Mask a private coefficient and register it. The precomputation has depth zero. -/
def prepare (t : Fin (terms n)) (a : F.TapePins p) :
    Step p (lookupGates k (n+n)+1) 1 (fun b => Pin b (F.msg t) 1
      (fun u w => F.msg t u = F.msg t w)) := by
  let j := fun i => col F.o (digit t i)
  let y := fun u => Fin.append (fun i => F.a u (maskPort i (j i))) (fun i => F.a u (padPort t i))
  let f := fun w : Fin (n+n) → BitVec k =>
    F.e (F.z * (∏ i : Fin n, privateFactor (F.e.symm (w (Fin.castAdd n i))) (digit t i)) -
      ∑ i : Fin n, F.e.symm (w (Fin.natAdd n i)))
  have pins : ∀ i, Pin p (fun u => y u i) 0 (F.rel (.prep t)) := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [y,Fin.append_left]
      exact (a _).use fun _ _ he => F.e.symm.injective (he.2.1 i)
    | right i =>
      simp only [y,Fin.append_right]
      exact (a _).use fun _ _ he => F.e.symm.injective (congrFun he.2.2 i)
  let l := lookup p (F.safe (.prep t)) _ f y (fun _ => 0) pins
  have eq (u) : f (y u) = F.msg t u := by
    simp only [f,y,Fin.append_left,Fin.append_right]
    rfl
  have hd := F.depth
  exact l.follow (reg (l.result.cast eq (e := 0) (by simp)) (by omega))

end Args
end Masking.PINIMixed.Pipeline.OneLayer
