/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.OneLayerSend

/-!
# One register stage for a shared point function

Each output reads the registered address, the registered coefficients
and its own pads. The decoder sums the contributions in the output ring.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.OneLayer
variable {n k d : ℕ} {R : Type} [CommRing R] {C : Context k} {p : Block C}

/-- Local tables and additions for one output. -/
def rowGates (n k : ℕ) := terms n * lookupGates k (n+2) + (terms n-1)*pairCost k

/-- All address, coefficient and output gates for one point. -/
def pointGates (n k : ℕ) :=
  n*(lookupGates k (n+1)+1) + terms n*(lookupGates k (n+n)+1) + n*rowGates n k

namespace Args
variable (F : Args n R C d)

/-- The registered address and all masked coefficients. -/
structure Bus (p : Block C) where
  /-- The address follows its input by one stage. -/
  addr : ∀ i, Pin p (F.addr i) (d+1) (fun u w => F.addr i u = F.addr i w)
  /-- Coefficients use the independent tape at depth zero. -/
  msg : ∀ t, Pin p (F.msg t) 1 (fun u w => F.msg t u = F.msg t w)

/-- Local evaluation of a term from one pad and the registered signals. -/
def receive (i : Fin n) (t : Fin (terms n)) (a : F.TapePins p) (b : F.Bus p) :
    Step p (lookupGates k (n+2)) 0 (fun q =>
      Pin q (fun u => F.e (part F.o F.z F.v (F.x u) (F.coins u) t i)) (d+1) (F.rel (.row i))) := by
  let y : C.Run → Fin (n+2) → BitVec k := fun u =>
    Fin.cons (F.a u (padPort t i)) (Fin.cons (F.msg t u) (fun j => F.addr j u))
  let h : Fin (n+2) → ℕ := Fin.cons 0 (Fin.cons 1 (fun _ => d+1))
  let f := fun w : Fin (n+2) → BitVec k =>
    F.e ((F.e.symm (w 0) + if i = F.o then F.e.symm (w (Fin.succ 0)) else 0) *
      ∏ j : Fin n, publicFactor (F.e.symm (w j.succ.succ)) (digit t j))
  have pins : ∀ j, Pin p (fun u => y u j) (h j) (F.rel (.row i)) := by
    intro j
    cases j using Fin.cases with
    | zero => exact (a _).use fun _ _ he => F.e.symm.injective (he.2.2.2 t)
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (b.msg t).use fun _ _ he => congrArg F.e (congrFun he.2.2.1 t)
      | succ j =>
        simp only [h,y,Fin.cons_succ]
        exact (b.addr j).use fun _ _ he => congrArg F.e (congrFun he.2.1 j)
  have hd : Finset.univ.sup h = d+1 := by
    have : Nonempty (Fin n) := ⟨F.o⟩
    rw [Fin.univ_succ,Finset.sup_cons,Finset.sup_map,Fin.univ_succ n,
      Finset.sup_cons,Finset.sup_map]
    simp [h,Function.comp_def,Finset.sup_const Finset.univ_nonempty]
  let l := lookup p (F.safe (.row i)) _ f y h pins
  refine l.give (l.result.cast ?_ hd)
  intro u
  simp only [y,f,Fin.cons_succ,Fin.cons_zero,addr,msg,Equiv.symm_apply_apply]
  rfl

/-- Sum all contributions at one output index. -/
def row (i : Fin n) (a : F.TapePins p) (b : F.Bus p) :
    Step p (rowGates n k) 0 (fun q =>
      Pin q (fun u => F.e (output F.o F.z F.v (F.x u) (F.coins u) i)) (d+1) (F.rel (.row i))) := by
  let v := fun u t => part F.o F.z F.v (F.x u) (F.coins u) t i
  let l := tabulate (f := fun t u => F.e (v u t)) (s := fun _ => F.rel (.row i))
    p (lookupGates k (n+2)) 0 (d+1) fun _ keep t =>
      F.receive i t (fun j => keep (a j)) ⟨fun j => keep (b.addr j),fun j => keep (b.msg j)⟩
  let z := sumPin F.e (F.safe (.row i)) v l.result (by unfold terms; positivity)
  exact (l.follow z).cost rfl (by simp)

end Args

/-- The compiled point function uses one register per input and per coefficient. -/
def point (e : R ≃ BitVec k) (o : Fin n) (z : R) (v : Fin n → BitVec k) :
    Stage n k (Fin 1) (Fin 1) where
  toModel := model e o z v (pointGates n k)
  sim := simulate e o z v _
  build := by
    intro C p d x a s hd inputs tape safe
    let F : Args n R C d := ⟨e,o,z,v,fun u => x u 0,a,s,hd,safe⟩
    let A := tabulate (f := F.addr) (s := fun i u w => F.addr i u = F.addr i w)
      p (lookupGates k (n+1)+1) 1 (d+1) fun _ keep i =>
        F.send i (keep (inputs 0 i)) (fun j => keep (tape j))
    let B := tabulate (f := F.msg) (s := fun t u w => F.msg t u = F.msg t w)
      A.next (lookupGates k (n+n)+1) 1 1 fun _ keep t =>
        F.prepare t (fun j => keep (A.keep (tape j)))
    let D := A.follow B
    let O := tabulate (f := fun i u => e (output o z v (F.x u) (F.coins u) i))
      (s := fun i => F.rel (.row i)) D.next (rowGates n k) 0 (d+1) fun _ keep i =>
        F.row i (fun j => keep (D.keep (tape j)))
          ⟨fun j => keep (B.keep (A.result j)),fun t => keep (B.result t)⟩
    exact ((D.follow O).cost (a := pointGates n k) (b := n+terms n) rfl
      (by simp)).give fun _ => O.result

end Masking.PINIMixed.Pipeline.OneLayer
