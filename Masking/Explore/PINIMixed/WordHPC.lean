/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.WordCoupling

/-!
# Word HPC2 with two register stages

Each row registers both input operands. It reuses the first register
for the diagonal and the two terms at each other column. Each product
enters a register before the row XOR. The tape feeds the first stage.
-/

@[expose] public section

namespace Masking.PINIMixed
namespace Pipeline

variable {n k d m : ℕ} {C : Context k}

/-- XOR an indexed family into a wire at the same or a later depth. -/
def foldAt {v : C.Run → BitVec k} {S : Rel C} {p : Block C} {e : ℕ}
    (hs : Safe C S) (x : Pin p v d S) (f : C.Run → Fin m → BitVec k)
    (w : ∀ i, Pin p (fun u => f u i) e S) (he : e ≤ d) :
    Step p m 0 (fun b => Pin b (fun u => v u ^^^ xorSum (f u)) d S) := by
  induction m generalizing p v with
  | zero =>
    exact stay p (x.cast (fun _ => BitVec.xor_zero.symm) rfl)
  | succ m ih =>
    let a := binary .xor hs x (w 0)
    let t := ih (a.result.cast (fun _ => rfl) (max_eq_left he))
      (fun u i => f u i.succ) (fun i => a.keep (w i.succ))
    let y := a.follow t
    refine (y.give (G := fun b => Pin b (fun u => v u ^^^ xorSum (f u)) d S)
      (y.result.cast ?_ rfl)).cost (by omega) rfl
    intro u
    rw [xorSum_succ, ← BitVec.xor_assoc]
    rfl

/-- XOR an indexed family into a wire at the same depth. -/
def foldXor {v : C.Run → BitVec k} {S : Rel C} {p : Block C}
    (hs : Safe C S) (x : Pin p v d S) (f : C.Run → Fin m → BitVec k)
    (w : ∀ i, Pin p (fun u => f u i) d S) :
    Step p m 0 (fun b => Pin b (fun u => v u ^^^ xorSum (f u)) d S) :=
  foldAt hs x f w le_rfl

namespace Product
open HPC2

/-- The inputs of one multiplication inside an arbitrary surrounding circuit. -/
structure Args (n : ℕ) (C : Context k) (d : ℕ) where
  /-- Both input sharings. -/
  x : C.Run → Data n k (Fin 2)
  /-- Independent tape. -/
  a : C.Run → Tape k (pairs n)
  /-- Incoming cone conditions. -/
  s : Fin n → Rel C
  /-- Space for both layers of registers. -/
  depth : d + 2 ≤ C.limit
  /-- The surrounding program supports each label. -/
  safe : ∀ l, Safe C (fun u v => s (need l) u v ∧ see l (x u) (a u) (x v) (a v))

variable (A : Args n C d) {p : Block C}

/-- Condition of one multiplication label in the surrounding circuit. -/
def Args.rel (l : Label n) : Rel C :=
  fun u v => A.s (need l) u v ∧ see l (A.x u) (A.a u) (A.x v) (A.a v)

/-- Emit the eight operations of a cross product before accumulation. -/
def cross (i j : Fin n) (h : i ≠ j)
    (a : Pin p (fun u => A.x u 0 i) (d+1) (A.s i))
    (na : Pin p (fun u => ~~~(A.x u 0 i)) (d+1) (A.s i))
    (b : Pin p (fun u => A.x u 1 j) d (A.s j))
    (r : Pin p (fun u => A.a u (slot i j h)) 0
      (fun u v => A.a u (slot i j h) = A.a v (slot i j h))) :
    Step p 8 4 (fun b => Pin b (fun u => entry (A.x u) (A.a u) i j) (d+2) (A.rel (.out i))) := by
  have hd := A.depth
  let rr := reg r (by omega)
  let l := binary .and (A.safe (.cross i j h false))
    ((rr.keep na).use fun _ _ e => e.1) (rr.result.use fun _ _ e => e.2)
  let lr := reg (l.result.cast (fun _ => rfl) (show max (d+1) 1 = d+1 by omega)) hd
  let L := rr.follow (l.follow lr)
  let v := binary .xor (A.safe (.cross j i h.symm false))
    ((L.keep b).use fun _ _ e => e.1) ((L.keep r).use fun u v e => by
      have eq : A.a u (slot j i h.symm) = A.a v (slot j i h.symm) := e.2
      rwa [slot_swap h] at eq)
  let vr := reg (v.result.cast (fun _ => rfl) (Nat.max_zero d)) (by omega)
  let V := L.follow (v.follow vr)
  let w := binary .and (A.safe (.cross i j h true))
    ((V.keep a).use fun _ _ e => e.1) (V.result.use fun _ _ e => e.2)
  let wr := reg (w.result.cast (fun _ => rfl) (max_self _)) hd
  let W := (v.follow vr).follow (w.follow wr)
  let z := binary .xor (A.safe (.out i))
    ((W.keep L.result).use fun u v e => (parts h (a.same u v e.1) e.2).1)
    (W.result.use fun u v e => (parts h (a.same u v e.1) e.2).2)
  let Z := L.follow (W.follow z)
  refine Z.give (Z.result.cast ?_ (max_self _))
  intro u
  rw [entry, dite_eq_right h]
  exact combine _ _ _

/-- A diagonal product and the other columns in one row. -/
def row (i : Fin n) (x : ∀ l j, Pin p (fun u => A.x u l j) d (A.s j))
    (r : ∀ j, Pin p (fun u => A.a u j) 0 (fun u v => A.a u j = A.a v j)) :
    Step p (5 + 9 * (n-1)) (3 + 4 * (n-1)) (fun b =>
      Pin b (fun u => xorSum (entry (A.x u) (A.a u) i)) (d+2) (A.rel (.out i))) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hd := A.depth
    have hs : Safe C (A.s i) := (A.safe (.out i)).weaken fun _ _ e => e.1
    let a := reg (x 0 i) (by omega)
    let b := reg (a.keep (x 1 i)) (by omega)
    let ab := a.follow b
    let ai := (b.keep a.result).use (T := A.s i) (x 0 i).same
    let t := binary .and hs ai (b.result.use (x 1 i).same)
    let tr := reg (t.result.cast (fun _ => rfl) (max_self _)) hd
    let na := inv hs ((t.follow tr).keep ai)
    let pre := ab.follow (t.follow (tr.follow na))
    let e := Equiv.swap (0 : Fin (m+1)) i
    let j := fun l : Fin m => e l.succ
    have ne (l : Fin m) : i ≠ j l := by
      have h : e 0 = i := Equiv.swap_apply_left _ _
      exact fun eq => Fin.succ_ne_zero l (e.injective (eq.symm.trans h.symm))
    let f := fun u l => entry (A.x u) (A.a u) i (j l)
    let cols := tabulate (f := fun l u => f u l) (s := fun _ => A.rel (.out i))
      pre.next 8 4 (d+2) fun _ keep l =>
        cross A i (j l) (ne l) (keep ((t.follow (tr.follow na)).keep ai))
          (keep na.result) (keep (pre.keep (x 1 (j l)))) (keep (pre.keep (r (slot i (j l) (ne l)))))
    let diag := (na.keep tr.result).use (T := A.rel (.out i)) fun u v h => by
      change (A.x u 0 i &&& A.x u 1 i) = (A.x v 0 i &&& A.x v 1 i)
      rw [(x 0 i).same u v h.1, (x 1 i).same u v h.1]
    let sum := foldXor (A.safe (.out i)) (cols.keep diag) f cols.result
    let z := pre.follow (cols.follow sum)
    refine (z.cost (a := 5 + 9 * (m+1-1)) (b := 3 + 4 * (m+1-1)) (by omega)
      (by omega)).give (z.result.cast ?_ rfl)
    intro u
    rw [← xorSum_comp_equiv _ e, xorSum_succ, Function.comp_apply,
      show e 0 = i from Equiv.swap_apply_left _ _, entry, dite_eq_left rfl]
    rfl

/-- Compile all rows in parallel. -/
def stage (n k : ℕ) : Stage n k (Fin 2) (Fin 1) where
  toModel := model n k
  sim := simulate n k
  build := by
    intro C p d x a s hd inputs tape safe
    let A : Args n C d := ⟨x,a,s,hd,safe⟩
    let t := tabulate (f := fun i u => xorSum (entry (x u) (a u) i))
      (s := fun i => A.rel (.out i)) p (5 + 9 * (n-1)) (3 + 4 * (n-1)) (d+2)
      fun _ keep i => row A i (fun l j => keep (inputs l j)) (fun j => keep (tape j))
    exact t.give fun _ => t.result

end Product
end Pipeline

open Pipeline

/-- A balanced word HPC2 with one independent word per unordered pair. -/
def hpc2Word (n k : ℕ) :
    RegisterCircuit (regSignature (wordSignature k)) (Fin 2) (Fin 1) n n :=
  (Product.stage n k).circuit

/-- The input layout is complete and every output is a program wire. -/
theorem hpc2Word_valid (n k : ℕ) : (hpc2Word n k).WellFormed ∧ (hpc2Word n k).Complete :=
  (Product.stage n k).valid

/-- The row XORs decode to bitwise AND. -/
theorem hpc2Word_implements (n k : ℕ) :
    Implements ((hpc2Word n k).toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0 &&& s 1) := by
  intro x r i
  exact (congrArg xorSum ((Product.stage n k).output x r i)).trans (Product.total x r)

/-- Robust PINI at every order. -/
theorem hpc2Word_isRobustPINI (n k t : ℕ) :
    IsRobustPINI ((hpc2Word n k).toGadget (regInterp (wordInterp k))) (hpc2Word n k).glitchExt t :=
  (Product.stage n k).secure t

/-- With a positive share count, privacy holds through one fewer probes than shares. -/
theorem hpc2Word_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure ((hpc2Word (n+1) k).toGadget (regInterp (wordInterp k)))
      (hpc2Word (n+1) k).glitchExt (xorEncoding (n+1) k) n :=
  (hpc2Word_isRobustPINI (n+1) k n).isRobustProbingSecure (xorEncoding_isPrivate n k)

/-- Exact program costs, including one balancing register on each first operand. -/
theorem hpc2Word_cost (n k : ℕ) :
    (hpc2Word n k).size = n * (5 + 9 * (n - 1)) ∧
    (hpc2Word n k).regCount = n * (3 + 4 * (n - 1)) ∧
    (hpc2Word n k).randCount = n * (n - 1) / 2 ∧
    (hpc2Word n k).depth regCost = if n = 0 then 0 else 2 :=
  (Product.stage n k).cost fun h => by subst n; rfl

end Masking.PINIMixed
