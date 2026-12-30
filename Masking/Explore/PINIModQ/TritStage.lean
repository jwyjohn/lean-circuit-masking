/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.TritRows
public import Masking.Explore.PINIModQ.Lookup

/-!
# Two register stages for the ternary rows

Mask all four candidates of a row with its tape word. Register them
before selection. Register the selected terms again before their XOR.
The last row only needs local gates and two delays.
-/

@[expose] public section

namespace Masking.PINIModQ.TritRows
open PINIMixed PINIMixed.Pipeline

variable {m d : ℕ} {C : Context 2} {p : Pipeline.Block C}

/-- Incoming pins and the certificate for a row request. -/
structure Args (m : ℕ) (C : Context 2) (d : ℕ) where
  /-- Input words. -/
  x : C.Run → Input m
  /-- Independent row masks. -/
  a : C.Run → Tape 2 m
  /-- Incoming cone conditions. -/
  s : Fin (m+1) → Rel C
  /-- Both register stages fit. -/
  limit : d+2 ≤ C.limit
  /-- A label covers the incoming cone and the requested value. -/
  safe : ∀ l : Label m, Safe C (fun u v => s l.1 u v ∧ see l (x u) (a u) (x v) (a v))

variable (F : Args m C d)

/-- The last index permits its incoming cone and all masks. -/
def Args.last : Rel C := fun u v => F.s (Fin.last m) u v ∧ F.a u = F.a v

/-- A table row permits its cone and one masked candidate. -/
def Args.row (i : Fin m) (b : Option (BitVec 2)) : Rel C :=
  fun u v => F.s i.castSucc u v ∧
    item (F.x u) i b ^^^ F.a u i = item (F.x v) i b ^^^ F.a v i

/-- The last label certifies all local computations on the masks. -/
theorem Args.safeLast : Safe C F.last := by
  unfold Args.last
  simpa [see] using F.safe (Fin.last m,none)

/-- The row label certifies the selected word or a public candidate. -/
theorem Args.safeRow (i : Fin m) (b : Option (BitVec 2)) : Safe C (F.row i b) := by
  unfold Args.row
  simpa [see] using F.safe (i.castSucc,b)

/-- Apply the affine map for a fixed candidate in ten word gates. -/
def affine {S : Rel C} {x : C.Run → BitVec 2}
    (v : BitVec 2) (hs : Safe C S) (b : Pin p x d S) :
    Step p 10 0 (fun z => Pin z (fun u => part v (x u)) d S) := by
  let l := Table.unary (.shl 1) hs b
  let r := Table.unary (.shr 1) hs (l.keep b)
  let a := binary .xor hs (r.keep l.result) r.result
  let s := (l.follow r).follow a
  let c := Table.lit s.next hs (v ^^^ Trit.swap v)
  let y := binary .and hs (c.keep s.result) c.result
  let t := (s.follow c).follow y
  let e := Table.lit t.next hs (Trit.swap v)
  let z := binary .and hs (e.keep (t.keep b)) e.result
  let f := e.follow z
  let u := binary .xor hs f.result (f.keep t.result)
  let w := Table.lit u.next hs v
  let h := binary .xor hs w.result (w.keep u.result)
  exact ((((t.follow f).follow u).follow w).follow h).give
    (h.result.cast (fun u => (masks v (x u)).symm) (by omega))

/-- Evaluate one candidate locally, mask it, register it and select it. -/
def candidate (i : Fin m) (j : Fin (2^2))
    (a : Pin p (fun u => F.x u 0 i.castSucc) (d+1) (F.s i.castSucc))
    (b : Pin p (fun u => F.x u 0 (Fin.last m)) d (F.s (Fin.last m)))
    (r : Pin p (fun u => F.a u i) 0 (fun u v => F.a u i = F.a v i)) :
    Step p 21 2 (fun z => Pin z (fun u => if j = (F.x u 0 i.castSucc).toFin then
      item (F.x u) i none ^^^ F.a u i else 0) (d+2) (F.row i none)) := by
  have hd := F.limit
  let v := BitVec.ofFin j
  let t := affine v F.safeLast (b.use fun _ _ e => e.1)
  let u := binary .xor F.safeLast t.result ((t.keep r).use fun _ _ e => congrFun e.2 i)
  let w := reg (u.result.cast (fun _ => rfl) (Nat.max_zero _)) (by omega)
  let g := (t.follow u).follow w
  let l := Table.select (F.safeRow i (some v)) ((g.keep a).use fun _ _ e => e.1) v
    (w.result.use fun _ _ e => e.2)
  let z := reg (l.result.cast (fun _ => rfl) (max_self _)) hd
  have eq (u : C.Run) :
      (if F.x u 0 i.castSucc = v then part v (F.x u 0 (Fin.last m)) ^^^ F.a u i else 0) =
        if j = (F.x u 0 i.castSucc).toFin then item (F.x u) i none ^^^ F.a u i else 0 :=
    Lookup.selected _ (fun b => part b (F.x u 0 (Fin.last m)) ^^^ F.a u i) j
  refine ((g.follow l).follow z).give ((z.result.cast eq rfl).use ?_)
  intro u w he
  exact (eq u).trans (by rw [a.same u w he.1,he.2]; exact (eq w).symm)

/-- One row computes four candidates and XORs their registered selections. -/
def client (i : Fin m)
    (a : Pin p (fun u => F.x u 0 i.castSucc) d (F.s i.castSucc))
    (b : Pin p (fun u => F.x u 0 (Fin.last m)) d (F.s (Fin.last m)))
    (r : Pin p (fun u => F.a u i) 0 (fun u v => F.a u i = F.a v i)) :
    Step p 88 9 (fun z => Pin z (fun u => item (F.x u) i none ^^^ F.a u i) (d+2)
      (F.row i none)) := by
  have hd := F.limit
  let l := reg a (by omega)
  let t := tabulate (m := 2^2) (s := fun _ => F.row i none)
    (f := fun j u => if j = (F.x u 0 i.castSucc).toFin then item (F.x u) i none ^^^ F.a u i else 0)
    l.next 21 2 (d+2) fun _ keep j =>
      candidate F i j (keep (l.result.use a.same)) (keep (l.keep b)) (keep (l.keep r))
  let z := Table.collect (a := fun u => (F.x u 0 i.castSucc).toFin)
    (v := fun u => item (F.x u) i none ^^^ F.a u i) (Nat.two_pow_pos _) (F.safeRow i none) t.result
  exact (l.follow t).follow z

/-- Delay the last input and its mask sum to the common depth. -/
def last (b : Pin p (fun u => F.x u 0 (Fin.last m)) d (F.s (Fin.last m)))
    (r : ∀ i, Pin p (fun u => F.a u i) 0 (fun u v => F.a u i = F.a v i)) :
    Step p (m+2) 2 (fun z => Pin z
      (fun u => F.x u 0 (Fin.last m) ^^^ xorSum (F.a u)) (d+2) F.last) := by
  have hd := F.limit
  let a := foldAt F.safeLast (b.use fun _ _ e => e.1) F.a
    (fun i => (r i).use fun _ _ e => congrFun e.2 i) (Nat.zero_le d)
  let l := reg a.result (by omega)
  let z := reg l.result hd
  exact ((a.follow l).follow z).give (z.result.use (fun u v he =>
    congrArg₂ (· ^^^ ·) (b.same u v he.1) (congrArg xorSum he.2)))

/-- A registered stage for all rows of one ternary addition. -/
def stage (m : ℕ) : Stage (m+1) 2 (Fin 1) (Fin 1) where
  toModel := model m
  sim := simulate m
  build := by
    intro C p d x a s hd inputs tape safe
    let f : Args m C d := ⟨x,a,s,hd,safe⟩
    let t := tabulate (f := fun i u => item (x u) i none ^^^ a u i)
      (s := fun i => f.row i none) p 88 9 (d+2) fun _ keep i =>
        client f i (keep (inputs 0 i.castSucc)) (keep (inputs 0 (Fin.last m))) (keep (tape i))
    let z := last f (t.keep (inputs 0 (Fin.last m))) (fun i => t.keep (tape i))
    refine (t.follow z).give (fun _ j => ?_)
    cases j using Fin.lastCases with
    | last =>
      simp only [model,values,Fin.snoc_last,see,Fin.lastCases_last]
      exact z.result
    | cast i =>
      simp only [model,values,Fin.snoc_castSucc,see,Fin.lastCases_castSucc]
      exact z.keep (t.result i)

/-- The model permits a saturated request inside an adjacent block. -/
theorem stage_refl (m : ℕ) : (stage m).Reflexive := by
  rintro ⟨i,v⟩ x r
  cases i using Fin.lastCases <;> simp [stage,model,see]
  rfl

end Masking.PINIModQ.TritRows
