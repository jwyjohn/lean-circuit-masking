/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.PairViews
public import Masking.Explore.PINIMixed.IndexedMarks
public import Masking.Explore.PINIMixed.TableSelect
public import Masking.Explore.PINIMixed.RegisterLower

/-!
# A depth one conversion for at least two shares at width two

The two messages for a pair use the same random word. Each endpoint
registers its incoming message and applies its own map again. The row
XOR retains only the high bit before adding the correction to the input.
-/

@[expose] public section

namespace Masking.PINIMixed
namespace Pipeline.PairViews
open Product (pairs slot slot_swap column column_ne)

variable {n m d : ℕ} {C : Context 2} {p : Block C}

/-- The surrounding stage supplies the input and tape conditions. -/
structure Args (n : ℕ) (C : Context 2) (d : ℕ) where
  /-- One input sharing. -/
  x : C.Run → Data n 2 (Fin 1)
  /-- One word per pair. -/
  a : C.Run → Tape 2 (pairs n)
  /-- Incoming conditions. -/
  s : Fin n → Rel C
  /-- Space for one register. -/
  depth : d+1 ≤ C.limit
  /-- Every transmission and row has a label. -/
  safe : ∀ l : Label n, Safe C (fun u v =>
    s (Sum.elim id Prod.fst l) u v ∧ see l (x u) (a u) (x v) (a v))

variable (A : Args n C d)

/-- The cone at the end of a row. -/
def Args.rel (i : Fin n) : Rel C :=
  fun u v => A.s i u v ∧ see (.inl i) (A.x u) (A.a u) (A.x v) (A.a v)

/-- Five gates per ordered pair, with one register between the maps. -/
def cross (i j : Fin n) (h : i ≠ j)
    (x : Pin p (fun u => A.x u 0 i) d (A.s i)) (y : Pin p (fun u => A.x u 0 j) d (A.s j))
    (r : Pin p (fun u => A.a u (slot i j h)) 0
      (fun u v => A.a u (slot i j h) = A.a v (slot i j h))) :
    Step p 5 1 (fun b => Pin b (fun u => entry (A.x u 0) (A.a u) i j) (d+1) (A.rel i)) := by
  have ho : Safe C (A.rel i) := A.safe (.inl i)
  have hs := A.safe (.inr (j,i))
  let a := x.use (T := A.rel i) fun _ _ e => e.1
  let S := fun u v => A.s j u v ∧ see (.inr (j,i)) (A.x u) (A.a u) (A.x v) (A.a v)
  let b := y.use (T := S) (fun _ _ e => e.1)
  let z := r.use (T := S)
    fun u v e => by simpa only [slot_swap h] using e.2 h.symm
  by_cases lt : i < j
  · let t := binary .xor hs b z
    let u := reg (t.result.cast (fun _ => rfl) (Nat.max_zero _)) A.depth
    let v := t.follow u
    let w := v.result.use (T := A.rel i) fun l m e => by
      simpa only [Bin.eval,msg,ite_eq_left lt] using e.2 j h
    let g := binary .and ho (v.keep a) w
    let f := shl 1 ho g.result
    let q := binary .xor ho ((g.follow f).keep w) f.result
    let c := v.follow (g.follow (f.follow q))
    refine c.give (c.result.cast ?_ (by omega))
    intro l
    rw [entry,dite_eq_right h,msg,ite_eq_right (not_lt_of_ge lt.le),msg,ite_eq_left lt]
    rfl
  · have gt := lt_of_le_of_ne (le_of_not_gt lt) h.symm
    let g := binary .and hs b z
    let f := shl 1 hs g.result
    let t := binary .xor hs ((g.follow f).keep z) f.result
    let u := reg (t.result.cast (fun _ => rfl) (show max 0 (max d 0) = d by omega)) A.depth
    let v := g.follow (f.follow (t.follow u))
    let w := v.result.use (T := A.rel i) fun l m e => by
      simpa only [Bin.eval,msg,ite_eq_right lt] using e.2 j h
    let q := binary .xor ho (v.keep a) w
    let c := v.follow q
    refine c.give (c.result.cast ?_ (by omega))
    intro l
    rw [entry,dite_eq_right h,msg,ite_eq_left gt,msg,ite_eq_right lt]
    rfl

/-- A row combines all its received messages at the same depth. -/
def row (F : Args (m+2) C d) (i : Fin (m+2))
    (x : ∀ j, Pin p (fun u => F.x u 0 j) d (F.s j))
    (r : ∀ j, Pin p (fun u => F.a u j) 0 (fun u v => F.a u j = F.a v j)) :
    Step p (6*(m+1)+2) (m+1) (fun b =>
      Pin b (fun u => result (F.x u 0) (F.a u) i) (d+1) (F.rel i)) := by
  have ho : Safe C (F.rel i) := F.safe (.inl i)
  let f := fun u j => entry (F.x u 0) (F.a u) i (column i j)
  let cols := tabulate (f := fun j u => f u j) (s := fun _ => F.rel i)
    p 5 1 (d+1) fun _ keep j =>
      cross F i (column i j) (column_ne i j) (keep (x i)) (keep (x (column i j)))
        (keep (r (slot i _ (column_ne i j))))
  let sum := foldXor ho (cols.result 0) (fun u j => f u j.succ) (fun j => cols.result j.succ)
  let c := Table.lit sum.next ho 2
  let hi := binary .and ho (c.keep sum.result) c.result
  let v := cols.follow (sum.follow (c.follow hi))
  let out := binary .xor ho ((v.keep (x i)).use fun _ _ e => e.1) v.result
  let z := v.follow out
  refine (z.cost (a := 6*(m+1)+2) (b := m+1) (by omega) (by omega)).give
    (z.result.cast ?_ (by omega))
  intro u
  rw [result,← xorSum_comp_equiv _ (Equiv.swap 0 i),xorSum_succ,Function.comp_apply,
    Equiv.swap_apply_left,entry,dite_eq_left rfl,show ∀ z : BitVec 2, 0 ^^^ z = z by decide,
    xorSum_succ]
  rfl

/-- All rows compute in parallel. -/
def stage (m : ℕ) : Stage (m+2) 2 (Fin 1) (Fin 1) where
  toModel := model (m+2)
  sim := simulate (m+2)
  build := by
    intro C p d x a s hd inputs tape safe
    let F : Args (m+2) C d := ⟨x,a,s,hd,safe⟩
    let t := tabulate (f := fun i u => result (x u 0) (a u) i)
      (s := fun i => F.rel i) p (6*(m+1)+2) (m+1) (d+1)
      fun _ keep i => row F i (fun j => keep (inputs 0 j)) (fun j => keep (tape j))
    exact t.give fun _ => t.result

end Pipeline.PairViews
open Pipeline PairViews RegisterCover

/-- A single program for B2A and A2B on m+2 shares at width two. -/
abbrev pairTwo (m : ℕ) : RegisteredConversion (m+2) 2 :=
  (PairViews.stage m).indexedCircuit

/-- Every source occurs and every output selects a wire. -/
theorem pairTwo_valid (m : ℕ) : (pairTwo m).WellFormed ∧ (pairTwo m).Complete :=
  (PairViews.stage m).valid

/-- Exactly the explicit registers stop the cones. -/
theorem pairTwo_marks (m : ℕ) : (pairTwo m).isReg = isRegGate (pairTwo m).program :=
  Stage.indexMarks_eq _

/-- Each tape gives both decoding identities. -/
theorem pairTwo_implements (m : ℕ) :
    Implements (gadget (pairTwo m)) (xorEncoding (m+2) 2) (addEncoding (m+2) (BitVec 2))
      (fun s => s) ∧
    Implements (gadget (pairTwo m)) (addEncoding (m+2) (BitVec 2)) (xorEncoding (m+2) 2)
      (fun s => s) := by
  constructor <;> intro x a i <;> rw [Subsingleton.elim i 0]
  · exact (congrArg (fun z => ∑ i, z i) ((PairViews.stage m).output x a 0)).trans
      (PairViews.correct (x 0) a).2
  · exact (congrArg xorSum ((PairViews.stage m).output x a 0)).trans
      (PairViews.correct (x 0) a).1

/-- The same registered circuit has robust PINI at every order. -/
theorem pairTwo_isRobustPINI (m t : ℕ) :
    IsRobustPINI (gadget (pairTwo m)) (pairTwo m).glitchExt t := by
  rw [pairTwo,Stage.indexedCircuit_eq]
  exact (PairViews.stage m).secure t

/-- One register per directed transmission and one word per unordered pair. -/
theorem pairTwo_cost (m : ℕ) :
    (pairTwo m).size = (m+2)*(6*(m+1)+2) ∧ (pairTwo m).regCount = (m+2)*(m+1) ∧
    (pairTwo m).randCount = (m+2)*(m+1)/2 ∧ (pairTwo m).depth regCost = 1 := by
  rw [pairTwo,Stage.indexedCircuit_eq]
  have h := (PairViews.stage m).cost (by omega)
  rw [ite_eq_right (by omega : m+2 ≠ 0)] at h
  exact h

/-- Depths for m+2 shares at width two. Require well-formed outputs, matching
marks, correct decoding and robust PINI on the circuit's own glitch extension. -/
def twoDepths (m t : ℕ) (a b : Encoding (m+2) (BitVec 2)) : Set ℕ :=
  {d | ∃ c : RegisteredConversion (m+2) 2, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
    Implements (gadget c) a b (fun s => s) ∧ IsRobustPINI (gadget c) c.glitchExt t ∧
    c.depth regCost = d}

/-- At positive order and width two the minimum in each `twoDepths` set is
one for every share count m+2. -/
theorem pairTwo_minima (m t : ℕ) (ht : 1 ≤ t) :
    IsLeast (twoDepths m t (xorEncoding (m+2) 2) (addEncoding (m+2) (BitVec 2))) 1 ∧
    IsLeast (twoDepths m t (addEncoding (m+2) (BitVec 2)) (xorEncoding (m+2) 2)) 1 := by
  obtain ⟨hb,ha⟩ := pairTwo_implements m
  constructor
  · refine ⟨⟨_,(pairTwo_valid m).1,pairTwo_marks m,hb,pairTwo_isRobustPINI m t,
      (pairTwo_cost m).2.2.2⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact one_le_depth_of_isRobustPINI c hm (by omega) le_rfl ht (.inl hi) hp
  · refine ⟨⟨_,(pairTwo_valid m).1,pairTwo_marks m,ha,pairTwo_isRobustPINI m t,
      (pairTwo_cost m).2.2.2⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact one_le_depth_of_isRobustPINI c hm (by omega) le_rfl ht (.inr hi) hp

end Masking.PINIMixed
