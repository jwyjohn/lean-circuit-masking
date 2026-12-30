/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisterLower

/-!
# A cyclic exchange on three shares of width two

Row i uses its own input and mask, the previous mask and the registered
masked input of the next row. One probe can see this whole view. The
permutation that fixes the view may depend on the row.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Cyclic
open Cslib.Circuits

/-- The high bit of each row accounts for three terms of the carry. -/
def result (x r : Fin 3 → BitVec 2) (i : Fin 3) :=
  let a := x (i+1) ^^^ r (i+1)
  x i ^^^ (((x i &&& a) ^^^ (r (i+2) &&& (r i ^^^ a))) <<< 1)

/-- The two decoding identities use the same correction at width two. -/
theorem correct (x r : Fin 3 → BitVec 2) :
    xorSum (result x r) = ∑ i, x i ∧ (∑ i, result x r i) = xorSum x := by
  have e (a b c d f g : BitVec 2) :
      let y := result ![a,b,c] ![d,f,g]
      y 0 ^^^ (y 1 ^^^ y 2) = a+(b+c) ∧ y 0 + (y 1+y 2) = a ^^^ (b ^^^ c) := by
    revert a b c d f g
    decide
  have vec (z : Fin 3 → BitVec 2) : ![z 0,z 1,z 2] = z := by
    funext i; fin_cases i <;> rfl
  have hz (z : BitVec 2) : z ^^^ 0 = z := by simp
  have h := e (x 0) (x 1) (x 2) (r 0) (r 1) (r 2)
  simp only [xorSum_succ,xorSum_zero,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    hz,vec] at h ⊢
  exact h

/-- Inputs and tape of one execution. -/
abbrev Run := Data 3 2 (Fin 1) × Tape 2 3

/-- The next row sends one masked word. -/
def msg (i : Fin 3) (u : Run) := u.1 0 (i+1) ^^^ u.2 (i+1)

/-- One label covers the sender computation as well as the local decoder. -/
def view (i : Fin 3) (u v : Run) : Prop :=
  u.1 0 i = v.1 0 i ∧ u.2 i = v.2 i ∧ u.2 (i+2) = v.2 (i+2) ∧ msg i u = msg i v

/-- Translating only the next mask matches all signals for the selected row. -/
theorem couple (i : Fin 3) (x y : Data 3 2 (Fin 1)) (h : x 0 i = y 0 i) :
    ∃ e : Equiv.Perm (Tape 2 3), ∀ r, view i (x,r) (y,e r) := by
  let f (r : Tape 2 3) (j : Fin 3) :=
    if j = i+1 then y 0 j ^^^ (x 0 j ^^^ r j) else r j
  have hf : Function.Involutive f := by
    intro r
    funext j
    by_cases hj : j = i+1
    · simp only [f,ite_eq_left hj]
      exact (by decide : ∀ a b c : BitVec 2, a ^^^ (b ^^^ (a ^^^ (b ^^^ c))) = c) _ _ _
    · simp [f,hj]
  refine ⟨hf.toPerm f, fun r => ?_⟩
  have hi := (by decide : ∀ i : Fin 3, i ≠ i+1 ∧ i+2 ≠ i+1) i
  change view i (x,r) (y,f r)
  simp [view,h,f,hi.1,hi.2,msg,← BitVec.xor_assoc]

/-- Standard word port order. -/
def input (u : Run) (j : Fin 6) : BitVec 2 :=
  match stdSrc 1 3 3 j with
  | .inl a => u.1 a.1 a.2
  | .inr q => u.2 q

/-- One possible view per input index. -/
abbrev ctx : Context 2 := ⟨Run,Fin 3,view,6,input,1⟩

/-- All input ports have a local label. -/
def start : Block ctx where
  g := 0
  prog := .empty
  bound := by rintro (i | j); exact Nat.zero_le _; exact j.elim0
  cover := by
    rintro (a | j)
    · change Fin 6 at a
      have get (i : Fin 3) (e : ∀ u v, view i u v → input u a = input v a) :
          Safe ctx (cone ctx .empty (.input a)) := by
        refine ⟨i,fun u v h z hz => ?_⟩
        rw [Finset.mem_singleton.mp hz]
        exact e u v h
      cases hs : stdSrc 1 3 3 a with
      | inl t =>
        apply get t.2
        intro u v h
        simpa [input,hs,Subsingleton.elim t.1 0] using h.1
      | inr j =>
        apply get j
        intro u v h
        simpa [input,hs] using h.2.1
    · exact j.elim0

variable (p : Block ctx)

/-- Input share of the indicated row. -/
def share (i : Fin 3) : Pin p (fun u => u.1 0 i) 0 (view i) :=
  (port (f := fun u : Run => u.1 0 i) p (Fin.castAdd 3 (finProdFinEquiv (0,i) : Fin (1*3)))
    (by intro u; fin_cases i <;> rfl)).use fun _ _ h => h.1

/-- Random word of the indicated row. -/
def mask (i : Fin 3) : Pin p (fun u => u.2 i) 0 (fun u v => u.2 i = v.2 i) :=
  port p (Fin.natAdd 3 i) (by intro u; fin_cases i <;> rfl)

/-- One register and seven combinational gates. -/
def row (i : Fin 3) :
    Step p 8 1 (fun b => Pin b (fun u => result (u.1 0) u.2 i) 1 (view i)) := by
  have safe (j : Fin 3) : Safe ctx (view j) := ⟨j,fun _ _ h => h⟩
  let t := binary .xor (safe (i+1)) (share p (i+1)) ((mask p (i+1)).use fun _ _ h => h.2.1)
  let a := reg t.result (by exact le_rfl)
  let z := a.result.use (T := view i) fun _ _ h => h.2.2.2
  let b := binary .and (safe i) (share a.next i) z
  let c := binary .xor (safe i) ((mask b.next i).use fun _ _ h => h.2.1) (b.keep z)
  let d := binary .and (safe i) ((mask c.next (i+2)).use fun _ _ h => h.2.2.1) c.result
  let e := binary .xor (safe i) ((c.follow d).keep b.result) d.result
  let f := shl 1 (safe i) e.result
  let g := binary .xor (safe i) (share f.next i) f.result
  exact t.follow (a.follow (b.follow (c.follow (d.follow (e.follow (f.follow g))))))

/-- The complete program with a certified cone for every wire. -/
def layout : Step start 24 3 (fun b =>
    ∀ i, Pin b (fun u => result (u.1 0) u.2 i) 1 (view i)) :=
  tabulate (C := ctx) (m := 3) (f := fun i u => result (u.1 0) u.2 i) (s := view)
    start 8 1 1 fun b _ => row b

end Masking.PINIMixed.Pipeline.Cyclic
