/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.OverflowModel
import Mathlib.Tactic.FinCases

/-!
# Four-bit decoding by columns

An arithmetic column gives a parity and a majority. The product
of the majority and the incoming carry contribution is the overflow
bit of the column. It contributes two positions later.
-/

@[expose] public section

namespace Masking.PINILimits.Overflow

open Packing

private abbrev B := BitVec 4
private abbrev I := Fin 3
private abbrev A := Tape (BitVec 2)

private def read (x : H) : Bool := x.val == 8

private theorem read_bit (b : Bool) : read (bit b) = b := by cases b <;> rfl

private theorem repr_bit (x : H) : bit (read x) = x := by
  rcases x with ⟨x,h⟩
  rcases h with rfl | rfl <;> rfl

private theorem read_plus (a b : H) : read (plus a b) = (read a ^^ read b) := by
  rcases a with ⟨x,h⟩
  rcases b with ⟨y,g⟩
  rcases h with rfl | rfl <;> rcases g with rfl | rfl <;> rfl

private theorem read_times (a b : H) : read (times a b) = (read a && read b) := by
  rcases a with ⟨x,h⟩
  rcases b with ⟨y,g⟩
  rcases h with rfl | rfl <;> rcases g with rfl | rfl <;> rfl

private def total (a : I → Bool) := a 0 ^^ (a 1 ^^ a 2)
private def maj (a : I → Bool) := total fun i => a i && a (i+1)

private theorem clear (r : BitVec 2) : total (fun i => mask i r) = false := by
  revert r
  decide

private theorem expand (a b : I → Bool) :
    total (fun i => a i ^^ b i) = (total a ^^ total b) := by
  exact (by decide : ∀ x y z u v w : Bool,
    ((x ^^ u) ^^ ((y ^^ v) ^^ (z ^^ w))) = ((x ^^ (y ^^ z)) ^^ (u ^^ (v ^^ w))))
    (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)

private theorem unmask (a : I → Bool) (r : BitVec 2) :
    total (fun i => mask i r ^^ a i) = total a := by
  rw [expand,clear,Bool.false_xor]

private def step (a l : I → Bool) (i : I) :=
  (((a i ^^ l i) && a (i+1)) ^^ (a i && l (i+1))) ^^ (a i && l i)

private theorem step_sum (a l : I → Bool) :
    total (step a l) = (maj a ^^ (total a && total l)) := by
  obtain ⟨a,b,c,rfl⟩ : ∃ x y z, a = ![x,y,z] :=
    ⟨a 0,a 1,a 2,by funext i; fin_cases i <;> rfl⟩
  obtain ⟨u,v,w,rfl⟩ : ∃ x y z, l = ![x,y,z] :=
    ⟨l 0,l 1,l 2,by funext i; fin_cases i <;> rfl⟩
  revert a b c u v w
  decide +kernel

private def extra (a l : I → Bool) (i : I) :=
  (((a i && l (i+1)) ^^ (l i && a (i+1))) ^^ (a i && l i)) ^^ a i

private theorem extra_sum (a l : I → Bool) :
    total (extra a l) = (total a && (total a ^^ total l)) := by
  obtain ⟨a,b,c,rfl⟩ : ∃ x y z, a = ![x,y,z] :=
    ⟨a 0,a 1,a 2,by funext i; fin_cases i <;> rfl⟩
  obtain ⟨u,v,w,rfl⟩ : ∃ x y z, l = ![x,y,z] :=
    ⟨l 0,l 1,l 2,by funext i; fin_cases i <;> rfl⟩
  revert a b c u v w
  decide +kernel

private def code (l h t : Bool) : B :=
  ((bit l).val >>> 2) ^^^ ((bit h).val >>> 1) ^^^ (bit t).val

private def bits (a : I → B) (i : Nat) (j : I) := (a j).getLsbD i

private def cx (a : I → B) := maj (bits a 0)
private def dx (a : I → B) := maj (bits a 1)
private def hx (a : I → B) := dx a ^^ (total (bits a 1) && cx a)
private def tx (a : I → B) :=
  (maj (bits a 2) ^^ (total (bits a 2) && hx a)) ^^ (dx a && (dx a ^^ hx a))

private def xor3 (a : I → B) := a 0 ^^^ (a 1 ^^^ a 2)

private theorem columns (a : I → B) :
    a 0 + (a 1 + a 2) = xor3 a ^^^ code (cx a) (hx a) (tx a) := by
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, a = ![x,y,z] :=
    ⟨a 0,a 1,a 2,by funext i; fin_cases i <;> rfl⟩
  revert x y z
  decide +kernel

private theorem merge (a : I → B) (l h t : I → Bool) :
    xor3 (fun i => a i ^^^ code (l i) (h i) (t i)) =
      xor3 a ^^^ code (total l) (total h) (total t) := by
  have c : ∀ a b c x y z, code a b c ^^^ code x y z =
      code (a ^^ x) (b ^^ y) (c ^^ z) := by decide
  unfold xor3 total
  rw [← c (l 0),← c (l 1)]
  dsimp only
  ac_rfl

private def applyBits (x : B) (l h t : Bool) := x ^^^ code l h t

private theorem orient : ∀ (d : Bool) (x : B) (l h t : Bool),
    let a := if d then x else applyBits x l h t
    let b := if d then applyBits x l h t else x
    b = a ^^^ code l h t ∧
    read (lowBit x) = a.getLsbD 0 ∧
    read (col 2 d (x,bit l)) = a.getLsbD 1 ∧
    read (col 2 (!d) (x,bit l)) = (a.getLsbD 1 ^^ l) ∧
    read (col 1 d (x,bit h)) = a.getLsbD 2 ∧
    read (col 1 (!d) (x,bit h)) = (a.getLsbD 2 ^^ h) := by decide +kernel

private def top (d : Bool) (z : I → Full) (r : BitVec 2) (i : I) :=
  (lastBit d).val (z i) (project (z (i+1))) (bit (mask i r))

private theorem output_form (d : Bool) (x : I → B) (r : A) (i : I) :
    let z := (layers d).state x r
    result d i x r = applyBits (x i) (read (z i).1.2) (read (z i).2.2)
      (read (top d z r.2.2.2 i)) := by
  dsimp only [applyBits,code]
  rw [repr_bit,repr_bit,repr_bit]
  simp only [← BitVec.xor_assoc]
  rfl

private theorem shift3 : ∀ x y z w : Bool,
    (((x ^^ y) ^^ z) ^^ w) = (x ^^ ((y ^^ z) ^^ w)) := by decide

private theorem cycle (d : Bool) (x : I → B) (r : A) :
    let y := fun i => result d i x r
    let a := if d then x else y
    let b := if d then y else x
    a 0 + (a 1 + a 2) = xor3 b := by
  let y := fun i => result d i x r
  let a := if d then x else y
  let b := if d then y else x
  let z := (layers d).state x r
  let l := fun i => read (z i).1.2
  let u := fun i => read (z i).2.1
  let h := fun i => read (z i).2.2
  let t := fun i => read (top d z r.2.2.2 i)
  have look (i : I) :
      b i = a i ^^^ code (l i) (h i) (t i) ∧
      read (lowBit (x i)) = bits a 0 i ∧
      read (col 2 d (z i).1) = bits a 1 i ∧
      read (col 2 (!d) (z i).1) = (bits a 1 i ^^ l i) ∧
      read (here d (z i)) = bits a 2 i ∧
      read (here (!d) (z i)) = (bits a 2 i ^^ h i) := by
    have o := orient d (x i) (l i) (h i) (t i)
    have e : y i = applyBits (x i) (l i) (h i) (t i) := output_form d x r i
    have l' : bit (l i) = (z i).1.2 := repr_bit _
    have h' : bit (h i) = (z i).2.2 := repr_bit _
    rw [← e,l',h'] at o
    simp only [bits,a,b,ite_apply]
    exact o
  have el : total l = cx a := by
    have row (i : I) : l i = (mask i r.1 ^^ (bits a 0 i && bits a 0 (i+1))) := by
      change read (mux (bit (mask i r.1)) (lowBit (x i)) (lowBit (x (i+1)))) = _
      rw [mux_eq,read_plus,read_bit,read_times,(look i).2.1,(look (i+1)).2.1]
    rw [funext row,unmask]
    rfl
  have eu : total u = dx a := by
    have row (i : I) : u i = (mask i r.2.1 ^^ (bits a 1 i && bits a 1 (i+1))) := by
      change read (mux (bit (mask i r.2.1)) (col 2 d (z i).1) (col 2 d (z (i+1)).1)) = _
      rw [mux_eq,read_plus,read_bit,read_times,(look i).2.2.1,(look (i+1)).2.2.1]
    rw [funext row,unmask]
    rfl
  have eh : total h = hx a := by
    have row (i : I) : h i = (mask i r.2.2.1 ^^ step (bits a 1) l i) := by
      change read (plus (mux (mux (bit (mask i r.2.2.1)) (col 2 (!d) (z i).1)
        (col 2 d (z (i+1)).1)) (col 2 d (z i).1) (z (i+1)).1.2)
          (times (col 2 d (z i).1) (z i).1.2)) = _
      simp only [mux_eq,read_plus,read_times,read_bit,(look i).2.2.2.1,
        (look i).2.2.1,(look (i+1)).2.2.1]
      exact shift3 _ _ _ _
    rw [funext row,unmask,step_sum,el]
    rfl
  have et : total t = tx a := by
    have row (i : I) : t i = (mask i r.2.2.2 ^^ (step (bits a 2) h i ^^ extra u h i)) := by
      change read (plus (plus (mux (mux (plus
        (mux (mux (bit (mask i r.2.2.2)) (here (!d) (z i)) (here d (z (i+1))))
          (here d (z i)) (z (i+1)).2.2)
        (times (here d (z i)) (z i).2.2)) (z i).2.1 (z (i+1)).2.2)
          (z i).2.2 (z (i+1)).2.1)
        (times (z i).2.1 (z i).2.2)) (z i).2.1) = _
      simp only [mux_eq,read_plus,read_times,read_bit,(look i).2.2.2.2.2,
        (look i).2.2.2.2.1,(look (i+1)).2.2.2.2.1]
      simp only [step,extra,h,u,Bool.xor_assoc]
    rw [funext row,unmask,expand,step_sum,extra_sum,eu,eh]
    rfl
  change a 0 + (a 1 + a 2) = xor3 b
  rw [funext (fun i => (look i).1),merge,el,eh,et,columns]

/-- The arithmetic sum equals the Boolean XOR on every input and every tape. -/
theorem decode (d : Bool) (x : Fin 3 → BitVec 4) (r : Tape (BitVec 2)) :
    let y := fun i => result d i x r
    (if d then y 0 ^^^ (y 1 ^^^ y 2) else y 0 + (y 1 + y 2)) =
      (if d then x 0 + (x 1 + x 2) else x 0 ^^^ (x 1 ^^^ x 2)) := by
  cases d
  · exact cycle false x r
  · exact (cycle true x r).symm

/-- All three corrections leave the low bit of the input word unchanged. -/
theorem result_low (d : Bool) (x : Fin 3 → BitVec 4) (r : Tape (BitVec 2)) (i : Fin 3) :
    (result d i x r).getLsbD 0 = (x i).getLsbD 0 := by
  have p : ∀ (a : BitVec 4) (l h t : Bool),
      (applyBits a l h t).getLsbD 0 = a.getLsbD 0 := by decide
  rw [output_form]
  exact p _ _ _ _

end Masking.PINILimits.Overflow
