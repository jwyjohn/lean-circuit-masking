/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Condition
import MaskingTest.Explore.PINILimits.Search

/-!
# Conditioning, one share and the finite search

The examples use kernel reduction. The guards check compiled functions.
-/

namespace MaskingTest.Review.P1b

open Masking Masking.PINILimits MaskingTest.PINISearch MaskingTest.A2BSearch

example : (Condition.fibre (evenMaskB2A 1 2) 1 1).card = 0 ∧
    (Condition.fibre (evenMaskB2A 1 2) 1 0).card = 1 := by decide +kernel

-- The middle column of three arithmetic words with value 3.
example :
    let x := (3 : ℕ)
    let a := x / 2 % 2
    let b := (3 * (x % 2)) / 2
    let carry := (3 * a + b) / 2
    let high := (a*a) ^^^ (a*a) ^^^ (a*a) ^^^ (a*b) ^^^ (a*b) ^^^ (a*b)
    carry = 2 ∧ high = 0 ∧ high = carry % 2 := by decide

private def single : MaskedCircuit (wordSignature 2) (Fin 1) (Fin 1) 1 1 :=
  MaskedCircuit.build 1 1 1 1 0 (pure [[0]])

example (t : ℕ) : single.WellFormed ∧ single.randCount = 0 ∧
    Implements (single.toGadget (wordInterp 2)) (xorEncoding 1 2)
      (addEncoding 1 (BitVec 2)) (fun s => s) ∧ IsPINI (single.toGadget (wordInterp 2)) t := by
  refine ⟨?_,rfl,?_,IsPINI.each_order (MixedPINI.isPINI_zero _) t⟩
  · intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  · unfold Implements
    decide +kernel

private def checkGates (d : Dir) (k m : ℕ) : Bool :=
  let p := PCtx.make d k m
  let ws := p.c.inputs ++ #[p.c.target]
  inputsAgree d k m && (descs k ws.size).all fun op =>
    let f := evalDesc p.c ws op
    f == libTable p.c ws op && lowPlane p.c ws op == f.planes[0]! &&
      partner p (partner p f) == f && locality p f == localityDirect p f

#guard [Dir.a2b, Dir.b2a].all fun d =>
  [(1,0),(1,1),(2,0),(2,1),(2,2),(3,1)].all fun (k,m) => checkGates d k m

-- Every Boolean function on two one-bit shares and a one-bit tape.
#guard [Dir.a2b, Dir.b2a].all fun d =>
  let p := PCtx.make d 1 1
  (List.range 256).all fun bits =>
    let f := Fn.mk' #[bits]
    locality p f == localityDirect p f && partner p (partner p f) == f

end MaskingTest.Review.P1b
