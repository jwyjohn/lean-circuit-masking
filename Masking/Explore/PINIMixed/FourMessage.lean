/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisterMin

/-!
# Two registers for four-bit B2A

The correction is even. Its low bit can therefore carry a second
coefficient. That coefficient affects only the high bit of the result.
-/

@[expose] public section

namespace Masking.PINIMixed
namespace Pipeline.Table.Exchange

open SExpr

/-- Evaluate the even term and the high bit correction at the masked address. -/
def decode4 (p b : SExpr 4 3) : SExpr 4 3 :=
  bin .add (sign (bin .and p (const 14)) b)
    (bin .and (un (.shl 3) p) (bin .xor (un (.shl 3) b) (un (.shl 2) b)))

/-- Two four-bit messages, with a permutation of the pad for every mask. -/
def four : Exchange 4 where
  send :=
    let v := bin .and (inp 0) (inp 1)
    bin .xor (bin .sub (inp 2) (un (.shl 1) v))
      (bin .and (un (.shr 1) v) (const 1))
  inj x r := by
    intro p q h
    let v := x &&& r
    let m := (v >>> 1) &&& 1
    change (p - (v <<< 1)) ^^^ m = (q - (v <<< 1)) ^^^ m at h
    exact (BitVec.sub_left_inj (v <<< 1)).mp ((BitVec.xor_left_inj m).mp h)
  left := bin .sub (bin .xor (inp 0) (inp 2)) (decode4 (inp 1) (inp 2))
  right :=
    let b := bin .xor (inp 0) (inp 1)
    bin .add (decode4 (inp 2) b) (bin .sub (inp 0) b)
  depth := rfl

private def value (p b : BitVec 4) :=
  let e := b &&& 1
  (((p &&& 14) ^^^ -e) + e) + ((p <<< 3) &&& ((b <<< 3) ^^^ (b <<< 2)))

private def send4 (v p : BitVec 4) := (p - (v <<< 1)) ^^^ ((v >>> 1) &&& 1)

private def delta (v b : BitVec 4) := b+b-(v ^^^ b)-(v ^^^ b)

private theorem send_delta : ∀ v p b : BitVec 4,
    value (send4 v p) b - value p b = delta v b := by decide

private theorem xor_delta : ∀ x y r : BitVec 4,
    (x ^^^ y) - (x ^^^ (y ^^^ r)) - (y - (y ^^^ r)) =
      delta (x &&& r) (y ^^^ r) := by decide

/-- The four-bit circuit converts each sharing on every tape. -/
theorem four_implements :
    Implements (four.layout.circuit.toGadget (regInterp (wordInterp 4)))
      (xorEncoding 2 4) (addEncoding 2 (BitVec 4)) (fun s => s) := by
  intro x a i
  change Fin 2 → BitVec 4 at a
  rw [Subsingleton.elim i 0,four.layout.output]
  simp only [addEncoding,xorEncoding,Fin.sum_univ_two,xorSum_two]
  let u := x 0 0
  let y := x 0 1
  let b := y ^^^ a 0
  let v := u &&& a 0
  change (u ^^^ b) - value (a 1) b + (value (send4 v (a 1)) b + (y-b)) = u ^^^ y
  calc
    _ = (u ^^^ b) + (y-b) + (value (send4 v (a 1)) b - value (a 1) b) := by abel
    _ = _ := by rw [send_delta,← xor_delta u y (a 0)]; abel

end Pipeline.Table.Exchange

open Pipeline.Table.Exchange

/-- In registeredCosts for two shares at positive order, four-bit B2A
requires exactly two registers. -/
theorem isLeast_regCount_isRobustPINI_b2a_four (t : ℕ) (ht : 1 ≤ t) :
    IsLeast (registeredCosts 4 t (xorEncoding 2 4) (addEncoding 2 (BitVec 4)) (·.regCount))
      2 := by
  let w := four.layout
  refine ⟨⟨w.circuit,w.wellFormed,rfl,four_implements,w.secure t,w.regCount⟩,?_⟩
  rintro _ ⟨c,_,hm,hi,hp,rfl⟩
  exact two_le_regCount_of_isRobustPINI_b2a c hm (by decide) ht hi hp

end Masking.PINIMixed
