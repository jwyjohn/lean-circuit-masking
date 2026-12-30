/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.JointMin

/-!
# Three-bit B2A with one tape word and one register layer

The low bit of the tape controls a translation on the other two bits.
The two senders permute the same word. Composing the maps in opposite
orders gives the two high-bit terms of the arithmetic correction.
-/

@[expose] public section

namespace Masking.PINIMixed
namespace Pipeline.Table.Three
open Registered (Val Run Scope Matches localX localY)
open SExpr
open Joint (inputs)

/-- The first sender conditionally subtracts twice each selected tape bit. -/
def alpha (x r : BitVec 3) := r - ((x &&& r) <<< 1)

/-- The second sender flips the low bit, changes the sign of the high
part and translates that part according to the low two input bits. -/
def beta (y r : BitVec 3) :=
  (r ^^^ (y &&& 1) ^^^ ((y <<< 2) &&& (r <<< 1))) + (y &&& 2)

/-- The registered first message. -/
def first : Val 3 1 := fun u => alpha u.x (u.ρ 0)

/-- The registered second message. -/
def second : Val 3 1 := fun u => beta u.y (u.ρ 0)

/-- The first decoder applies alpha to the second message. -/
def left : Val 3 1 := fun u => u.x + (alpha u.x (second u) &&& 6)

/-- The second decoder applies beta to the first message. -/
def right : Val 3 1 := fun u => u.y - (beta u.y (first u) &&& 6)

/-- The low tape bit and high two bits together give a permutation. -/
theorem injective : ∀ x r s, (alpha x r = alpha x s → r = s) ∧
    (beta x r = beta x s → r = s) := by decide

/-- The difference of the high parts compensates for the two input carries. -/
theorem decode : ∀ x y r, x + (alpha x (beta y r) &&& 6) +
    (y - (beta y (alpha x r) &&& 6)) = x ^^^ y := by decide

/-- First decoder view. -/
def viewL : Scope 3 1 := fun u v => u.x = v.x ∧ second u = second v

/-- Second decoder view. -/
def viewR : Scope 3 1 := fun u v => u.y = v.y ∧ first u = first v

/-- Couple the second message when the first input agrees. -/
theorem matchL : Matches viewL 0 := by
  have h := Registered.matchTuple (fun u : Run 3 1 => fun _ => second u)
    (by
      intro x y a b e
      funext i
      rw [Subsingleton.elim i 0]
      exact (injective y _ _).2 (congrFun e 0)) 0
  intro x y x' y' hx
  obtain ⟨e,he⟩ := h x y x' y' hx
  exact ⟨e,fun a => ⟨hx,congrFun (he a) 0⟩⟩

/-- Couple the first message when the second input agrees. -/
theorem matchR : Matches viewR 1 := by
  have h := Registered.matchTuple (fun u : Run 3 1 => fun _ => first u)
    (by
      intro x y a b e
      funext i
      rw [Subsingleton.elim i 0]
      exact (injective x _ _).1 (congrFun e 0)) 1
  intro x y x' y' hy
  obtain ⟨e,he⟩ := h x y x' y' hy
  exact ⟨e,fun a => ⟨hy,congrFun (he a) 0⟩⟩

/-- Three gates for alpha. -/
def sendA : SExpr 3 2 := bin .sub (inp 1) (un (.shl 1) (bin .and (inp 0) (inp 1)))

/-- Ten gates for beta. -/
def sendB : SExpr 3 2 := bin .add
  (bin .xor (bin .xor (inp 1) (bin .and (inp 0) (const 1)))
    (bin .and (un (.shl 2) (inp 0)) (un (.shl 1) (inp 1))))
  (bin .and (inp 0) (const 2))

/-- Two permutations followed by two local decoders. -/
@[irreducible] def layout : Registered.Design 3 1 34 2 1 left right := by
  let p := start 3 1 1
  have hx : Safe (ctx 3 1 1) localX := safe Registered.safeX
  have hy : Safe (ctx 3 1 1) localY := safe Registered.safeY
  let a := expr hx (fun u => ![u.x,u.ρ 0]) ![0,0] sendA p (by
    refine inputs ?_ ?_
    · exact (x p).use fun _ _ h => h.1
    · exact (word p 0).use fun _ _ h => congrFun h.2 0)
  let ma := reg (a.result.cast (f' := first) (fun _ => rfl) rfl) (by exact le_rfl)
  let b := expr hy (fun u => ![u.y,u.ρ 0]) ![0,0] sendB ma.next (by
    refine inputs ?_ ?_
    · exact (y ma.next).use fun _ _ h => h.1
    · exact (word ma.next 0).use fun _ _ h => congrFun h.2 0)
  let mb := reg (b.result.cast (f' := second) (fun _ => rfl) rfl) (by exact le_rfl)
  let l := expr (C := ctx 3 1 1) (safe ⟨0,matchL⟩) (fun u => ![u.x,second u])
    ![0,1] (bin .add (inp 0) (bin .and sendA (const 6))) mb.next (by
      refine inputs ?_ ?_
      · exact (x mb.next).use fun _ _ h => h.1
      · exact mb.result.use fun _ _ h => h.2)
  let r := expr (C := ctx 3 1 1) (safe ⟨1,matchR⟩) (fun u => ![u.y,first u])
    ![0,1] (bin .sub (inp 0) (bin .and sendB (const 6))) l.next (by
      refine inputs ?_ ?_
      · exact (y l.next).use fun _ _ h => h.1
      · exact (l.keep (mb.keep (b.keep ma.result))).use fun _ _ h => h.2)
  let all := (((a.follow ma).follow b).follow mb).follow l
  exact design (all.follow r) ((r.keep l.result).cast (fun _ => rfl) rfl)
    (r.result.cast (fun _ => rfl) rfl) matchL matchR

end Pipeline.Table.Three
open Pipeline.Table.Three

/-- Three-bit B2A with two shares, one word and two parallel registers. -/
abbrev jointThreeB2A : RegConversion 3 := layout.circuit

/-- The output sum equals the input XOR for each tape. -/
theorem jointThreeB2A_implements :
    Implements (jointThreeB2A.toGadget (regInterp (wordInterp 3)))
      (xorEncoding 2 3) (addEncoding 2 (BitVec 3)) (fun s => s) := by
  intro x ρ i
  change Fin 1 → BitVec 3 at ρ
  rw [Subsingleton.elim i 0,layout.output]
  simp only [xorEncoding,addEncoding,xorSum_two,Fin.sum_univ_two]
  exact decode (x 0 0) (x 0 1) (ρ 0)

/-- The two output views admit tape couplings at every order. -/
theorem jointThreeB2A_isRobustPINI (t : ℕ) :
    IsRobustPINI (jointThreeB2A.toGadget (regInterp (wordInterp 3))) jointThreeB2A.glitchExt t :=
  layout.secure t

/-- The circuit has exactly two explicit registers and one tape port. -/
theorem jointThreeB2A_cost :
    jointThreeB2A.WellFormed ∧ jointThreeB2A.Complete ∧
    jointThreeB2A.isReg = isRegGate jointThreeB2A.program ∧
    jointThreeB2A.size = 34 ∧ jointThreeB2A.randCount = 1 ∧ jointThreeB2A.regCount = 2 ∧
    latency jointThreeB2A = 1 :=
  ⟨layout.wellFormed,layout.complete,rfl,rfl,rfl,layout.regCount,layout.latency_eq⟩

/-- At every positive order this two-share B2A attains the least cost
in registeredCosts for every nonnegative weighting of the three resources. -/
theorem jointThreeB2A_minima (t u v w : ℕ) (ht : 1 ≤ t) :
    IsLeast (registeredCosts 3 t (xorEncoding 2 3) (addEncoding 2 (BitVec 3))
      (fun c => u*c.randCount + v*c.regCount + w*latency c)) (u+2*v+w) := by
  obtain ⟨hf,_,hm,_,h₁,h₂,h₃⟩ := jointThreeB2A_cost
  refine ⟨⟨_,hf,hm,jointThreeB2A_implements,jointThreeB2A_isRobustPINI t,?_⟩,?_⟩
  · dsimp only
    rw [h₁,h₂,h₃]
    ring
  rintro _ ⟨c,hf,hm,hi,hp,rfl⟩
  have hw := isLeast_randCount_isRobustPINI_b2a 3 t ht
  have hr := isLeast_regCount_isRobustPINI_b2a 3 t (by decide) ht
  have hd := isLeast_latency_isRobustPINI_b2a 3 t ht
  have x := Nat.mul_le_mul_left u (hw.2 (show c.randCount ∈ _ from ⟨c,hf,hm,hi,hp,rfl⟩))
  have y := Nat.mul_le_mul_left v (hr.2 (show c.regCount ∈ _ from ⟨c,hf,hm,hi,hp,rfl⟩))
  have z := Nat.mul_le_mul_left w (hd.2 (show latency c ∈ _ from ⟨c,hf,hm,hi,hp,rfl⟩))
  norm_num at x y z
  dsimp only
  omega

end Masking.PINIMixed
