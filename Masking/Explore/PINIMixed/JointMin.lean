/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisterMin
public import Masking.Explore.PINIMixed.IntervalCosts

/-!
# A common two-bit conversion and a register bound for two shares

The low random bit masks the low bit of the second input. The high
random bit masks a correction for the carry. Both messages use the
same two-bit tape and cross a single layer of explicit registers.
-/

@[expose] public section

namespace Masking.PINIMixed
namespace Pipeline.Table.Joint
open Registered (Val Run Scope Matches localX localY)
open SExpr

/-- The two bits used in the first message. -/
def correction (x r : BitVec 2) := ((x &&& r) <<< 1) ^^^ (r &&& 2)

/-- The first message carries the masked correction. -/
def first : Val 2 1 := fun u => correction u.x (u.ρ 0)

/-- The high bit of the masked address is the high bit of the tape. -/
def second : Val 2 1 := fun u => (u.y &&& 1) ^^^ u.ρ 0

/-- The output at index zero retains the low bit of its own share. -/
def left : Val 2 1 := fun u => (u.x + second u) ^^^ (second u &&& 1)

/-- The other output applies the masked correction. -/
def right : Val 2 1 := fun u => u.y ^^^ first u

/-- Inputs to the left decoder. -/
def viewL : Scope 2 1 := fun u v => u.x = v.x ∧ second u = second v
/-- Inputs to the right decoder. -/
def viewR : Scope 2 1 := fun u v => u.y = v.y ∧ first u = first v

/-- Couple the masked addresses when the first shares agree. -/
theorem matchL : Matches viewL 0 := by
  intro x y x' y' hx
  obtain ⟨e,he⟩ := Registered.matchMask (r := 1) (fun _ y => y &&& 1) 0 x y x' y' hx
  exact ⟨e, fun a => ⟨hx,(he a).2.1⟩⟩

private def perm (x r : BitVec 2) := ((x &&& r) <<< 1) ^^^ r

/-- Couple the high bits of the permuted tape when the second shares agree. -/
theorem matchR : Matches viewR 1 := by
  have hinj : ∀ x r s : BitVec 2, perm x r = perm x s → r = s := by decide
  have high : ∀ x r : BitVec 2, perm x r &&& 2 = correction x r := by decide
  have hm := Registered.matchTuple (fun u : Run 2 1 => fun _ => perm u.x (u.ρ 0))
    (by
      intro x y a b he
      funext i
      rw [Subsingleton.elim i 0]
      exact hinj x _ _ (congrFun he 0)) 1
  intro x y x' y' hy
  obtain ⟨e,he⟩ := hm x y x' y' hy
  refine ⟨e, fun a => ⟨hy,?_⟩⟩
  change correction x (a 0) = correction x' (e a 0)
  rw [← high,← high]
  exact congrArg (fun v : BitVec 2 => v &&& 2) (congrFun (he a) 0)

/-- Expression for the carry correction. -/
def send : SExpr 2 2 :=
  bin .xor (un (.shl 1) (bin .and (inp 0) (inp 1))) (bin .and (inp 1) (const 2))

/-- Expression for the address. -/
def address : SExpr 2 2 := bin .xor (bin .and (inp 0) (const 1)) (inp 1)

/-- Expression for the left decoder. -/
def receive : SExpr 2 2 := bin .xor (bin .add (inp 0) (inp 1)) (bin .and (inp 1) (const 1))

/-- Supply the two inputs of a binary expression. -/
def inputs {P : Fin 2 → Type} (a : P 0) (b : P 1) : ∀ i, P i :=
  Fin.cases a (Fin.cases b (fun i => i.elim0))

/-- Two masked messages and two local decoders. -/
@[irreducible] def layout : Registered.Design 2 1 15 2 1 left right := by
  let p := start 2 1 1
  have hx : Safe (ctx 2 1 1) localX := safe Registered.safeX
  have hy : Safe (ctx 2 1 1) localY := safe Registered.safeY
  let a := expr hx (fun u => ![u.x,u.ρ 0]) ![0,0] send p (by
    refine inputs ?_ ?_
    · exact (x p).use fun _ _ h => h.1
    · exact (word p 0).use fun _ _ h => congrFun h.2 0)
  let ma := reg (a.result.cast (f' := first) (fun _ => rfl) rfl) (by exact le_rfl)
  let b := expr hy (fun u => ![u.y,u.ρ 0]) ![0,0] address ma.next (by
    refine inputs ?_ ?_
    · exact (y ma.next).use fun _ _ h => h.1
    · exact (word ma.next 0).use fun _ _ h => congrFun h.2 0)
  let mb := reg (b.result.cast (f' := second) (fun _ => rfl) rfl) (by exact le_rfl)
  let l := expr (C := ctx 2 1 1) (safe ⟨0,matchL⟩) (fun u => ![u.x,second u])
    ![0,1] receive mb.next (by
      refine inputs ?_ ?_
      · exact (x mb.next).use fun _ _ h => h.1
      · exact mb.result.use fun _ _ h => h.2)
  let r := binary .xor (safe ⟨1,matchR⟩) ((y l.next).use fun _ _ h => h.1)
    ((l.keep (mb.keep (b.keep ma.result))).use fun _ _ h => h.2)
  let all := (((a.follow ma).follow b).follow mb).follow l
  exact design (all.follow r) ((r.keep l.result).cast (fun _ => rfl) rfl) r.result matchL matchR

private theorem decode : ∀ x y r : BitVec 2,
    let u := Run.mk x y ![r]
    left u + right u = x ^^^ y ∧ left u ^^^ right u = x+y := by decide

end Pipeline.Table.Joint
open Pipeline.Table.Joint

/-- The same explicit register circuit converts in either direction at width two. -/
abbrev jointTwo : RegConversion 2 := layout.circuit

/-- Both decoding equations hold on every tape. -/
theorem jointTwo_implements :
    let G := jointTwo.toGadget (regInterp (wordInterp 2))
    Implements G (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) (fun s => s) ∧
    Implements G (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) (fun s => s) := by
  constructor <;> intro x ρ i <;> change Fin 1 → BitVec 2 at ρ <;>
    rw [Subsingleton.elim i 0,layout.output] <;>
    simp only [xorEncoding,addEncoding,xorSum_two,Fin.sum_univ_two]
  · exact Pipeline.Table.Joint.decode (x 0 0) (x 0 1) (ρ 0) |>.1
  · exact Pipeline.Table.Joint.decode (x 0 0) (x 0 1) (ρ 0) |>.2

/-- The common circuit has robust PINI at every order. -/
theorem jointTwo_isRobustPINI (t : ℕ) :
    IsRobustPINI (jointTwo.toGadget (regInterp (wordInterp 2))) jointTwo.glitchExt t :=
  layout.secure t

/-- The two-share circuit is well formed and complete, with explicit marks,
15 gates, one word, two registers and depth one. -/
theorem jointTwo_cost :
    jointTwo.WellFormed ∧ jointTwo.Complete ∧ jointTwo.isReg = isRegGate jointTwo.program ∧
    jointTwo.size = 15 ∧ jointTwo.randCount = 1 ∧ jointTwo.regCount = 2 ∧ latency jointTwo = 1 :=
  ⟨layout.wellFormed,layout.complete,rfl,rfl,rfl,layout.regCount,layout.latency_eq⟩

/-- With two shares, the smaller of the ripple and interval register
counts is attainable for every width at least two and every order. -/
theorem regCount_mem_a2b (k t : ℕ) (hk : 2 ≤ k) :
    min (3*k) (36*ksRounds k) ∈
      registeredCosts k t (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (·.regCount) := by
  rcases le_total (3*k) (36*ksRounds k) with le | le
  · rw [min_eq_left le]
    refine ⟨robustA2B k,(robustA2B_valid k).1,?_,robustA2B_implements k,
      robustA2B_isRobustPINI k t,(robustA2B_cost k hk).2.1⟩
    unfold robustA2B
    split <;> rfl
  rw [min_eq_right le]
  refine ⟨robustRecA2B 2 k,(robustRecA2B_valid 2 k).1,robustRecA2B_marks 2 k,
    robustRecA2B_implements 2 k,robustRecA2B_isRobustPINI 2 k t,?_⟩
  have eq := (robustRecA2B_pow 1 k).2.1
  change (robustRecA2B 2 k).regCount = 8*ksRounds k*4 + 2*ksRounds k*2 at eq
  dsimp only
  omega

private theorem weighted {t : ℕ} {a b : Encoding 2 (BitVec 2)}
    (hi : Implements (jointTwo.toGadget (regInterp (wordInterp 2))) a b (fun s => s))
    (hw : IsLeast (registeredCosts 2 t a b (·.randCount)) 1)
    (hr : IsLeast (registeredCosts 2 t a b (·.regCount)) 2)
    (hd : IsLeast (registeredCosts 2 t a b latency) 1)
    (u v w : ℕ) :
    IsLeast (registeredCosts 2 t a b (fun c => u*c.randCount + v*c.regCount + w*latency c))
      (u + 2*v + w) := by
  obtain ⟨hf,_,hm,_,h₁,h₂,h₃⟩ := jointTwo_cost
  refine ⟨⟨jointTwo,hf,hm,hi,jointTwo_isRobustPINI t,?_⟩,?_⟩
  · dsimp only
    rw [h₁,h₂,h₃]
    ring
  rintro _ ⟨c,hf,hm,hi,hp,rfl⟩
  have x := Nat.mul_le_mul_left u (hw.2 (show c.randCount ∈ _ from ⟨c,hf,hm,hi,hp,rfl⟩))
  have y := Nat.mul_le_mul_left v (hr.2 (show c.regCount ∈ _ from ⟨c,hf,hm,hi,hp,rfl⟩))
  have z := Nat.mul_le_mul_left w (hd.2 (show latency c ∈ _ from ⟨c,hf,hm,hi,hp,rfl⟩))
  dsimp only
  omega

/-- At width two and positive order the same two-share circuit minimizes
every natural weighting of words, registers and depth in registeredCosts
for both directions. -/
theorem jointTwo_minima (t u v w : ℕ) (ht : 1 ≤ t) :
    let cost := fun c : RegConversion 2 => u*c.randCount + v*c.regCount + w*latency c
    IsLeast (registeredCosts 2 t (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) cost) (u+2*v+w) ∧
    IsLeast (registeredCosts 2 t (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) cost) (u+2*v+w) :=
  ⟨weighted jointTwo_implements.1 (isLeast_randCount_isRobustPINI_b2a 2 t ht)
    (isLeast_regCount_isRobustPINI_b2a 2 t (by decide) ht)
    (isLeast_latency_isRobustPINI_b2a 2 t ht) u v w,
   weighted jointTwo_implements.2 (isLeast_randCount_isRobustPINI_a2b 2 t ht)
    (isLeast_regCount_isRobustPINI_a2b 2 t (by decide) ht)
    (isLeast_latency_isRobustPINI_a2b 2 t ht) u v w⟩

end Masking.PINIMixed
