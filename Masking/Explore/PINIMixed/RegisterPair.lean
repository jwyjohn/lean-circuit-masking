/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.TwoRegisters

/-!
# Two masked messages at the same depth

Each branch sends one registered word to the other branch.
The first branch sends a masked correction and retains its pad.
The second branch sends a masked input and retains its mask.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Table

open Registered (Run Val Scope Matches localX localY)
variable {k m : ℕ} {C : Context k}

/-- Register depth of a combinational expression on timed inputs. -/
def level (d : Fin m → ℕ) : SExpr k m → ℕ
  | .inp i => d i
  | .const _ => 0
  | .un _ e => level d e
  | .bin _ a b => max (level d a) (level d b)

/-- Compile an existing share expression in a certified register program. -/
def expr {S : Rel C} (hs : Safe C S) (v : C.Run → Fin m → BitVec k) (d : Fin m → ℕ)
    (e : SExpr k m) (p : Block C) (w : ∀ i, Pin p (fun u => v u i) (d i) S) :
    Step p e.size 0 (fun b => Pin b (fun u => e.eval (v u)) (level d e) S) :=
  match e with
  | .inp i => stay p (w i)
  | .const a => lit p hs a
  | .un o e =>
    let a := expr hs v d e p w
    a.follow (unary o hs a.result)
  | .bin o e f =>
    let a := expr hs v d e p w
    let b := expr hs v d f a.next (fun i => a.keep (w i))
    (a.follow b).follow (binary o hs (b.keep a.result) b.result)

/-- Supply three dependent input certificates. -/
def three {P : Fin 3 → Type} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

/-- Two masked messages with local output calculations.
The last port of an output expression is the received message. -/
structure Exchange (k : ℕ) where
  /-- A function of the first word, the address mask and the correction pad. -/
  send : SExpr k 3
  /-- Every fixed word and address mask give a permutation of the pad. -/
  inj : ∀ x r, Function.Injective (fun p => send.eval ![x,r,p])
  /-- First output on the first share, its pad and the masked second share. -/
  left : SExpr k 3
  /-- Second output on the second share, its mask and the masked correction. -/
  right : SExpr k 3
  /-- The local calculation uses the registered second share. -/
  depth : level ![0,0,1] left = 1

namespace Exchange

variable (E : Exchange k)

/-- Masked correction sent by the first branch. -/
def msg : Val k 2 := fun u => E.send.eval ![u.x,u.ρ 0,u.ρ 1]

/-- Values entering the first output calculation. -/
def lhs (u : Run k 2) := ![u.x,u.ρ 1,u.y ^^^ u.ρ 0]

/-- Values entering the second output calculation. -/
def rhs (u : Run k 2) := ![u.y,u.ρ 0,E.msg u]

/-- A change of the address mask matches the received input. -/
theorem leftMatch : Matches (fun u v : Run k 2 => lhs u = lhs v) 0 := by
  intro x y x' y' h
  obtain ⟨e,he⟩ := Registered.matchMask (r := 2) (fun _ y => y) 0 x y x' y' h
  refine ⟨e,fun a => ?_⟩
  simp [lhs,show x = x' from h,(he a).2.1]
  exact (he a).2.2 1 (by decide)

/-- The correction pad can change while the address mask remains fixed. -/
theorem rightMatch : Matches (fun u v : Run k 2 => E.rhs u = E.rhs v) 1 := by
  have h : Matches (fun u v : Run k 2 => ![u.ρ 0,E.msg u] = ![v.ρ 0,E.msg v]) 1 := by
    apply Registered.matchTuple
    intro x y a b he
    have h₀ : a 0 = b 0 := congrFun he 0
    have h₁ : E.send.eval ![x,a 0,a 1] = E.send.eval ![x,b 0,b 1] := congrFun he 1
    rw [h₀] at h₁
    funext i
    fin_cases i
    · exact h₀
    · exact E.inj x (b 0) h₁
  intro x y x' y' hy
  obtain ⟨e,he⟩ := h x y x' y' hy
  refine ⟨e,fun a => ?_⟩
  change Matrix.vecCons y _ = Matrix.vecCons y' _
  rw [show y = y' from hy]
  exact congrArg (Matrix.vecCons y') (he a)

/-- The two output expressions with the raw inputs substituted. -/
def leftVal : Val k 2 := fun u => E.left.eval (lhs u)

/-- The local output of the second branch. -/
def rightVal : Val k 2 := fun u => E.right.eval (E.rhs u)

/-- Exact implementation with two registers and two random words. -/
@[irreducible] def layout :
    Registered.Design k 2 (E.send.size+1+2+E.left.size+E.right.size) 2 1 E.leftVal E.rightVal := by
  let p := start k 2 1
  have hx : Safe (ctx k 2 1) localX := safe Registered.safeX
  have hy : Safe (ctx k 2 1) localY := safe Registered.safeY
  let a := expr hx (fun u => ![u.x,u.ρ 0,u.ρ 1]) ![0,0,0] E.send p (by
    refine three ?_ ?_ ?_
    · exact (x p).use fun _ _ h => h.1
    · exact (word p 0).use fun _ _ h => congrFun h.2 0
    · exact (word p 1).use fun _ _ h => congrFun h.2 1)
  have hl : level ![0,0,0] E.send = 0 := by
    induction E.send with
    | inp i => fin_cases i <;> rfl
    | const => rfl
    | un _ _ ih => exact ih
    | bin _ _ _ ih ih' => simp [level,ih,ih']
  let ma := reg (a.result.cast (f' := E.msg) (fun _ => rfl) hl) (by exact le_rfl)
  let b := binary .xor hy ((y ma.next).use fun _ _ h => h.1)
    ((word ma.next 0).use fun _ _ h => congrFun h.2 0)
  let mb := reg b.result (by exact le_rfl)
  let l := expr (C := ctx k 2 1) (safe ⟨0,leftMatch⟩) lhs ![0,0,1] E.left mb.next (by
    refine three ?_ ?_ ?_
    · exact (x mb.next).use fun _ _ h => congrFun h 0
    · exact (word mb.next 1).use fun _ _ h => congrFun h 1
    · exact mb.result.use fun _ _ h => congrFun h 2)
  let r := expr (C := ctx k 2 1) (safe ⟨1,E.rightMatch⟩) E.rhs ![0,0,1] E.right l.next (by
    refine three ?_ ?_ ?_
    · exact (y l.next).use fun _ _ h => congrFun h 0
    · exact (word l.next 0).use fun _ _ h => congrFun h 1
    · exact (l.keep (mb.keep (b.keep ma.result))).use fun _ _ h => congrFun h 2)
  let all := (((a.follow ma).follow (b.follow mb)).follow l).follow r
  exact design all ((r.keep l.result).cast (fun _ => rfl) E.depth) r.result leftMatch E.rightMatch

end Exchange
end Masking.PINIMixed.Pipeline.Table
