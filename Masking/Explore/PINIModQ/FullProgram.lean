/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.FullRails

/-!
# Full-width conversion on one random word

Use the same selection rule on two fields. One field holds the low
bits. The other field holds the broadcast high bit. The output pair
uses the same mask as the two candidate sums.
-/

@[expose] public section

namespace Masking.PINIModQ.Rail
open BCZ PINIConv

variable {k q : ℕ} {p : Code k}

/-- The mask pin without the addition of a zero word. -/
def asMask (v : Pin p (flag (fun _ => 0))) : Pin p mask :=
  v.change (by intro x r; simp [flag])

/-- The original random word is the masked second input. -/
def secondInput (p : Code k) : Pin p (flag (fun x => x 0 1)) := by
  refine ⟨.input 2,fun x r => ?_⟩
  change r 0 = _
  simp [flag,mask,BitVec.xor_assoc]

/-- The mask difference for the high part. -/
def difference (u : Pin p mask) : Step p 3 (fun x r => adjust (mask x r)) := by
  let s := spread u
  let w := bxor (s.keep u) s.out (mask_free.comp adjust)
  exact s.thenDo w

/-- Clear the top bit of each candidate and apply the five choices. -/
def field {F G : Input k → BitVec k} (c : Controls p q)
    (a : Pin p (flag F)) (b : Pin p (flag G)) :
    Step p 78 (hide (fun x _ => route q x (F x) (G x))) := by
  let cap := constant p (~~~(BitVec.twoPow k (k-1)))
  let u := trim cap.out (cap.keep a)
  let v := trim (u.keep cap.out) (u.keep (cap.keep b))
  let t := (cap.thenDo u).thenDo v
  exact t.thenDo (routeM (c.keep t) (v.keep u.out) v.out)

/-- Select the sign as a broadcast word. -/
def upper (c : Controls p q) (u : Pin p (fun x r => adjust (mask x r))) :
    Step p 84 (hide (fun x _ => signMask (reduced q x))) := by
  let a := signed c.s u
  let b := signed (a.keep c.d) (a.keep u)
  let v := a.thenDo b
  let w := v.thenDo (field (c.keep v) (b.keep a.out) b.out)
  exact ⟨w.next,w.out.change (by intro x r; simp only [hide,route_sign]),w.keep,w.size⟩

/-- Reconstruct the masked result from the two selections. -/
def combineFields (hk : 2 ≤ k) (c : Controls p q) :
    Step p 169 (flag (reduced q)) := by
  let u := difference (asMask c.m)
  let v := upper (c.keep u) u.out
  let z := u.thenDo v
  let d := c.keep z
  let w := field d d.s d.d
  let y := rejoin (D := reduced q) hk w.out (w.keep v.out) (w.keep (v.keep u.out))
  exact (z.thenDo w).thenDo y

/-- One more XOR supplies the masked first input. -/
def fullSelect (hk : 2 ≤ k) (q : ℕ) (a : Pin p (flag total))
    (b : Pin p (flag (diff q))) (v : Pin p (flag (fun _ => 0))) :
    Step p 170 (flag (reduced q)) := by
  let x : Pin p (fun x _ => x 0 0) := ⟨.input 0,fun _ _ => rfl⟩
  let s := bxor (asMask v) x (flag_free (fun x => x 0 0))
  exact s.thenDo (combineFields hk ⟨s.keep a,s.keep b,s.keep v,s.out,secondInput _⟩)

/-- A program with two output pins under the full mask. -/
structure Full (k q n : ℕ) where
  /-- The emitted word program. -/
  code : Code k
  /-- Masked sum. -/
  first : Pin code (flag (reduced q))
  /-- Full word mask. -/
  last : Pin code mask
  /-- Gate count including both word conversions. -/
  gates : code.n = n

/-- Retain the input mask as the second output of the selection. -/
@[irreducible] def fullFinish (hk : 2 ≤ k) (q : ℕ) (a : Pin p (flag total))
    (b : Pin p (flag (diff q))) (v : Pin p (flag (fun _ => 0))) : Full k q (p.n + 170) := by
  let w := fullSelect hk q a b v
  exact ⟨w.next,w.out,w.keep (asMask v),w.size⟩

/-- Rewrite the gate count while keeping all wires. -/
def Full.cost {n m : ℕ} (w : Full k q n) (e : n = m) : Full k q m :=
  ⟨w.code,w.first,w.last,w.gates.trans e⟩

/-- The full-width program shares the random port of both word calls. -/
def fullProgram (k q : ℕ) (hk : 2 ≤ k) :
    Full k q ((goubinA2BOneRand k).size + (2+(goubinA2BOneRand k).size) + 170) := by
  let b := biasShare k q
  let z := b.thenDo (second b.out)
  let w := fullFinish hk q (z.keep (sumPin k)) z.out (z.keep (maskPin k))
  exact w.cost (congrArg (· + 170) z.size)

end Masking.PINIModQ.Rail
