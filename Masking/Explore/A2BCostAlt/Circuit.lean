/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures

/-!
# Arithmetic to Boolean conversion with a variable carry distance

The inputs are the arithmetic shares `a` and `r`. The circuit uses one fresh word `γ`.
It stores a carry update as a triple `(p, y, h)`. The first two wires represent the
same propagate word with masks `r` and `γ`. The third wire is the constant term
of the update on masked carries. Each squaring doubles the carry distance.
-/

@[expose] public section

namespace Masking.A2BCostAlt

variable {k : ℕ}

/-- A builder with the two input shares and one fresh word. -/
abbrev Builder (k : ℕ) := BuildM (wordSignature k) (1 * 2 + 1)

/-- Combine a shifted word with the propagate shares and retain the two products.
Wire 1 must hold `r`. -/
def combineWithProducts (p h t : WireId) : Builder k (WireId × WireId × WireId) := do
  let b ← Word.and 1 t
  let u ← Word.xor h b
  let c ← Word.and p t
  let v ← Word.xor u c
  pure (v,b,c)

/-- Combine a shifted word with the propagate shares. Wire 1 must hold `r`. -/
def combine (p h t : WireId) : Builder k WireId := do
  let (v,_,_) ← combineWithProducts p h t
  pure v

/-- Apply one masked carry update at distance `d`. Wire 1 must hold `r`. -/
def advance (d : ℕ) (p h z : WireId) : Builder k WireId := do
  let t ← Word.shl z d
  combine p h t

/-- Square an update starting at distance `2 ^ base`. Wire 1 must hold `r`. -/
def squares (q γ : WireId) (base : ℕ) (p y h : WireId) :
    ℕ → Builder k (WireId × WireId × WireId)
  | 0 => pure (p, y, h)
  | e + 1 => do
    let (p, y, h) ← squares q γ base p y h e
    let d := 2 ^ (base + e)
    let h' ← advance d p h h
    let u ← advance d p γ γ
    let y' ← advance d p u y
    let p' ← Word.xor y' q
    pure (p', y', h')

/-- Square the update `e` times. Wires 0 and 1 must hold `a` and `r`.
Wire 0 is the initial propagate share. The mask difference `q` is `r ⊕ γ`. -/
def powers (q γ y h : WireId) : ℕ → Builder k (WireId × WireId × WireId) :=
  squares q γ 0 0 y h

/-- Apply the same update `m` times from the masked generate word. Wire 1 must hold `r`. -/
def iterate (d : ℕ) (p h z : WireId) : ℕ → Builder k WireId
  | 0 => pure z
  | m + 1 => do
    let t ← iterate d p h z m
    advance d p h t

/-- Read shares from wires 0 and 1. Return the mask difference, masked propagate
and generate words, and the shifted mask. -/
def generate (γ : WireId) : Builder k (WireId × WireId × WireId × WireId) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let q ← Word.xor r γ
  let y ← Word.xor a q
  let u ← Word.or γ r
  let v ← Word.and r y
  let z ← Word.xor u v
  let t ← Word.shl γ 1
  pure (q,y,z,t)

/-- Initialize the masks, generate word and constant term for distance one.
Wires 0 and 1 hold the shares `a` and `r`. The argument identifies the fresh word. -/
def seed (γ : WireId) : Builder k (WireId × WireId × WireId × WireId × WireId) := do
  let (q,y,z,t) ← generate γ
  let h ← combine 0 z t
  pure (q,y,z,t,h)

/-- Remove the shifted mask and retain wire 1 as the second output share. -/
def finish (z t : WireId) : Builder k (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let b ← Word.xor a t
  let c ← Word.shl z 1
  let x ← Word.xor b c
  pure [[x, r]]

/-- Build the masked carry circuit. The output keeps the original second share. -/
def body (k e m : ℕ) : Builder k (List (List WireId)) := do
  let γ ← freshRand (randId 1 2 0)
  let (q,y,z,t,h) ← seed γ
  let (p, _, h) ← powers q γ y h e
  let z ← iterate (2 ^ e) p h z m
  finish z t

/-- The low `min k (2 + m * 2 ^ e)` bits decode correctly. -/
def circuit (k e m : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (body k e m)

/-- The circuit uses one fresh word for every choice of parameters. -/
theorem randCount (k e m : ℕ) : (circuit k e m).randCount = 1 := rfl

namespace Reuse

/-- The first squaring reads the two products with `γ << 1` from the seed.
Two XOR gates apply them to `γ`. Wire 0 holds `a` and wire 1 holds `r`. -/
def firstSquare (q γ y h b c : WireId) : Builder k (WireId × WireId × WireId) := do
  let h' ← advance 1 0 h h
  let u ← Word.xor γ b
  let u ← Word.xor u c
  let y' ← advance 1 0 u y
  let p' ← Word.xor y' q
  pure (p', y', h')

/-- Skip the bias and squarings for zero updates. Otherwise reuse the seed
products when squaring for the first time. -/
def body (k e m : ℕ) : Builder k (List (List WireId)) :=
  if m = 0 then do
    let γ ← freshRand (randId 1 2 0)
    let (_,_,z,t) ← generate γ
    finish z t
  else match e with
    | 0 => A2BCostAlt.body k 0 m
    | i + 1 => do
      let γ ← freshRand (randId 1 2 0)
      let (q,y,z,t) ← generate γ
      let (h,b,c) ← combineWithProducts 0 z t
      let (p,y,h) ← firstSquare q γ y h b c
      let (p,_,h) ← squares q γ 1 p y h i
      let z ← iterate (2 ^ (i+1)) p h z m
      finish z t

/-- The carry circuit with shared products and one fresh word. -/
def circuit (k e m : ℕ) := MaskedCircuit.build 1 2 2 1 1 (body k e m)

/-- Gate count with the unused bias omitted or three gates saved on the first square. -/
def cost (e m : ℕ) : ℕ :=
  if m = 0 then 9 else if e = 0 then 13 + 5 * m else 10 + 16 * e + 5 * m

end Reuse

end Masking.A2BCostAlt
