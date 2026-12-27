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

/-- Combine a shifted word with the two shares of the propagate word. -/
def combine (p h t : WireId) : Builder k WireId := do
  let b ← Word.and 1 t
  let u ← Word.xor h b
  let c ← Word.and p t
  Word.xor u c

/-- Apply one masked carry update at distance `d`. -/
def advance (d : ℕ) (p h z : WireId) : Builder k WireId := do
  let t ← Word.shl z d
  combine p h t

/-- Square the update `e` times. The mask difference `q` is `r ⊕ γ`. -/
def powers (q γ y h : WireId) : ℕ → Builder k (WireId × WireId × WireId)
  | 0 => pure (0, y, h)
  | e + 1 => do
    let (p, y, h) ← powers q γ y h e
    let d := 2 ^ e
    let h' ← advance d p h h
    let u ← advance d p γ γ
    let y' ← advance d p u y
    let p' ← Word.xor y' q
    pure (p', y', h')

/-- Apply the same update `m` times, starting at the masked generate word. -/
def iterate (d : ℕ) (p h z : WireId) : ℕ → Builder k WireId
  | 0 => pure z
  | m + 1 => do
    let t ← iterate d p h z m
    advance d p h t

/-- Initialize the masks, generate word and constant term for distance one. -/
def seed (a r γ : WireId) : Builder k (WireId × WireId × WireId × WireId × WireId) := do
  let q ← Word.xor r γ
  let y ← Word.xor a q
  let u ← Word.or γ r
  let v ← Word.and r y
  let z ← Word.xor u v
  let t ← Word.shl γ 1
  let h ← combine a z t
  pure (q,y,z,t,h)

/-- Build the masked carry circuit. The output keeps the original second share. -/
def body (k e m : ℕ) : Builder k (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let γ ← freshRand (randId 1 2 0)
  let (q,y,z,t,h) ← seed a r γ
  let (p, _, h) ← powers q γ y h e
  let z ← iterate (2 ^ e) p h z m
  let b ← Word.xor a t
  let c ← Word.shl z 1
  let x ← Word.xor b c
  pure [[x, r]]

/-- The circuit computes at least `2 + m * 2 ^ e` low bits of the sum. -/
def circuit (k e m : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (body k e m)

/-- The circuit uses one fresh word for every choice of parameters. -/
theorem randCount (k e m : ℕ) : (circuit k e m).randCount = 1 := rfl

end Masking.A2BCostAlt
