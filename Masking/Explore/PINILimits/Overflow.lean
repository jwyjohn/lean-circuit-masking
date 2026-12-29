/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Carry
public import Masking.Explore.PINILimits.Cells

/-!
# Three shares of four bits

The third carry includes the high bit of the second carry. Share the
majority D of the three arithmetic bits at position one separately.
With H the low bit of the second carry, its high bit is D AND (D XOR H).
All product inputs use the top bit of a word.
-/

@[expose] public section

namespace Masking.PINILimits

namespace Overflow

/-- Builder for the five source ports of the four-bit circuit. -/
abbrev Build (α : Type) := BuildM (wordSignature 4) 5 α

/-- Add a product to a masked bit. -/
def product (m a b : WireId) : Build WireId := do
  let u ← Word.xor m b
  let v ← Word.and u a
  let w ← Word.and m (← Word.not a)
  Word.xor v w

/-- Compute one cyclic contribution to the low carry. -/
def carry (m a b l a' l' : WireId) : Build WireId := do
  let u ← product m b a'
  let v ← product u a l'
  Word.xor v (← Word.and a l)

/-- Include a contribution to the overflow bit. -/
def finish (m a b h a' h' d d' : WireId) : Build WireId := do
  let u ← carry m a b h a' h'
  let v ← product u d h'
  let w ← product v h d'
  let z ← Word.xor w (← Word.and d h)
  Word.xor z d

/-- Select two bits and compute their XOR. -/
def pads (r : WireId) : Build (WireId × WireId × WireId) := do
  let x ← Word.shl r 3
  let y ← Word.and (← Word.shl r 2) (← Word.const 8)
  let z ← Word.xor x y
  pure (x,y,z)

/-- Prepare the arithmetic bit, Boolean bit and incoming correction. -/
def column (i j : Nat) (c : WireId) (d : Bool) :
    Build (WireId × WireId × WireId) := do
  let a ← Word.and (← Word.shl i j) (← Word.const 8)
  let b ← Word.xor a c
  pure (if d then (a,b,c) else (b,a,c))

/-- Apply a carry cell to two prepared columns. -/
def cell (s : WireId) (x y : WireId × WireId × WireId) : Build WireId :=
  carry s x.1 x.2.1 x.2.2 y.1 y.2.2

/-- Apply the final cell to two prepared columns and majority shares. -/
def last (s : WireId) (x y : WireId × WireId × WireId) (d e : WireId) : Build WireId :=
  finish s x.1 x.2.1 x.2.2 y.1 y.2.2 d e

/-- Insert the three correction bits. -/
def put (i l h t : WireId) : Build WireId := do
  let u ← Word.xor i (← Word.shr l 2)
  let v ← Word.xor u (← Word.shr h 1)
  Word.xor v t

/-- The low and last layers use the first random word. The majority and
the low bit of the second carry use the second word. -/
def body (d : Bool) : BuildM (wordSignature 4) 5 (List (List WireId)) := do
  let r ← freshRand (randId 1 3 0)
  let s ← freshRand (randId 1 3 0)
  let u ← Word.shr s 2
  let v ← Word.shr r 2
  let (p,q,t) ← pads r
  let a ← Word.shl 0 3
  let b ← Word.shl 1 3
  let c ← Word.shl 2 3
  let l₀ ← product p a b
  let l₁ ← product q b c
  let l₂ ← product t c a
  let x ← column 0 2 l₀ d
  let y ← column 1 2 l₁ d
  let z ← column 2 2 l₂ d
  let (p,q,t) ← pads s
  let d₀ ← product p x.1 y.1
  let d₁ ← product q y.1 z.1
  let d₂ ← product t z.1 x.1
  let (p,q,t) ← pads u
  let h₀ ← cell p x y
  let h₁ ← cell q y z
  let h₂ ← cell t z x
  let x ← column 0 1 h₀ d
  let y ← column 1 1 h₁ d
  let z ← column 2 1 h₂ d
  let (p,q,t) ← pads v
  let t₀ ← last p x y d₀ d₁
  let t₁ ← last q y z d₁ d₂
  let t₂ ← last t z x d₂ d₀
  let o₀ ← put 0 l₀ h₀ t₀
  let o₁ ← put 1 l₁ h₁ t₁
  let o₂ ← put 2 l₂ h₂ t₂
  pure [[o₀,o₁,o₂]]

end Overflow

/-- Four-bit cycle with two random words. Use true for A2B and false for B2A. -/
def cycleFour (d : Bool) : MaskedCircuit (wordSignature 4) (Fin 1) (Fin 1) 3 3 :=
  MaskedCircuit.build 1 3 3 1 2 (Overflow.body d)

/-- Each direction uses two words. -/
theorem cycleFour_randCount (d : Bool) : (cycleFour d).randCount = 2 := rfl

/-- The builder accepts both directions. -/
theorem cycleFour_buildOk (d : Bool) :
    MaskedCircuit.buildOk 1 3 3 1 2 (Overflow.body d) = true := by cases d <;> decide +kernel

/-- Every output selects a wire. -/
theorem cycleFour_wellFormed (d : Bool) : (cycleFour d).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (cycleFour_buildOk d)

end Masking.PINILimits
