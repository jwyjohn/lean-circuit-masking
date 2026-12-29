/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.RandomSpace
public import Masking.Tools.FastCheck.Decide

/-!
# Three shares of three bits

Each share keeps bit zero. The middle correction shares the carry of the
three low bits. The high correction shares the low bit of the carry from
the middle column, including its incoming carry. Its other bit lies outside
the word. The middle masks use bits 0 and 1 of the first word and their XOR.
The high masks use bits 0 and 2 of the second word and their XOR.
-/

@[expose] public section

namespace Masking.PINILimits

namespace Carry

/-- Add a product to a mask. Select the old mask or its XOR with the other bit. -/
def product (m x y : WireId) : BuildM (wordSignature 3) 5 WireId := do
  let a ← Word.xor m y
  let b ← Word.and a x
  let c ← Word.and m (← Word.not x)
  Word.xor b c

/-- A share of the low bit of the carry into the high position. The arguments are the arithmetic
bits, Boolean bits and middle corrections at two consecutive positions. -/
def high (m a b c a' c' : WireId) : BuildM (wordSignature 3) 5 WireId := do
  let u ← product m b a'
  let v ← product u a c'
  Word.xor v (← Word.and a c)

/-- Shift the low bit into the middle position. -/
def middle (x : WireId) : BuildM (wordSignature 3) 5 WireId := do
  Word.shr (← Word.shl x 2) 1

/-- The argument is true for A2B. The two corrections use separate random words. -/
def body (d : Bool) : BuildM (wordSignature 3) 5 (List (List WireId)) := do
  let r ← freshRand (randId 1 3 0)
  let s ← freshRand (randId 1 3 0)
  let r₀ ← middle r
  let r₁ ← Word.and r (← Word.const 2)
  let r₂ ← Word.xor r₀ r₁
  let x ← middle 0
  let y ← middle 1
  let z ← middle 2
  let l₀ ← product r₀ x y
  let l₁ ← product r₁ y z
  let l₂ ← product r₂ z x
  let w₀ ← Word.xor 0 l₀
  let w₁ ← Word.xor 1 l₁
  let w₂ ← Word.xor 2 l₂
  let c₀ ← Word.shl l₀ 1
  let c₁ ← Word.shl l₁ 1
  let c₂ ← Word.shl l₂ 1
  let top ← Word.const 4
  let p₀ ← Word.and (← Word.shl 0 1) top
  let p₁ ← Word.and (← Word.shl 1 1) top
  let p₂ ← Word.and (← Word.shl 2 1) top
  let q₀ ← Word.xor p₀ c₀
  let q₁ ← Word.xor p₁ c₁
  let q₂ ← Word.xor p₂ c₂
  let (a₀, a₁, a₂) := if d then (p₀,p₁,p₂) else (q₀,q₁,q₂)
  let (b₀, b₁, b₂) := if d then (q₀,q₁,q₂) else (p₀,p₁,p₂)
  let s₀ ← Word.shl s 2
  let s₁ ← Word.and s top
  let s₂ ← Word.xor s₀ s₁
  let h₀ ← high s₀ a₀ b₀ c₀ a₁ c₁
  let h₁ ← high s₁ a₁ b₁ c₁ a₂ c₂
  let h₂ ← high s₂ a₂ b₂ c₂ a₀ c₀
  let y₀ ← Word.xor w₀ h₀
  let y₁ ← Word.xor w₁ h₁
  let y₂ ← Word.xor w₂ h₂
  pure [[y₀,y₁,y₂]]

end Carry

/-- Three shares of width three with two independent random words.
Use true for arithmetic to Boolean and false for Boolean to arithmetic. -/
def cycleThree (d : Bool) : MaskedCircuit (wordSignature 3) (Fin 1) (Fin 1) 3 3 :=
  MaskedCircuit.build 1 3 3 1 2 (Carry.body d)

end Masking.PINILimits
