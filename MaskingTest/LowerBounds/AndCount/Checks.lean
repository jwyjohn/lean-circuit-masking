/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Checks of the AND-gate lower bounds

The `#guard` commands are evaluations. They are not proofs.

The `example` declarations are proofs that the kernel checks:

* the multiplicative complexity of AND is at most four, from the masked circuit `Masking.domAnd`,
* `Masking.domAnd` satisfies the hypotheses of the bound for `Masking.probingComplexity`,
* the multiplicative complexity of the addition of 32-bit words is exactly 31,
* each correct conversion from arithmetic masking to Boolean masking of 32-bit words with three
  shares on each side has at least 60 AND gates.
-/

namespace MaskingTest.AndCount

open Masking Cslib.Circuits

/-! ### The algebraic degree of the addition -/

/-- The table of a function on `n` bits. It has `2 ^ n` entries. -/
def table (n : Nat) (f : BitVec n → Bool) : Array Bool :=
  (Array.range (2 ^ n)).map fun v => f (BitVec.ofNat n v)

/-- The algebraic normal form of a table with `2 ^ n` entries: the Möbius transform. -/
def anf (n : Nat) (t : Array Bool) : Array Bool :=
  (List.range n).foldl (init := t) fun t i =>
    (Array.range t.size).map fun v =>
      if v.testBit i then t.getD v false ^^ t.getD (v ^^^ 2 ^ i) false else t.getD v false

/-- The number of ones in the low `n` bits of `v`. -/
def weight (n v : Nat) : Nat := (List.range n).countP v.testBit

/-- The algebraic degree: the largest number of variables in a monomial. The zero function has no
monomial, and the result for it is zero. -/
def degree (n : Nat) (f : BitVec n → Bool) : Nat :=
  let t := anf n (table n f)
  (List.range t.size).foldl (fun d v => if t.getD v false then max d (weight n v) else d) 0

-- The method gives the known degree of small functions.
#guard degree 3 (fun v => v[0] && v[1] ^^ v[2]) == 2
#guard degree 3 (fun _ => true) == 0
#guard degree 3 (fun _ => false) == 0

-- Bit `i` of the sum has degree `i + 1`. The top bit has degree `k`.
#guard (List.range 6).all fun k => (List.range k).all fun i =>
  degree (k + k) (fun v => (addWord k v).getLsbD i) == i + 1

/-- The top bit of the sum of three `k`-bit words. -/
def top3 (k : Nat) (v : BitVec (3 * k)) : Bool :=
  (v.extractLsb' 0 k + v.extractLsb' k k + v.extractLsb' (2 * k) k).getLsbD (k - 1)

-- For `k = 3, 4, 5`, the top bit of a sum of three words has degree `2 * k - 3`. This is the reason
-- for the bound `2 * k - 4` for three arithmetic shares. The degree of this bit gives no larger bound
-- here. For `k = 2` the degree is two, and the bound `k - 1` for two shares is the better one.
#guard [3, 4, 5].all fun k => degree (3 * k) (top3 k) == 2 * k - 3
#guard degree 6 (top3 2) == 2

/-! ### Evaluation of circuits with two input shares -/

/-- All functions from `Fin n` to `Bool`. -/
def bits (n : Nat) : List (Fin n → Bool) :=
  (List.range (2 ^ n)).map fun v i => v.testBit i

/-- The input shares for the secrets `s` and the first shares `m`. -/
def share {a k : Nat} (s m : Fin (a * k) → Bool) : Fin a × Fin k → Fin 2 → Bool := fun p l =>
  let i := finProdFinEquiv p
  if l = 0 then m i else m i ^^ s i

section

variable {a k nO : Nat} {κ : Type} (c : MaskedCircuit boolSignature (Fin a × Fin k) κ 2 nO)

/-- For the secrets `s`, the number of sample points for which wire `w` is one. -/
def ones (w : Option (Wire c.inputCount c.size)) (s : Fin (a * k) → Bool) : Nat :=
  ((bits (a * k)).map fun m => (bits c.randCount).countP fun r =>
    (c.toGadget boolInterp).wire w (share s m) r).sum

/-- One probe gives no information: the distribution of each wire is the same for all secrets. -/
def firstOrder : Bool :=
  ((List.finRange c.inputCount).map Wire.input ++ (List.finRange c.size).map Wire.gate).all fun w =>
    (bits (a * k)).all fun s => ones c (some w) s == ones c (some w) fun _ => false

/-- Examine the outputs for all input shares and all random bits. The function `ok` gets the input
shares and the output shares as words. -/
def allOutputs (c : MaskedCircuit boolSignature (Fin a × Fin k) (Fin 1 × Fin k) 2 nO)
    (ok : (Fin a → Fin 2 → BitVec k) → (Fin nO → BitVec k) → Bool) : Bool :=
  (bits (a * k)).all fun s => (bits (a * k)).all fun m => (bits c.randCount).all fun r =>
    let x := wordShares (share s m)
    ok x ((c.toGadget boolInterp).packWords.output x r 0)

/-- Each output share of a circuit with one output word is a wire. -/
def outputsAreWires {ι : Type} {nI k' : Nat}
    (c : MaskedCircuit boolSignature ι (Fin 1 × Fin k') nI nO) : Bool :=
  (List.finRange k').all fun b => (List.finRange nO).all fun j => (c.out (0, b) j).isSome

end

/-- A circuit with one input for each bit as a circuit on `a` words of `k` bits. -/
def onWords {a k o nO : Nat} (c : MaskedCircuit boolSignature (Fin (a * k)) (Fin o) 2 nO) :
    MaskedCircuit boolSignature (Fin a × Fin k) (Fin 1 × Fin o) 2 nO :=
  { inputCount := c.inputCount
    randCount := c.randCount
    size := c.size
    program := c.program
    src := fun q => (c.src q).map (fun p => (finProdFinEquiv.symm p.1, p.2)) id
    out := fun p j => c.out p.2 j }

/-- The sum of a tuple of words. -/
def addAll {n k : Nat} (y : Fin n → BitVec k) : BitVec k :=
  (List.finRange n).foldr (fun j s => y j + s) 0

/-! ### The conversion from Boolean masking to arithmetic masking without AND gates -/

#guard (List.range 9).all fun k => (trivialB2A k).andCount == 0 && (trivialB2A k).size == k + 1 &&
  outputsAreWires (trivialB2A k)

-- The first output share is the secret. The second output share is zero.
#guard (List.range 6).all fun k => allOutputs (trivialB2A k) fun x y =>
  y 0 == (x 0 0 ^^^ x 0 1) && y 1 == 0 && y 0 + y 1 == x 0 0 ^^^ x 0 1

-- The circuit is not first-order probing secure. The decision procedure of the library and the
-- comparison of the single wires agree.
#guard !decide (IsProbingSecure ((trivialB2A 1).toGadget boolInterp) (boolEncoding 2) 1)
#guard [1, 2, 3].all fun k => !firstOrder (trivialB2A k)

/-! ### Conversions with first-order security

`Masking.one_le_andCount_of_b2a` needs a correct and first-order probing secure circuit with at most
five output shares. The circuit `b2a2` shows that the hypotheses can hold. It has two output shares
and two AND gates. -/

/-- A conversion of 2-bit words. The second output share is the random word `(r, s)`. The first
output share is the difference of the secret and this word. The secret low bit is `x`, and the borrow
into bit one is `r ⊕ x r`. -/
def b2a2Body : BuildM boolSignature (1 * 2 * 2 + 2) (List (List WireId)) := do
  let x₀ := shareId 2 0 0
  let x₁ := shareId 2 0 1
  let y₀ := shareId 2 1 0
  let y₁ := shareId 2 1 1
  let r ← freshRand (randId 2 2 0)
  let s ← freshRand (randId 2 2 0)
  let u ← Bit.xor x₀ r
  let a ← Bit.xor u x₁
  let t₀ ← Bit.and x₀ r
  let t₁ ← Bit.and x₁ r
  let h ← Bit.xor y₀ s
  let h ← Bit.xor h y₁
  let h ← Bit.xor h t₀
  let h ← Bit.xor h t₁
  let h ← Bit.xor h r
  return [[a, r], [h, s]]

/-- The conversion with two output shares and two AND gates. -/
def b2a2 : MaskedCircuit boolSignature (Fin 1 × Fin 2) (Fin 1 × Fin 2) 2 2 :=
  onWords (MaskedCircuit.build (1 * 2) 2 2 2 2 b2a2Body)

#guard MaskedCircuit.buildOk (1 * 2) 2 2 2 2 b2a2Body && outputsAreWires b2a2
#guard b2a2.andCount == 2 && b2a2.size == 9
#guard allOutputs b2a2 fun x y => addAll y == x 0 0 ^^^ x 0 1
#guard firstOrder b2a2

-- The conversion with six output shares and no AND gate. The library proves these facts also.
#guard MaskedCircuit.buildOk 2 2 6 2 2 affineB2ABody && outputsAreWires affineB2A
#guard affineB2A.andCount == 0 && affineB2A.size == 10
#guard allOutputs affineB2A fun x y => addAll y == x 0 0 ^^^ x 0 1
#guard firstOrder affineB2A

/-! ### A concrete masked addition of 2-bit words

The circuit has two shares, one random bit, and one masked AND gate for the carry. -/

/-- Inputs: the bits `a₀`, `a₁`, `b₀`, `b₁`, with two shares for each bit. -/
def add2Body : BuildM boolSignature (2 * 2 * 2 + 1) (List (List WireId)) := do
  let a₀ := shareId 2 0
  let a₁ := shareId 2 1
  let b₀ := shareId 2 2
  let b₁ := shareId 2 3
  let z ← freshRand (randId 4 2 0)
  -- The carry `a₀ b₀`, with the masked AND gate of `Masking.domAnd`.
  let p₀₀ ← Bit.and (a₀ 0) (b₀ 0)
  let p₀₁ ← Bit.and (a₀ 0) (b₀ 1)
  let p₁₀ ← Bit.and (a₀ 1) (b₀ 0)
  let p₁₁ ← Bit.and (a₀ 1) (b₀ 1)
  let q₀₁ ← Bit.xor p₀₁ z
  let q₁₀ ← Bit.xor p₁₀ z
  let c₀ ← Bit.xor p₀₀ q₀₁
  let c₁ ← Bit.xor p₁₁ q₁₀
  -- The sum bits.
  let s₀ ← Bit.xor (a₀ 0) (b₀ 0)
  let s₁ ← Bit.xor (a₀ 1) (b₀ 1)
  let t₀ ← Bit.xor (a₁ 0) (b₁ 0)
  let t₁ ← Bit.xor (a₁ 1) (b₁ 1)
  let u₀ ← Bit.xor t₀ c₀
  let u₁ ← Bit.xor t₁ c₁
  return [[s₀, s₁], [u₀, u₁]]

/-- The masked addition of 2-bit words. -/
def add2 : MaskedCircuit boolSignature (Fin 2 × Fin 2) (Fin 1 × Fin 2) 2 2 :=
  onWords (MaskedCircuit.build (2 * 2) 2 2 2 1 add2Body)

#guard MaskedCircuit.buildOk (2 * 2) 2 2 2 1 add2Body && outputsAreWires add2
#guard add2.andCount == 4 && add2.size == 14
#guard allOutputs add2 fun x y => y 0 ^^^ y 1 == (x 0 0 ^^^ x 0 1) + (x 1 0 ^^^ x 1 1)
#guard firstOrder add2

/-! ### The theorems on concrete parameters -/

/-- An upper bound for the multiplicative complexity of AND: the transfer theorem on the masked
circuit `Masking.domAnd`, which has four AND gates. -/
example : multiplicativeComplexity (fun (s : Fin 2 → Bool) (_ : Fin 1) => s 0 && s 1) ≤ 4 :=
  multiplicativeComplexity_le_andCount domAnd (by decide) domAnd_implements

/-- The circuit `Masking.domAnd` is a correct and first-order probing secure circuit for AND. Thus
the smallest cost in `Masking.multiplicativeComplexity_le_probingComplexity` is finite here. -/
example : IsProbingSecureImpl boolInterp (boolEncoding 2) (boolEncoding 2)
    (fun (s : Fin 2 → Bool) (_ : Fin 1) => s 0 && s 1) 1 domAnd :=
  ⟨fun k j => by fin_cases k; fin_cases j <;> rfl, domAnd_implements, domAnd_isProbingSecure⟩

/-- The exact value for the addition of 32-bit words. -/
example : multiplicativeComplexity (addBits 32) = 31 := multiplicativeComplexity_addBits 32

/-- A lower bound for each correct conversion from arithmetic masking to Boolean masking of 32-bit
words with three shares on each side. -/
example (c : MaskedCircuit boolSignature (Fin 1 × Fin 32) (Fin 1 × Fin 32) 3 3)
    (h : Implements (c.toGadget boolInterp).packWords (addEncoding 3 (BitVec 32))
      (xorEncoding 3 32) fun x => x) : 60 ≤ c.andCount :=
  le_andCount_of_a2b_three (by decide) c h

end MaskingTest.AndCount
