/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# An AND gadget with three shares and two random bits

The checks are evaluations by the compiler. They are not proofs.

The AND gadget `and32` has three shares and two random bits. The evaluation says that it is
second-order non-interfering. Thus the bound `d ≤ m` is tight for `d = 2` on bits.

The decision procedure of `Masking.IsNI` examines each set of wires. It is too slow for this gadget.
The function `isNI2` examines the sets with one wire and with two wires only.
-/

namespace MaskingTest.MultRandomness

open Masking Masking.MultRandomness Cslib.Circuits

/-- An AND gadget with three shares and two random bits.
`c₀ = ((a₀b₀ ⊕ r₀) ⊕ a₀b₂) ⊕ a₂b₀`, `c₁ = ((a₁b₁ ⊕ r₁) ⊕ a₀b₁) ⊕ a₁b₀`,
`c₂ = (((a₂b₂ ⊕ r₀) ⊕ r₁) ⊕ a₁b₂) ⊕ a₂b₁`.
Belaïd et al. (EUROCRYPT 2016) give a gadget with these parameters. This gadget is a reconstruction,
not compared with the paper. -/
def and32Body : BuildM boolSignature (2 * 3 + 2) (List (List WireId)) := do
  let a := shareId 3 0
  let b := shareId 3 1
  let r₀ ← freshRand (randId 2 3 0)
  let r₁ ← freshRand (randId 2 3 0)
  let p₀₀ ← Bit.and (a 0) (b 0)
  let p₀₂ ← Bit.and (a 0) (b 2)
  let p₂₀ ← Bit.and (a 2) (b 0)
  let p₁₁ ← Bit.and (a 1) (b 1)
  let p₀₁ ← Bit.and (a 0) (b 1)
  let p₁₀ ← Bit.and (a 1) (b 0)
  let p₂₂ ← Bit.and (a 2) (b 2)
  let p₁₂ ← Bit.and (a 1) (b 2)
  let p₂₁ ← Bit.and (a 2) (b 1)
  let u ← Bit.xor p₀₀ r₀
  let u ← Bit.xor u p₀₂
  let c₀ ← Bit.xor u p₂₀
  let v ← Bit.xor p₁₁ r₁
  let v ← Bit.xor v p₀₁
  let c₁ ← Bit.xor v p₁₀
  let w ← Bit.xor p₂₂ r₀
  let w ← Bit.xor w r₁
  let w ← Bit.xor w p₁₂
  let c₂ ← Bit.xor w p₂₁
  pure [[c₀, c₁, c₂]]

/-- The AND gadget with three shares and two random bits. -/
def and32 : MaskedCircuit boolSignature (Fin 2) (Fin 1) 3 3 :=
  MaskedCircuit.build 2 3 3 1 2 and32Body

#guard MaskedCircuit.buildOk 2 3 3 1 2 and32Body
#guard and32.randCount = 2
#guard decide (Implements (and32.toGadget boolInterp) (boolEncoding 3) (boolEncoding 3)
  (fun s _ => s 0 && s 1))

/-- The bits of a number. -/
def bits (m v : Nat) : Array Bool := Array.ofFn fun i : Fin m => v.testBit i

/-- The values of all wires that are not the constant wire, for each input `x < 64` and each value
of the randomness. The index is `2 ^ randCount * x + r`. The bits 0, 1, 2 of `x` are the shares of
the first input. The bits 3, 4, 5 are the shares of the second input. -/
def table (c : MaskedCircuit boolSignature (Fin 2) (Fin 1) 3 3) : Array (Array Bool) :=
  Array.ofFn fun i : Fin (64 * 2 ^ c.randCount) =>
    let x := bits 6 (i.val / 2 ^ c.randCount)
    let r := bits c.randCount (i.val % 2 ^ c.randCount)
    let val := (c.toGadget boolInterp).wire
    Array.ofFn fun w : Fin (c.inputCount + c.size) =>
      val (resolve c.inputCount c.size w) (fun u j => x.getD (3 * u.val + j.val) false)
        (fun q => r.getD q.val false)

/-- The counts of the four values of a pair of wires, for one input. -/
def counts (m : Nat) (t : Array (Array Bool)) (w v x : Nat) : List Nat :=
  let obs := (List.range (2 ^ m)).map fun r =>
    let row := t.getD (2 ^ m * x + r) #[]
    (row.getD w false).toNat + 2 * (row.getD v false).toNat
  (List.range 4).map fun o => obs.countP (· == o)

/-- The pair of wires has a distribution that depends only on the shares in the bit mask `S`. -/
def simulatableFrom (m : Nat) (t : Array (Array Bool)) (w v S : Nat) : Bool :=
  (List.range 64).all fun x => counts m t w v x == counts m t w v (x &&& S)

/-- The bit masks with at most `k` shares of each input. -/
def masks (k : Nat) : List Nat :=
  (List.range 64).filter fun S =>
    ((List.range 3).countP (S.testBit ·)) ≤ k && ((List.range 3).countP (S.testBit <| 3 + ·)) ≤ k

/-- Second-order non-interference for a circuit with three shares on bits: each wire is simulatable
from one share of each input, and each pair of wires from two shares of each input. -/
def isNI2 (c : MaskedCircuit boolSignature (Fin 2) (Fin 1) 3 3) : Bool :=
  let t := table c
  let n := c.inputCount + c.size
  (List.range n).all fun w =>
    ((masks 1).any (simulatableFrom c.randCount t w w)) &&
      (List.range w).all fun v => (masks 2).any (simulatableFrom c.randCount t w v)

#guard isNI2 and32

/-- A part of `and32` with a bad sequence of the additions: `c₀ = ((a₀b₀ ⊕ a₀b₂) ⊕ a₂b₀) ⊕ r₀`.
The sum without `r₀` is a wire. It needs two shares of the first input.
This is a negative control for `isNI2`. -/
def and32BadBody : BuildM boolSignature (2 * 3 + 2) (List (List WireId)) := do
  let a := shareId 3 0
  let b := shareId 3 1
  let r₀ ← freshRand (randId 2 3 0)
  let r₁ ← freshRand (randId 2 3 0)
  let p₀₀ ← Bit.and (a 0) (b 0)
  let p₀₂ ← Bit.and (a 0) (b 2)
  let p₂₀ ← Bit.and (a 2) (b 0)
  let u ← Bit.xor p₀₀ p₀₂
  let u ← Bit.xor u p₂₀
  let c₀ ← Bit.xor u r₀
  pure [[c₀, r₁, c₀]]

/-- The circuit of the negative control. -/
def and32Bad : MaskedCircuit boolSignature (Fin 2) (Fin 1) 3 3 :=
  MaskedCircuit.build 2 3 3 1 2 and32BadBody

#guard !isNI2 and32Bad

-- The number of the sets of shares: `4 * 4` for at most one share, `7 * 7` for at most two shares.
#guard (masks 1).length = 16
#guard (masks 2).length = 49

end MaskingTest.MultRandomness
