/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Masked
public import Masking.Gadgets.KoggeStone.Carry

/-!
# The circuit of the arithmetic to Boolean conversion with logarithmic cost

The secret is `x = A + r`. The result is `x'` with `x = x' ⊕ r`.
Goubin's algorithm computes the carries one after the other. The circuit `Masking.goubinA2B k` has
`5 * k + 5` gates for `k ≥ 1`.
Coron, Großschädl, Tibouchi, and Vadnala (FSE 2015) compute the carries with the recursion of
Kogge and Stone on masked words. The cost of the circuit `Masking.ksA2B k` of this file is
logarithmic in the word size `k`.

## The source of the circuit

**The circuit of this file is a reconstruction. It was not compared with the paper.**
The full text of the FSE 2015 paper was not available to this project.
The theorems about cost, correctness, and security are theorems about `Masking.ksA2B`. They are not
theorems about the algorithm in the paper: the sequence of the gates and the use of the masks can
be different.
These parts come from a source that was read (Jungk, Petri, Stöttinger, TCHES 2018): the
Kogge-Stone recursion, the number of steps `max ⌈log2 (k - 1)⌉ 1`, and the structure "one secure
shift and one secure AND for each word and for each step".
The sequence of the gates in the subcircuits, the first gates, and the last gates are the work of
this project. The gate counts 8 (`ksSecAnd`), 4 (`ksSecShift`), and 28 for each loop step agree
with the counts that search results give for the paper.

## The masks

The circuit has three random words `s, t, u`. At the start of each step the words are
`p ⊕ s` and `g ⊕ s`. A secure shift changes the mask from `s` to `t`. A secure AND has inputs with
the masks `s` and `t`, and an output with the mask `u`.

## Main definitions

* `Masking.ksSecShift`, `Masking.ksSecAnd`, `Masking.ksSecXor`: the three secure operations.
* `Masking.ksInit`, `Masking.ksStep`, `Masking.ksLoop`, `Masking.ksFinal`: the parts of the
  conversion.
* `Masking.ksA2B k`: the circuit of the conversion.

## References

* P. M. Kogge, H. S. Stone, *A Parallel Algorithm for the Efficient Solution of a General Class of
  Recurrence Equations*, IEEE Transactions on Computers 1973.
* L. Goubin, *A Sound Method for Switching between Boolean and Arithmetic Masking*, CHES 2001.
* J.-S. Coron, J. Großschädl, M. Tibouchi, P. K. Vadnala, *Conversion from Arithmetic to Boolean
  Masking with Logarithmic Complexity*, FSE 2015.
* B. Jungk, R. Petri, M. Stöttinger, *Efficient Side-Channel Protections of ARX Ciphers*,
  TCHES 2018.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k N : ℕ}

/-- The secure shift. The input is `x ⊕ s`. The output is `(x ≪ j) ⊕ t`. It has 4 gates. -/
def ksSecShift (x s t : WireId) (j : ℕ) : BuildM (wordSignature k) N WireId := do
  let w ← Word.shl x j
  let y ← Word.xor t w
  let w ← Word.shl s j
  Word.xor y w

/-- The secure AND. The inputs are `x ⊕ s` and `y ⊕ t`. The output is `(x ∧ y) ⊕ u`.
It has 8 gates. -/
def ksSecAnd (x y s t u : WireId) : BuildM (wordSignature k) N WireId := do
  let w ← Word.and x y
  let z ← Word.xor u w
  let w ← Word.and x t
  let z ← Word.xor z w
  let w ← Word.and s y
  let z ← Word.xor z w
  let w ← Word.and s t
  Word.xor z w

/-- The secure XOR. The inputs are `x ⊕ s` and `y ⊕ u`. The output is `x ⊕ y ⊕ s`.
It has 2 gates. -/
def ksSecXor (x y u : WireId) : BuildM (wordSignature k) N WireId := do
  let z ← Word.xor x y
  Word.xor z u

/-- The first part: the propagate word `a ⊕ r` and the generate word `a ∧ r` with the mask `s`.
It has 7 gates. -/
def ksInit (a r s t : WireId) : BuildM (wordSignature k) N (WireId × WireId) := do
  let p ← Word.xor a s
  let p ← Word.xor p r
  let w ← Word.xor a t
  let w ← Word.and w r
  let g ← Word.xor s w
  let w ← Word.and t r
  let g ← Word.xor g w
  pure (p, g)

/-- One step with the shift distance `j`. The wires `p` and `g` carry the propagate word and the
generate word with the mask `s`. The last two gates change the mask of the new propagate word
from `u` to `s`. It has 28 gates. -/
def ksStep (s t u p g : WireId) (j : ℕ) : BuildM (wordSignature k) N (WireId × WireId) := do
  let h ← ksSecShift g s t j
  let v ← ksSecAnd p h s t u
  let g ← ksSecXor g v u
  let h ← ksSecShift p s t j
  let q ← ksSecAnd p h s t u
  let q ← Word.xor q s
  let q ← Word.xor q u
  pure (q, g)

/-- The loop: `m` steps that start with the step number `i`. -/
def ksLoop (s t u : WireId) :
    ℕ → ℕ → WireId × WireId → BuildM (wordSignature k) N (WireId × WireId)
  | 0, _, pg => pure pg
  | m + 1, i, pg => do
      let pg ← ksStep s t u pg.1 pg.2 (2 ^ i)
      ksLoop s t u m (i + 1) pg

/-- The last part: the last step for the generate word only, then the sum. It has 18 gates. -/
def ksFinal (a s t u p g : WireId) (j : ℕ) : BuildM (wordSignature k) N WireId := do
  let h ← ksSecShift g s t j
  let v ← ksSecAnd p h s t u
  let g ← ksSecXor g v u
  let w ← Word.shl g 1
  let x ← Word.xor a w
  let w ← Word.shl s 1
  Word.xor x w

/-- The program of the arithmetic to Boolean conversion with the Kogge-Stone recursion.
The inputs are the arithmetic shares `A` and `r`. The outputs are the Boolean shares `x'`
and `r`. This is a reconstruction. See the module documentation. -/
def ksA2BBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 3) (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let s ← freshRand (randId 1 2 0)
  let t ← freshRand (randId 1 2 0)
  let u ← freshRand (randId 1 2 0)
  let pg ← ksInit a r s t
  let pg ← ksLoop s t u (ksRounds k - 1) 0 pg
  let x ← ksFinal a s t u pg.1 pg.2 (2 ^ (ksRounds k - 1))
  pure [[x, r]]

/-- The circuit of the arithmetic to Boolean conversion with the Kogge-Stone recursion. -/
def ksA2B (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 3 (ksA2BBody k)

/-- The conversion uses three random words. -/
theorem ksA2B_randCount (k : ℕ) : (ksA2B k).randCount = 3 := rfl

end Masking
