/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.RandomFreeB2A.Composition
import Masking.Explore.RandomFreeB2A.NonInterference
import Masking.Explore.RandomFreeB2A.WordTwo

/-!
# Checks of the conversions without randomness

These checks are evaluations. They are not proofs. The theorems are in
`Masking.Explore.RandomFreeB2A`.

The decision procedure of `IsProbingSecure` enumerates each set of wires. Thus it is practical for
the bit-level circuit with `k = 2` only. For the other parameters, the functions `wordLeaks` and
`bitLeaks` compare the distribution of each wire for each secret. They use the wires of the
gadget.
-/

namespace MaskingTest.RandomFreeB2A

open Masking Masking.RandomFreeB2A Cslib.Circuits

/-! ### The notions of the model on the two-bit construction -/

-- The five-gate construction of the research note.
#guard (bitB2A 2).size == 5
#guard decide (IsRandomFreeB2ABits (bitB2A 2))
#guard !decide (IsNI ((bitB2A 2).toGadget boolInterp) 1)

/-! ### The distribution of each wire -/

/-- The number of times that each value occurs. Two lists with the same counts have the same
distribution. -/
def counts (size : Nat) (l : List Nat) : List Nat := (List.range size).map (l.count ·)

/-- All words of `k` bits. -/
def allWords (k : Nat) : List (BitVec k) := (List.range (2 ^ k)).map (BitVec.ofNat k)

/-- The identifiers of the wires of a word-level circuit whose distribution depends on the
secret. -/
def wordLeaks {k : Nat} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2) : List Nat :=
  (List.range (c.inputCount + c.size)).filter fun id =>
    let dist (s : BitVec k) := counts (2 ^ k) <| (allWords k).map fun a =>
      ((c.toGadget (wordInterp k)).wire (resolve c.inputCount c.size id)
        (fun _ => ![a, a ^^^ s]) (fun _ => 0)).toNat
    let d := dist 0
    (allWords k).any fun s => dist s != d

/-- The word-level circuit gives a correct result for each input. -/
def wordCorrect {k : Nat} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2) : Bool :=
  (allWords k).all fun a => (allWords k).all fun r =>
    let y := (c.toGadget (wordInterp k)).output (fun _ => ![a, r]) (fun _ => 0) 0
    y 0 + y 1 == a ^^^ r

/-- The identifiers of the wires of a bit-level circuit whose distribution depends on the
secret. -/
def bitLeaks {k : Nat} (c : MaskedCircuit boolSignature (Fin k) (Fin k) 2 2) : List Nat :=
  (List.range (c.inputCount + c.size)).filter fun id =>
    let dist (s : BitVec k) := ((allWords k).filter fun a =>
      (c.toGadget boolInterp).wire (resolve c.inputCount c.size id)
        (fun i => ![a.getLsbD i, (a ^^^ s).getLsbD i]) (fun _ => false)).length
    let d := dist 0
    (allWords k).any fun s => dist s != d

/-- The bit-level circuit gives a correct result for each input. -/
def bitCorrect {k : Nat} (c : MaskedCircuit boolSignature (Fin k) (Fin k) 2 2) : Bool :=
  (allWords k).all fun a => (allWords k).all fun r =>
    let y := packShares ((c.toGadget boolInterp).output
      (fun i => ![a.getLsbD i, r.getLsbD i]) (fun _ => false))
    y 0 + y 1 == a ^^^ r

#guard wordCorrect (wordB2A 1) && (wordLeaks (wordB2A 1)).isEmpty
#guard wordCorrect (wordB2A 2) && (wordLeaks (wordB2A 2)).isEmpty
#guard wordCorrect (wordB2A 3) && (wordLeaks (wordB2A 3)).isEmpty
#guard wordB2ATwo.size == 6 && wordCorrect wordB2ATwo && (wordLeaks wordB2ATwo).isEmpty
#guard bitCorrect (bitB2A 1) && (bitLeaks (bitB2A 1)).isEmpty
#guard bitCorrect (bitB2A 2) && (bitLeaks (bitB2A 2)).isEmpty
#guard bitCorrect (bitB2A 3) && (bitLeaks (bitB2A 3)).isEmpty

/-! ### Negative controls

These circuits are correct and they leak. They show that the two functions find a leak. -/

/-- The circuit of Goubin with the mask `a <<< 1` in place of the random word. It does not clear
bit 0 of the shares. -/
def naiveB2A (k : Nat) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 0 do
    let γ ← Word.shl 0 1
    let t ← Word.xor 0 γ
    let t ← Word.sub t γ
    let t ← Word.xor t 0
    let g ← Word.xor γ 1
    let a ← Word.xor 0 g
    let a ← Word.sub a g
    let a ← Word.xor a t
    pure [[a, 1]]

-- One wire leaks: the wire 7 is `a ⊕ γ ⊕ r`, and its bit 0 is bit 0 of the secret.
-- The circuit `wordB2A` clears bit 0 of the shares for this reason.
#guard [1, 2, 3, 4].all fun k => wordCorrect (naiveB2A k) && wordLeaks (naiveB2A k) == [7]

/-- A bit-level circuit for three bits that computes the borrow without a mask. -/
def unmaskedB2A : MaskedCircuit boolSignature (Fin 3) (Fin 3) 2 2 :=
  MaskedCircuit.build 3 2 2 3 0 do
    let b₁ ← Bit.and 0 1
    let a₁ ← Bit.xor 2 b₁
    let b₂ ← bitMux 2 3 b₁
    let a₂ ← Bit.xor 4 b₂
    pure [[0, 1], [a₁, 3], [a₂, 5]]

#guard bitCorrect unmaskedB2A && !(bitLeaks unmaskedB2A).isEmpty

end MaskingTest.RandomFreeB2A
