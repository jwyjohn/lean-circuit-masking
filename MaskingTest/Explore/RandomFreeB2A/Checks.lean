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

-- The word-level circuit with 6 gates is not 1-NI.
#guard !decide (IsNI (wordB2ATwo.toGadget (wordInterp 2)) 1)

-- The first output share of `wordB2A 2` depends on the two input shares. The decision procedure of
-- `IsNI` is not practical for this circuit. The four inputs `(0, 0), (0, 1), (1, 0), (1, 1)` give the
-- values `0, 0, 1, 3`. The last two values show the dependence on the second share. The first and
-- the third value show the dependence on the first share. Without randomness, a probe on this
-- output thus needs two shares for the simulation.
#guard [(0, 0), (0, 1), (1, 0), (1, 1)].map (fun p : BitVec 2 × BitVec 2 =>
  ((wordB2A 2).toGadget (wordInterp 2)).output (fun _ => ![p.1, p.2]) (fun _ => 0) 0 0) ==
    [0, 0, 1, 3]

/-! ### The distribution of each wire

The next functions examine circuits without random values only. Thus each function has an argument
`h` that proves `c.randCount = 0`. -/

/-- The random values of a circuit without random values. -/
def noRand {V : Type} {n : Nat} (h : n = 0) (q : Fin n) : V := (Fin.cast h q).elim0

/-- The number of times that each value below `size` occurs. Two lists with the same counts have the
same distribution if all values of the two lists are below `size`. The function does not count a
larger value: for `size = 1`, the lists `[0]` and `[0, 1]` have the same counts. -/
def counts (size : Nat) (l : List Nat) : List Nat := (List.range size).map (l.count ·)

/-- All words of `k` bits. -/
def allWords (k : Nat) : List (BitVec k) := (List.range (2 ^ k)).map (BitVec.ofNat k)

/-- The identifiers of the wires of a word-level circuit whose distribution depends on the
secret. -/
def wordLeaks {k : Nat} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (h : c.randCount = 0 := by rfl) : List Nat :=
  (List.range (c.inputCount + c.size)).filter fun id =>
    -- Each value is a word of `k` bits. Thus it is below `2 ^ k`, as `counts` needs.
    let dist (s : BitVec k) := counts (2 ^ k) <| (allWords k).map fun a =>
      ((c.toGadget (wordInterp k)).wire (resolve c.inputCount c.size id)
        (fun _ => ![a, a ^^^ s]) (noRand h)).toNat
    let d := dist 0
    (allWords k).any fun s => dist s != d

/-- The word-level circuit gives a correct result for each input. -/
def wordCorrect {k : Nat} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (h : c.randCount = 0 := by rfl) : Bool :=
  (allWords k).all fun a => (allWords k).all fun r =>
    let y := (c.toGadget (wordInterp k)).output (fun _ => ![a, r]) (noRand h) 0
    y 0 + y 1 == a ^^^ r

/-- The identifiers of the wires of a bit-level circuit whose distribution depends on the
secret. -/
def bitLeaks {k : Nat} (c : MaskedCircuit boolSignature (Fin k) (Fin k) 2 2)
    (h : c.randCount = 0 := by rfl) : List Nat :=
  (List.range (c.inputCount + c.size)).filter fun id =>
    let dist (s : BitVec k) := ((allWords k).filter fun a =>
      (c.toGadget boolInterp).wire (resolve c.inputCount c.size id)
        (fun i => ![a.getLsbD i, (a ^^^ s).getLsbD i]) (noRand h)).length
    let d := dist 0
    (allWords k).any fun s => dist s != d

/-- The bit-level circuit gives a correct result for each input. -/
def bitCorrect {k : Nat} (c : MaskedCircuit boolSignature (Fin k) (Fin k) 2 2)
    (h : c.randCount = 0 := by rfl) : Bool :=
  (allWords k).all fun a => (allWords k).all fun r =>
    let y := packShares ((c.toGadget boolInterp).output
      (fun i => ![a.getLsbD i, r.getLsbD i]) (noRand h))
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

/-- The circuit of Goubin with the mask `a <<< 1` in place of the random word. It has 8 gates. It does
not clear bit 0 of the shares, and it has no selection at the end. Thus it is step 2 of `wordB2A`
without the steps 1 and 3. -/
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

/-- The six operations of `wordB2ATwo` for each word size. -/
def wideTwoB2A (k : Nat) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 0 do
    let d ← Word.shl 0 1
    let e ← Word.shl 1 1
    let t ← Word.xor 0 e
    let u ← Word.and t d
    let o ← Word.or d 0
    let b ← Word.sub u o
    pure [[b, 1]]

-- The six operations are correct for `k = 2` and not for `k = 3`: the shares `a = 1` and `r = 0`
-- give the first output `5`, and `5 + 0` is not the secret `1`.
#guard wordCorrect (wideTwoB2A 2) && !wordCorrect (wideTwoB2A 3)
#guard ((wideTwoB2A 3).toGadget (wordInterp 3)).output (fun _ => ![1, 0]) (fun _ => 0) 0 0 == 5

end MaskingTest.RandomFreeB2A
