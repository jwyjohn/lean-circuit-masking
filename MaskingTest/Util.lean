/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Functions for the checks by evaluation
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-- One step of a linear congruential generator. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A list of `m` pseudo-random `k`-bit words. -/
def words (k : Nat) : Nat → Nat → List (BitVec k)
  | 0, _ => []
  | m + 1, s => BitVec.ofNat k (lcg s / 2 ^ 20) :: words k m (lcg s)

/-- The numbers `a, a + 1, …, b - 1`. -/
def fromTo (a b : Nat) : List Nat := (List.range (b - a)).map (a + ·)

/-- The XOR of a list of words. -/
def xorL {k : Nat} (l : List (BitVec k)) : BitVec k := l.foldr (· ^^^ ·) 0

/-- The sum of a list of words. -/
def addL {k : Nat} (l : List (BitVec k)) : BitVec k := l.foldr (· + ·) 0

/-- The gadget of a word-level circuit. -/
abbrev gadget (k : Nat) {ι κ : Type} {nI nO : Nat}
    (c : MaskedCircuit (wordSignature k) ι κ nI nO) :=
  c.toGadget (wordInterp k)

/-- The output shares of a circuit with one input sharing. -/
def out1 {k nI nO : Nat} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) nI nO)
    (xs rs : List (BitVec k)) : List (BitVec k) :=
  (List.finRange nO).map fun j =>
    (gadget k c).output (fun _ i => xs.getD i.val 0) (fun q => rs.getD q.val 0) 0 j

/-- The output shares of a circuit with two input sharings. -/
def out2 {k n : Nat} (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n)
    (as bs rs : List (BitVec k)) : List (BitVec k) :=
  (List.finRange n).map fun j =>
    (gadget k c).output (fun a i => if a = 0 then as.getD i.val 0 else bs.getD i.val 0)
      (fun q => rs.getD q.val 0) 0 j

/-- Examine a circuit with one input sharing on pseudo-random inputs.
The function `decIn` gives the secret of the input shares.
The function `decOut` gives the secret of the output shares. -/
def check1 {k n : Nat} (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (decIn decOut : List (BitVec k) → BitVec k) (trials : Nat) : Bool :=
  (List.range trials).all fun s =>
    let xs := words k n (s * 7919 + 13)
    let rs := words k c.randCount (s * 104729 + 5)
    decOut (out1 c xs rs) == decIn xs

/-- Examine a circuit with two input sharings on pseudo-random inputs. -/
def check2 {k n : Nat} (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n)
    (dec : List (BitVec k) → BitVec k) (op : BitVec k → BitVec k → BitVec k) (trials : Nat) :
    Bool :=
  (List.range trials).all fun s =>
    let as := words k n (s * 7919 + 13)
    let bs := words k n (s * 31337 + 17)
    let rs := words k c.randCount (s * 104729 + 5)
    dec (out2 c as bs rs) == op (dec as) (dec bs)

end MaskingTest
