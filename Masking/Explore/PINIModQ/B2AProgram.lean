/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecB2A
public import Masking.Explore.PINIMixed.Sharewise
public import Masking.Explore.PINIModQ.Privacy
public import Masking.Gadgets.ModQ.B2A

/-!
# Two tape laws for Boolean to arithmetic conversion

The word circuit takes the low bits of each arithmetic output for
a modulus dividing the number `2^k` of possible word values. The residue tape gadget presents
the extraction and modular circuit wires as words.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits PINIConv PINIMixed

/-- Retain the bits specified by the public mask `q - 1` in every share. -/
def lowShares (n k q : ℕ) : Rec.Circuit n k :=
  sharewise 1 n k fun _ => .bin .and (.inp 0) (.const (BitVec.ofNat k (q - 1)))

/-- Boolean to arithmetic conversion with full word randomness for `q ∣ 2 ^ k`. -/
def b2aQ (n k q : ℕ) : Rec.Circuit n k :=
  seqCircuit (lowShares n k q) (recB2A n k) (recB2A_wellFormed n k)

/-- Recombine the input and fill the remaining positions with zero for order zero. -/
def plainB2AQBody (n k : ℕ) :
    BuildM (wordSignature k) (1 * (n + 1) + 0) (List (List WireId)) := do
  let z ← Word.const 0
  let a ← recombineM (1 * (n + 1)) 0 (shareIds (n + 1) 0)
  pure [a :: List.replicate n z]

/-- The order zero witness on a nonempty sharing exposes the entire XOR. -/
def plainB2AQ (n k : ℕ) : Rec.Circuit (n + 1) k :=
  MaskedCircuit.build 1 (n + 1) (n + 1) 1 0 (plainB2AQBody n k)

/-- Retain all extraction wires and all observable wires of the modular circuit. -/
abbrev ResidueWire (n k q : ℕ) :=
  ExtractWire n k ⊕ Option (Wire (secB2A n k q).inputCount (secB2A n k q).size)

/-- Independent residues for the modular circuit. -/
abbrev ResidueTape (n k q : ℕ) := Fin (secB2A n k q).randCount → ZMod q

/-- Use the modular circuit with word extraction. Keep the low `k` bits of each
residue representative. For `0 < q` the tape supplies independent uniform residues.
For `0 < q ≤ 2 ^ k` each word holds the full representative. -/
def residueB2A (n k q : ℕ) :
    Gadget (Fin 1) (Fin 1) n n (BitVec k) (ResidueTape n k q) (ResidueWire n k q) where
  wire w x r := Sum.elim id (residueWord k)
    ((secB2AWord n k q).wire w (fun i j => .inl (x i j)) r)
  out := (secB2AWord n k q).out

end Masking.PINIModQ
