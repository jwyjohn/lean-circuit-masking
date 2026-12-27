/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.New.Conversions

/-!
# Exhaustive distribution checks for complete output tuples
-/

namespace MaskingTest

open Masking

private def readBit : Encoding 1 Bool := ⟨fun x => x 0⟩
private def alwaysFalse : Encoding 1 Bool := ⟨fun _ => false⟩

-- The target is attainable, but the input decoder cannot reach true.
example : ¬ UniformOnSharings (Gadget.wiring (Fin 1) 1 Bool) alwaysFalse alwaysFalse
    (fun _ => false) := by
  intro h
  obtain ⟨x, hx⟩ := h.2.1 true
  exact Bool.false_ne_true hx

-- The requested output secret has no valid sharing.
example : ¬ UniformOnSharings (Gadget.wiring (Fin 1) 1 Bool) readBit alwaysFalse
    (fun _ => true) := by
  intro h
  obtain ⟨y⟩ := h.2.2.1 true
  exact Bool.false_ne_true y.property

private def emptyCoins : Gadget (Fin 1) (Fin 1) 1 1 Bool Empty (Fin 1 × Fin 1) where
  wire w x _ := x w.1 w.2
  out i j := (i, j)

-- Both encodings admit both secrets, but there is no coin sample.
example : ¬ UniformOnSharings emptyCoins readBit readBit Bool.not := by
  intro h
  obtain ⟨r⟩ := h.1
  exact Empty.elim r

-- Both ports use the same second share. The four output positions are the wires.
private def twoPorts :
    Gadget (Fin 2) (Fin 2) 2 2 (BitVec 1) (BitVec 1) (Fin 2 × Fin 2) where
  wire w x r := ![x w.1 0 + x w.1 1 - r, r] w.2
  out i j := (i, j)

private abbrev sumBit := addEncoding 2 (BitVec 1)

#guard decide (Implements twoPorts sumBit sumBit id)
#guard decide (IsSNI twoPorts 1)
#guard decide (∀ x i, SameDist (fun r => twoPorts.output x r i)
  (fun y : sumBit.Sharing (sumBit.decode (x i)) => y.val))

private def zeroOutputs := twoPorts.output (fun _ _ => 0)

#guard (Finset.univ.image zeroOutputs).card == 2
#guard Fintype.card (Fin 2 → sumBit.Sharing 0) == 4
#guard !decide (SameDist zeroOutputs (fun y : Fin 2 → sumBit.Sharing 0 => fun i => (y i).val))

private abbrev Conversion (n k : ℕ) :=
  MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n

private def fixedLaw {n k : ℕ} (c : Conversion n k) : Bool :=
  decide (∀ x, SameDist (fun r => (c.toGadget (wordInterp k)).output x r 0)
    (fun y : (addEncoding n (BitVec k)).Sharing (xorSum (x 0)) => y.val))

private def sharedLaw {n k : ℕ} (c : Conversion n k) (E F : Encoding n (BitVec k)) : Bool :=
  decide (∀ s : BitVec k,
    SameDist (fun p : E.Sharing s × (Fin c.randCount → BitVec k) =>
      (c.toGadget (wordInterp k)).output (fun _ => p.1.val) p.2 0)
      (fun y : F.Sharing s => y.val))

#guard fixedLaw (oneWordB2A 2)
#guard fixedLaw (goubinSNI 2)
#guard fixedLaw (bczB2A 1 2)
#guard fixedLaw (bczB2A 2 2)
#guard fixedLaw (bczB2A 3 1)

#guard sharedLaw (goubinB2A 2) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
#guard sharedLaw (goubinA2B 2) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2)
#guard sharedLaw (goubinSNI 2) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
#guard sharedLaw (bczB2A 2 2) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
#guard sharedLaw (bczB2A 3 1) (xorEncoding 3 1) (addEncoding 3 (BitVec 1))

private def checkFibres (n k : ℕ) : Bool :=
  let c := bczB2A n k
  let q := 2 ^ k
  decide (q ^ (n - 1) ∣ Fintype.card (Fin c.randCount → BitVec k)) &&
    decide (∀ x, ∀ y : (addEncoding n (BitVec k)).Sharing (xorSum (x 0)),
      count (fun r => (c.toGadget (wordInterp k)).output x r 0) y.val =
        q ^ (bczRand n - (n - 1)))

#guard checkFibres 1 2
#guard checkFibres 2 2
#guard checkFibres 3 1

private def checkReduction (n k j : ℕ) : Bool :=
  let wide := (bczB2A n k).toGadget (wordInterp k)
  let narrow := (bczB2A n j).toGadget (wordInterp j)
  decide (∀ x, SameDist (fun r i => (wide.output x r 0 i).setWidth j)
    (fun r => narrow.output (fun l i => (x l i).setWidth j) r 0))

#guard checkReduction 2 2 1
#guard checkReduction 2 2 0
#guard checkReduction 3 1 1

end MaskingTest
