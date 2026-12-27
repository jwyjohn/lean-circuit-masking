/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.New.OneWord
import Masking.Gadgets.HighOrderB2A

/-!
# Exhaustive distribution checks for complete output tuples
-/

namespace MaskingTest

open Masking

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
