/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Checks by evaluation for the two-share conversions with an even mask

These checks are compiled evaluations (`#guard`). They are not proofs.

* `evenB2A k` for `k = 0..4`: builder check, 22 gates, correctness, 1-PINI, and not 1-SNI for
  `k ≥ 1`. The library proves these statements for each `k`.
* `evenA2B k` at widths 1 through 5 passes the builder check, the size check,
  correctness and 1-PINI. It fails 1-SNI. The library checks size, PINI and
  failure of SNI at widths 2 and 3, and also the builder and correctness at width 2.
* The two direct substitutions of `r <<< 1` pass correctness at width 2.
  They fail 1-PINI at widths 2 and 3.
-/

namespace MaskingTest.PINIConv

open Masking Masking.PINIConv Cslib.Circuits

private def checkEvenB2A (k : ℕ) : Bool :=
  let c := evenB2A k
  MaskedCircuit.buildOk 1 2 2 1 1 (evenB2ABody k) && c.size == 22 && c.randCount == 1 &&
    decide (Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      fun s => s) &&
    fastIsPINI c 1 && (fastIsSNI c 1 == decide (k = 0))

#guard checkEvenB2A 0
#guard checkEvenB2A 1
#guard checkEvenB2A 2
#guard checkEvenB2A 3
#guard checkEvenB2A 4

private def checkEvenA2B (k : ℕ) : Bool :=
  let c := evenA2B k
  MaskedCircuit.buildOk 1 2 2 1 1 (evenA2BBody k) && c.size == 6 * k + 8 && c.randCount == 1 &&
    decide (Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) &&
    fastIsPINI c 1 && !fastIsSNI c 1

#guard checkEvenA2B 1
#guard checkEvenA2B 2
#guard checkEvenA2B 3
#guard checkEvenA2B 4
#guard checkEvenA2B 5

#guard (evenA2B 0).size == 14
#guard (goubinA2BOneRand 0).size == 10

/-- The program of `goubinB2AOneRand` with the mask `r <<< 1`. -/
private def naiveEvenB2ABody (k : ℕ) :
    BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let x₁ := shareId 2 0 0
  let x₂ := shareId 2 0 1
  let r ← freshRand (randId 1 2 0)
  let γ ← Word.shl r 1
  let a ← Word.xor x₁ γ
  let b ← Word.xor x₂ γ
  let u ← Word.sub x₁ γ
  let t ← Word.xor u a
  let v ← Word.xor a x₂
  let w ← Word.sub v x₂
  let A ← Word.xor w t
  pure [[A, b]]

private def naiveEvenB2A (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 1 (naiveEvenB2ABody k)

#guard decide (Implements ((naiveEvenB2A 2).toGadget (wordInterp 2)) (xorEncoding 2 2)
  (addEncoding 2 (BitVec 2)) fun s => s)
#guard !fastIsPINI (naiveEvenB2A 2) 1
#guard !fastIsPINI (naiveEvenB2A 3) 1

/-- The program of `goubinA2BOneRand` with the mask `r <<< 1`. -/
private def naiveEvenA2BBody (k : ℕ) :
    BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let ρ ← freshRand (randId 1 2 0)
  let γ ← Word.shl ρ 1
  let t ← Word.shl γ 1
  let r' ← Word.xor γ r
  let ω ← Word.and γ r'
  let x ← Word.xor t a
  let y ← Word.xor γ x
  let g ← Word.and y r
  let ω ← Word.xor ω g
  let g ← Word.and t a
  let ω ← Word.xor ω g
  let t ← goubinA2BLoopM a r ω (k - 1) t
  let x' ← Word.xor y t
  pure [[x', r']]

private def naiveEvenA2B (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 1 (naiveEvenA2BBody k)

#guard decide (Implements ((naiveEvenA2B 2).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2))
  (xorEncoding 2 2) fun s => s)
#guard !fastIsPINI (naiveEvenA2B 2) 1
#guard !fastIsPINI (naiveEvenA2B 3) 1

end MaskingTest.PINIConv
