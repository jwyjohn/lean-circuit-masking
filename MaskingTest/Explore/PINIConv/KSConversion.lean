/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.KSProgram
import Masking.Tools.FastCheck.Decide

/-!
# Evaluations of the arithmetic to Boolean prefix conversion

The checks cover the empty input, a single share and small masked conversions.
-/

namespace Masking.PINIConv

private def checkConversion (n k : ℕ) : Bool :=
  let c := ksCgvA2B n k
  decide (Implements (c.toGadget (wordInterp k)) (addEncoding n (BitVec k))
    (xorEncoding n k) fun s => s) &&
  fastIsSNI c (n - 1) && fastIsPINI c (n - 1)

#guard checkConversion 0 2
#guard checkConversion 2 0
#guard checkConversion 1 2
#guard checkConversion 2 1
#guard checkConversion 2 2

#guard [0, 1, 2, 3, 4].all fun n => [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 18].all fun k =>
  MaskedCircuit.buildOk 1 n n 1 (ksCgvRand n k) (ksCgvA2BBody n k) &&
  (ksCgvA2B n k).size == ksCgvGates n k + 1 &&
  (ksCgvA2B n k).randCount == (n - 1) * (n + (3 * ksRounds k - 1) * (n * (n - 1) / 2))

#guard (List.range 10).all fun n => (List.range 132).all fun k =>
  let smaller := decide (ksCgvGates n k < cgvA2BGates n k)
  smaller == decide (2 ≤ n ∧ (k = 3 ∨ k = 5 ∨ 8 ≤ k ∧ (k ≠ 10 ∨ n = 2)))

#guard [2, 3, 4].all fun n => [3, 5, 8, 9, 10, 11, 16, 18].all fun k =>
  decide ((ksCgvA2B n k).size < (cgvA2B n k).size) == decide (k ≠ 10 ∨ n = 2)

end Masking.PINIConv
