/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.LogA2B
public import Masking.Tools.FastCheck.Decide

/-!
# A two-share A2B that reads its random word only through `r <<< 1`

The circuit `Masking.PINIConv.evenA2B k` is the A2B counterpart of `Masking.PINIConv.evenB2A`.
The inputs are the arithmetic shares `a`, `b`. The mask is `γ = r <<< 1`. The outputs are
`a ^^^ d` and `b ^^^ γ`, where `d = c ^^^ γ` and `c` is the word of the carries of `a + b`. The
lowest bit of `c` is zero, so the even mask `γ` hides all bits of `c`.

The loop is the carry recurrence of Goubin's conversion:
`d ← W ^^^ ((d &&& a) <<< 1) ^^^ ((d &&& b) <<< 1)` with
`W = γ ^^^ ((a &&& b) <<< 1) ^^^ ((γ &&& a) <<< 1) ^^^ ((γ &&& b) <<< 1)`.
The program computes `W` from the shifted shares, so that no wire has a product of bits of the two
shares without a mask. For `k ≥ 1` the circuit has `6 * k + 8` gates and one random word.

This construction is a result of this project. It is a reconstruction of the method of Goubin
with a different mask, not compared with a paper.

**What is proved here.** The kernel proves correctness, 1-PINI and not 1-SNI for the word sizes
`k = 2` and `k = 3` only (theorems `evenA2B_two_*`, `evenA2B_three_*`). The statement for each `k`
is not proved. The test module `MaskingTest/Explore/PINIConv/Even.lean` evaluates the same
properties up to `k = 5`.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

/-- The loop of the conversion: `i` steps of the carry recurrence on the masked carry word `d`. -/
def evenA2BLoopM {k : ℕ} (a b W : WireId) :
    ℕ → WireId → BuildM (wordSignature k) (1 * 2 + 1) WireId
  | 0, d => pure d
  | i + 1, d => do
      let u ← Word.and d a
      let u1 ← Word.shl u 1
      let e ← Word.xor W u1
      let v ← Word.and d b
      let v1 ← Word.shl v 1
      let d ← Word.xor e v1
      evenA2BLoopM a b W i d

/-- The program of the conversion. -/
def evenA2BBody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 0 1
  let r ← freshRand (randId 1 2 0)
  let γ ← Word.shl r 1
  let B ← Word.xor b γ
  let a1 ← Word.shl a 1
  let b1 ← Word.shl b 1
  let g2 ← Word.shl γ 1
  let p ← Word.xor b1 γ
  let q ← Word.and a1 p
  let gg ← Word.xor γ g2
  let z0 ← Word.and a1 gg
  let z ← Word.xor z0 γ
  let qz ← Word.xor q z
  let h ← Word.and g2 b1
  let W ← Word.xor qz h
  let d ← evenA2BLoopM a b W (k - 1) γ
  let A ← Word.xor a d
  pure [[A, B]]

/-- The two-share A2B with an even mask. -/
def evenA2B (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 1 (evenA2BBody k)

/-- The circuit has one random word, for each word size. -/
theorem evenA2B_randCount (k : ℕ) : (evenA2B k).randCount = 1 := rfl

/-! ### Word size 2 -/

/-- The program for `k = 2` obeys the conditions of the builder. -/
theorem evenA2B_two_buildOk : MaskedCircuit.buildOk 1 2 2 1 1 (evenA2BBody 2) = true := by
  decide +kernel

/-- The circuit for `k = 2` has `6 * 2 + 8` gates. -/
theorem evenA2B_two_size : (evenA2B 2).size = 20 := by
  decide +kernel

/-- Correctness for `k = 2`. -/
theorem evenA2B_two_implements :
    Implements ((evenA2B 2).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2))
      (xorEncoding 2 2) (fun s => s) := by
  decide +kernel

/-- The circuit for `k = 2` is 1-PINI. The kernel computes the test `fastIsPINI`. -/
theorem evenA2B_two_isPINI : IsPINI ((evenA2B 2).toGadget (wordInterp 2)) 1 :=
  (fastIsPINI_iff (evenA2B 2) 1).mp (by decide +kernel)

/-- The circuit for `k = 2` is not 1-SNI. -/
theorem evenA2B_two_not_isSNI : ¬ IsSNI ((evenA2B 2).toGadget (wordInterp 2)) 1 := by
  intro h
  have hf : fastIsSNI (evenA2B 2) 1 = true := (fastIsSNI_iff (evenA2B 2) 1).mpr h
  exact absurd hf (by decide +kernel)

/-- The circuit for `k = 2` is a 1-PINI A2B in the sense of `IsPINIA2B`. -/
theorem isPINIA2B_evenA2B_two : IsPINIA2B (evenA2B 2) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ evenA2B_two_buildOk,
    evenA2B_two_implements, evenA2B_two_isPINI⟩

/-! ### Word size 3 -/

/-- The circuit for `k = 3` has `6 * 3 + 8` gates. -/
theorem evenA2B_three_size : (evenA2B 3).size = 26 := by
  decide +kernel

/-- The circuit for `k = 3` is 1-PINI. The kernel computes the test `fastIsPINI`. -/
theorem evenA2B_three_isPINI : IsPINI ((evenA2B 3).toGadget (wordInterp 3)) 1 :=
  (fastIsPINI_iff (evenA2B 3) 1).mp (by decide +kernel)

/-- The circuit for `k = 3` is not 1-SNI. -/
theorem evenA2B_three_not_isSNI : ¬ IsSNI ((evenA2B 3).toGadget (wordInterp 3)) 1 := by
  intro h
  have hf : fastIsSNI (evenA2B 3) 1 = true := (fastIsSNI_iff (evenA2B 3) 1).mpr h
  exact absurd hf (by decide +kernel)

end Masking.PINIConv
