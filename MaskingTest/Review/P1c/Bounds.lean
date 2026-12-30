/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Blocks
import Masking.Explore.PINILimits.Twelve
import Masking.Explore.PINILimits.OverflowProof
import Masking.Explore.PINILimits.SmallUpper

/-!
# Scope of the tape bounds and random word intervals

The examples use the kernel. The guards evaluate actual circuit costs.
-/

namespace MaskingTest.Review.P1c

open Masking Masking.PINILimits Masking.PINIConv

private def firstLayer (s : BitVec 2) (i : Fin 3) :=
  (Overflow.layers false).low i (fun _ => 0) s

private def majorityXor (s t : BitVec 2) :=
  xorSum fun i => ((Overflow.layers false).b i (firstLayer s) t).val

#guard decide (∀ t : BitVec 2, majorityXor 0 t = 0 ∧ majorityXor 1 t = 8)

/-- At zero B2A input the second shared bit is determined by the first sharing. -/
theorem layers_depend :
    (∀ s : BitVec 2, (∀ i, (firstLayer s i).2.val = 0) ↔ s = 0) ∧
    (∀ s t : BitVec 2, majorityXor s t = if s = 0 then 0 else 8) := by
  decide +kernel

private def emptyTape : Gadget (Fin 1) (Fin 1) 4 4 (BitVec 1) Empty (Fin 4) where
  wire _ _ r := r.elim
  out _ i := i

example : Implements emptyTape (xorEncoding 4 1) (addEncoding 4 (BitVec 1)) id ∧
    IsPINI emptyTape 2 ∧ ¬ (2 ^ (1 - 1)) ^ 3 ≤ Fintype.card Empty ^ 2 := by
  refine ⟨fun _ r => r.elim, ?_, by simp⟩
  intro P A _
  exact ⟨∅, by simp, simulatable_of_pointwise fun _ _ _ r => r.elim⟩

example (m : ℕ) : Fintype.card (Fin m → BitVec 3) ≠ 16 := by
  rw [Fintype.card_fun, card_word, Fintype.card_fin, ← Nat.pow_mul]
  intro he
  have h := (Nat.pow_right_injective (by decide : 2 ≤ 2)) (show 2 ^ (3 * m) = 2 ^ 4 from he)
  omega

example : IsPINI (evenMaskB2A 1 2) 2 ∧ IsPINI (evenMaskB2A 1 2) 1 ∧
    Implements (evenMaskB2A 1 2) (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) id ∧
    ¬ (2 ^ (2 - 1)) ^ 2 ∣ Fintype.card (Fin 1 → EvenWord 2) :=
  ⟨evenMaskB2A_isPINI _ _ _, evenMaskB2A_isPINI _ _ _, evenMaskB2A_implements _ _,
    by rw [card_evenWords]; decide⟩

example : ¬ (((0 : ℕ) - 1) * 1 ≤ 0 * 0 ↔ 1 - 1 / 0 ≤ 0) := by decide

private def endpoints (n k : ℕ) :=
  let lo := (n - 1) - (n - 1) / k
  let b := min (min (bczB2A n k).randCount (recB2A n k).randCount)
    (min (coronB2A n k).randCount (ksB2A n k).randCount)
  let a := min (min (ksCgvA2B n k).randCount (recA2B n k).randCount) (cgvA2B n k).randCount
  (lo, b, b - lo, a, a - lo)

#guard endpoints 3 4 == (2, 7, 5, 28, 26)
#guard endpoints 3 32 == (2, 7, 5, 64, 62)
#guard endpoints 4 32 == (3, 18, 15, 128, 125)

example : endpoints 8 32 = (7, 374, 367, 704, 697) := by decide +kernel
example : endpoints 16 32 = (15, 5248, 5233, 3328, 3313) := by decide +kernel

#guard [true, false].all fun d => ((cycleFour d).size, (cycleFour d).randCount) == (205, 2)
#guard (fifteen.size, fifteen.randCount) == (15, 1)
#guard (A2BCostAlt.reuse 4).size == 23

end MaskingTest.Review.P1c
