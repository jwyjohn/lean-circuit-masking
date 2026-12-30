/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Words
public import Masking.Explore.PINIConv.DirectB2ACost
public import Masking.Explore.PINIConv.B2AComparison

/-!
# Tighter intervals for random word minima

The direct tree improves the previous A2B endpoint for at least three
shares and width at least two. In the B2A direction the minimum also
depends on the width-independent BCZ cost.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv PINIConv.Direct

variable {n k : ℕ}

/-- A2B random word upper endpoint including the direct tree. -/
def directA (m k : ℕ) := min (a2bWords m k) (3 * ksRounds k * pairCount m)

/-- B2A random word upper endpoint including the direct tree. -/
def directB (m k : ℕ) := min (b2aWords m k) (piniRecB2A m k).randCount

/-- At positive width the direct tree gives this interval at full order. -/
theorem direct_a2b_interval (n : ℕ) (hk : 1 ≤ k) :
    ∃ m, IsLeast (wordCosts n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k)) m ∧
      n - n / k ≤ m ∧ m ≤ directA (n+1) k := by
  obtain ⟨m,hm,hl,hu⟩ := a2b_word_interval n hk
  refine ⟨m,hm,hl,le_min hu ?_⟩
  rw [← piniRecA2B_randCount_eq]
  exact hm.2 ⟨_,piniRecA2B_wellFormed _ _,piniRecA2B_implements _ _,piniRecA2B_isPINI _ _ _,rfl⟩

/-- The new A2B interval is strictly smaller at all widths from two and
all share counts from three. The exact improvement is the tree pair count. -/
theorem direct_a2b_saving (hn : 3 ≤ n) (hk : 2 ≤ k) :
    directA n k + pairCount n = a2bWords n k ∧ directA n k < a2bWords n k := by
  have h₁ := (recA2B_randCount_lt_ksCgvA2B_iff n k).mpr hn
  have h₂ := (recA2B_randCount_lt_cgvA2B_iff n k).mpr (.inr (.inl ⟨hn,hk⟩))
  have hs := (piniRecA2B_savings n k).2.2.2
  have ht := (piniRecA2B_lt_iff n k).2.2.2.mpr (by omega)
  unfold directA a2bWords
  rw [← piniRecA2B_randCount_eq]
  omega

/-- Include the direct B2A as a candidate for the full-order minimum. -/
theorem direct_b2a_interval (n : ℕ) (hk : 1 ≤ k) :
    ∃ m, IsLeast (wordCosts n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k))) m ∧
      n - n / k ≤ m ∧ m ≤ directB (n+1) k := by
  obtain ⟨m,hm,hl,hu⟩ := b2a_word_interval n hk
  refine ⟨m,hm,hl,le_min hu ?_⟩
  exact hm.2 ⟨_,piniRecB2A_wellFormed _ _,piniRecB2A_implements _ _,piniRecB2A_isPINI _ _ _,rfl⟩

/-- Random words per additional prefix round for the direct B2A. -/
def directStep (n : ℕ) := 3 * (pairCount (n-1) + n * (n-1) / 2)

private theorem affine (hn : 2 ≤ n) (k : ℕ) :
    (piniRecB2A n k).randCount =
      (piniRecB2A n 1).randCount + (ksRounds k - 1) * directStep n := by
  rw [piniRecB2A_randCount_eq n k hn,piniRecB2A_randCount_eq n 1 hn,
    piniRecA2B_randCount_eq,piniRecA2B_randCount_eq,show ksRounds 1 = 1 by decide]
  unfold directStep
  generalize n * (n-1) / 2 = p
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (one_le_ksRounds k)
  rw [hd,Nat.add_sub_cancel_left]
  ring

/-- At four or more shares this exact width condition characterizes a strict saving. -/
theorem direct_b2a_saving_iff (hn : 4 ≤ n) (k : ℕ) :
    directB n k < b2aWords n k ↔
      B2A.WidthFits (piniRecB2A n 1).randCount (directStep n) (bczRand n) k := by
  have h := (recB2A_randCount_lt_ksB2A_iff n k).mpr hn
  have hs := (piniRecB2A_lt_iff n k).2.2.2.mpr (by omega)
  have hc := bczRand_le_coronRand n (by omega)
  rw [B2A.widthFits_iff,← affine (by omega)]
  unfold directB b2aWords
  rw [bczB2A_randCount,coronB2A_randCount]
  omega

/-- A correct PINI circuit with two random words per tree pair per round
gives a further strict saving over the direct interval. -/
theorem two_per_pair_interval (hn : 2 ≤ n) (hk : 2 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n+1) (n+1))
    (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (n+1) (BitVec k))
      (xorEncoding (n+1) k) fun s => s)
    (hp : IsPINI (c.toGadget (wordInterp k)) n)
    (hr : c.randCount = 2 * ksRounds k * pairCount (n+1)) :
    ∃ m, IsLeast (wordCosts n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k)) m ∧
      n - n / k ≤ m ∧ m ≤ 2 * ksRounds k * pairCount (n+1) ∧
      2 * ksRounds k * pairCount (n+1) < directA (n+1) k := by
  obtain ⟨m,hm,hl,_⟩ := direct_a2b_interval n (show 1 ≤ k by omega)
  refine ⟨m,hm,hl,hm.2 ⟨c,hw,hc,hp,hr⟩,?_⟩
  obtain ⟨he,hs⟩ := direct_a2b_saving (n := n+1) (by omega) hk
  have pos : 0 < pairCount (n+1) := by omega
  have hlt := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 3) (one_le_ksRounds k)) pos
  unfold directA at hs ⊢
  omega

end Masking.PINILimits
