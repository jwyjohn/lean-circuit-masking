/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.RandomSpace
public import Masking.Explore.PINIConv.RecChain
public import Masking.Explore.PINIConv.B2ASecurity
public import Masking.Explore.PINIConv.Table

/-!
# Random word intervals at full order

For positive width k and n + 1 shares the tape size gives the integer
lower bound n - n / k. The endpoints on the other side are minima of
the actual random input counts of the competing constructions.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv

variable {n k : ℕ}

/-- Attainable random word counts for a well-formed conversion at order n
on n + 1 shares with the indicated input and output encodings. -/
def wordCosts (n k : ℕ) (I O : Encoding (n + 1) (BitVec k)) : Set ℕ :=
  {m | ∃ c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n + 1) (n + 1),
    c.WellFormed ∧ Implements (c.toGadget (wordInterp k)) I O (fun s => s) ∧
      IsPINI (c.toGadget (wordInterp k)) n ∧ c.randCount = m}

/-- Best random word count of the balanced, prefix, BCZ and Coron B2A circuits. -/
def b2aWords (m k : ℕ) : ℕ :=
  min (min (recB2A m k).randCount (ksB2A m k).randCount)
    (min (bczB2A m k).randCount (coronB2A m k).randCount)

/-- Best random word count of the balanced, prefix and ripple A2B circuits. -/
def a2bWords (m k : ℕ) : ℕ :=
  min (recA2B m k).randCount (min (ksCgvA2B m k).randCount (cgvA2B m k).randCount)

private theorem attainable {S : Set ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : min a b ∈ S := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- The B2A upper endpoint is attainable. -/
theorem b2aWords_mem (n k : ℕ) : b2aWords (n+1) k ∈
    wordCosts n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)) := by
  refine attainable (attainable ?_ ?_) (attainable ?_ ?_)
  · exact ⟨_, recB2A_wellFormed _ _, recB2A_implements _ _, recB2A_isPINI _ _ _, rfl⟩
  · exact ⟨_, ksB2A_wellFormed _ _, ksB2A_implements _ _, ksB2A_isPINI _ _ _, rfl⟩
  · exact ⟨_, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (bczB2A_buildOk (n+1) k),
      bczB2A_implements _ _ (by omega), bczB2A_isPINI _ _ (by omega) _, rfl⟩
  · exact ⟨_, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (coronB2A_buildOk (n+1) k),
      coronB2A_implements _ _, coronB2A_isPINI _ _ _, rfl⟩

/-- The A2B upper endpoint is attainable. -/
theorem a2bWords_mem (n k : ℕ) : a2bWords (n+1) k ∈
    wordCosts n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) := by
  refine attainable ?_ (attainable ?_ ?_)
  · exact ⟨_, recA2B_wellFormed _ _, recA2B_implements _ _, recA2B_isPINI _ _ _, rfl⟩
  · exact ⟨_, ksCgvA2B_wellFormed _ _, ksCgvA2B_implements _ _, ksCgvA2B_isPINI _ _ _, rfl⟩
  · exact ⟨_, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (cgvA2B_buildOk (n+1) k),
      cgvA2B_implements _ _, cgvA2B_isPINI _ _ _, rfl⟩

/-- Round the tape inequality exactly in units of whole words. -/
theorem word_rounding (hk : 1 ≤ k) (n m : ℕ) :
    (k - 1) * n ≤ k * m ↔ n - n / k ≤ m := by
  have he : (k - 1) * n + n = k * n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have h : n - n / k ≤ m ↔ n - m ≤ n / k := by
    generalize n / k = q
    omega
  rw [h, Nat.le_div_iff_mul_le hk, Nat.mul_comm (n - m), Nat.mul_sub]
  omega

private theorem interval {S : Set ℕ} {u : ℕ} (hu : u ∈ S) (hk : 1 ≤ k)
    (h : ∀ m ∈ S, (k-1) * n ≤ k * m) :
    ∃ m, IsLeast S m ∧ n - n / k ≤ m ∧ m ≤ u := by
  classical
  have hs : ∃ m, m ∈ S := ⟨_, hu⟩
  exact ⟨Nat.find hs, ⟨Nat.find_spec hs, fun _ h => Nat.find_min' hs h⟩,
    (word_rounding hk _ _).mp (h _ (Nat.find_spec hs)), Nat.find_min' hs hu⟩

/-- The minimum number of B2A random words lies in this integer interval. -/
theorem b2a_word_interval (n : ℕ) (hk : 1 ≤ k) :
    ∃ m, IsLeast (wordCosts n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k))) m ∧
      n - n / k ≤ m ∧ m ≤ b2aWords (n+1) k := by
  apply interval (b2aWords_mem n k) hk
  rintro _ ⟨c, _, hc, h, rfl⟩
  exact mul_le_randCount_of_isPINI_b2a c hc h

/-- The minimum number of A2B random words lies in this integer interval. -/
theorem a2b_word_interval (n : ℕ) (hk : 1 ≤ k) :
    ∃ m, IsLeast (wordCosts n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k)) m ∧
      n - n / k ≤ m ∧ m ≤ a2bWords (n+1) k := by
  apply interval (a2bWords_mem n k) hk
  rintro _ ⟨c, _, hc, h, rfl⟩
  exact mul_le_randCount_of_isPINI_a2b c hc h

end Masking.PINILimits
