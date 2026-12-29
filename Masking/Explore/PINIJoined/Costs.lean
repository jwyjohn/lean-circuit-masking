/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.RandomSpace
public import Masking.Explore.PINIConv.EvenB2A
public import Masking.Explore.PINIConv.Table

/-!
# Random words in PINI conversion circuits

For two shares the minimum is one word at widths of at least two bits.
For `n + 1` shares with `n < k`, the word bound is `n`. The gap theorems give
the exact excess over this bound for three recursive conversions.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINILimits PINIConv

variable {k n : ℕ}

/-- A one-word B2A attains the minimum at each width of at least two bits. -/
theorem b2a_minimum_of_one_word (hk : 2 ≤ k) {c : A2BCircuit k}
    (hc : IsPINIB2A c) (he : c.randCount = 1) :
    IsLeast {r | ∃ d : A2BCircuit k, IsPINIB2A d ∧ d.randCount = r} c.randCount := by
  refine ⟨⟨c, hc, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  rw [he]
  exact le_randCount_of_isPINI_b2a (n := 1) hk d hd.2.1 hd.2.2

/-- A one-word A2B attains the minimum at each width of at least two bits. -/
theorem a2b_minimum_of_one_word (hk : 2 ≤ k) {c : A2BCircuit k}
    (hc : IsPINIA2B c) (he : c.randCount = 1) :
    IsLeast {r | ∃ d : A2BCircuit k, IsPINIA2B d ∧ d.randCount = r} c.randCount := by
  refine ⟨⟨c, hc, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  rw [he]
  exact le_randCount_of_isPINI_a2b (n := 1) hk d hd.2.1 hd.2.2

/-- At width at least two, the seven-gate B2A attains the minimum of one word. -/
theorem isLeast_randCount_isPINIB2A (hk : 2 ≤ k) :
    IsLeast {r | ∃ c : A2BCircuit k, IsPINIB2A c ∧ c.randCount = r} 1 :=
  b2a_minimum_of_one_word hk (isPINIB2A_oneWordB2A k) (oneWordB2A_randCount k)

/-- The one-word Goubin A2B belongs to the gate and tape comparison class at every width. -/
theorem isPINIA2B_goubinA2BOneRand (k : ℕ) : IsPINIA2B (goubinA2BOneRand k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinA2BOneRand_buildOk k),
    goubinA2BOneRand_implements k, goubinA2BOneRand_isPINI k 1⟩

/-- At width at least two, the one-word Goubin A2B attains the minimum. -/
theorem isLeast_randCount_isPINIA2B (hk : 2 ≤ k) :
    IsLeast {r | ∃ c : A2BCircuit k, IsPINIA2B c ∧ c.randCount = r} 1 :=
  a2b_minimum_of_one_word hk (c := goubinA2BOneRand k)
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinA2BOneRand_buildOk k),
      goubinA2BOneRand_implements k, goubinA2BOneRand_isPINI k 1⟩
    (goubinA2BOneRand_randCount k)

/-- At width at least two, all three B2A circuits attain the one-word minimum. -/
theorem b2a_minimizers (hk : 2 ≤ k) :
    ∀ c ∈ [oneWordB2A k, goubinB2AOneRand k, evenB2A k], IsPINIB2A c ∧ c.randCount = 1 ∧
      IsLeast {r | ∃ d : A2BCircuit k, IsPINIB2A d ∧ d.randCount = r} c.randCount := by
  intro c hc
  suffices h : IsPINIB2A c ∧ c.randCount = 1 from
    ⟨h.1, h.2, b2a_minimum_of_one_word hk h.1 h.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨isPINIB2A_oneWordB2A k, oneWordB2A_randCount k⟩
  · exact ⟨⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinB2AOneRand_buildOk k),
      goubinB2AOneRand_implements k, goubinB2AOneRand_isPINI k 1⟩, goubinB2AOneRand_randCount k⟩
  · exact ⟨isPINIB2A_evenB2A k, evenB2A_randCount k⟩

/-- At width at least two, the logarithmic circuit uses three words above the minimum. -/
theorem logA2B_gap (hk : 2 ≤ k) :
    1 ≤ (logA2B k).randCount ∧ (logA2B k).randCount - 1 = 3 :=
  ⟨le_randCount_of_isPINI_a2b (n := 1) hk _ (logA2B_implements k) (logA2B_isPINI k 1),
    by rw [logA2B_randCount]⟩

/-- All three high-order circuits satisfy the word bound, including the case of one share. -/
theorem conversion_word_bounds (hk : n < k) :
    n ≤ (bczB2A (n + 1) k).randCount ∧ n ≤ (coronB2A (n + 1) k).randCount ∧
      n ≤ (cgvA2B (n + 1) k).randCount :=
  ⟨le_randCount_of_isPINI_b2a hk _ (bczB2A_implements _ _ (Nat.succ_pos _))
      (bczB2A_isPINI _ _ (Nat.succ_pos _) n),
    le_randCount_of_isPINI_b2a hk _ (coronB2A_implements _ _) (coronB2A_isPINI _ _ n),
    le_randCount_of_isPINI_a2b hk _ (cgvA2B_implements _ _) (cgvA2B_isPINI _ _ n)⟩

/-- With at least two shares BCZ uses strictly more than `n` words. -/
theorem bczB2A_gap (k : ℕ) (hn : 1 ≤ n) :
    n < (bczB2A (n + 1) k).randCount ∧
    (bczB2A (n + 1) k).randCount - n = 3 * 2 ^ n - (2 * n + 3) := by
  rw [bczB2A_randCount]
  constructor
  · cases n with
    | zero => omega
    | succ m => rw [bczRand]; omega
  · have h := bczRand_closed (n + 1) (Nat.succ_pos _)
    rw [Nat.add_sub_cancel] at h
    omega

/-- With at least two shares Coron uses strictly more than `n` words. -/
theorem coronB2A_gap (k : ℕ) (hn : 1 ≤ n) :
    n < (coronB2A (n + 1) k).randCount ∧
    (coronB2A (n + 1) k).randCount - n = 3 * 2 ^ (n + 1) - (4 * n + 7) := by
  rw [coronB2A_randCount]
  have h : 2 ≤ n + 1 := by omega
  refine ⟨lt_of_lt_of_le (bczB2A_gap k hn).1 (bczRand_le_coronRand _ h), ?_⟩
  have hc := coronRand_closed _ h
  omega

/-- With at least two shares and positive width, CGV uses strictly more than `n` words. -/
theorem cgvA2B_gap (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n < (cgvA2B (n + 1) k).randCount ∧
    (cgvA2B (n + 1) k).randCount - n = n * (n + k * ((n + 1) * n / 2)) := by
  rw [cgvA2B_randCount, cgvA2BRand_eq _ _ hk, Nat.add_sub_cancel,
    Nat.add_right_comm n 1, Nat.mul_succ]
  have h : 0 < n * (n + k * ((n + 1) * n / 2)) :=
    Nat.mul_pos hn (by omega)
  omega

end Masking.PINIJoined
