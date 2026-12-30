/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.BestPaths
public import Masking.Explore.PINIConv.RecGrowth

/-!
# Growth in the number of shares and the width

The least conversion costs grow quadratically in the share count and
logarithmically in the width at fixed `n ≥ 2`. At fixed width, sufficiently many shares make compact addition
cheaper for every sum length.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINIMixed Filter Asymptotics

/-- At fixed width at least two, the two direct costs grow quadratically. -/
theorem compact_quadratic {k : ℕ} (hk : 2 ≤ k) :
    IsThetaAtTop (fun n => (compactAdd n k).size) (fun n => n ^ 2) ∧
    IsThetaAtTop (fun n => (compactAdd n k).randCount) (fun n => n ^ 2) := by
  simp only [compactAdd_randCount, isThetaAtTop_iff, isBigOAtTop_iff]
  refine ⟨⟨⟨7 * ksRounds k, 2, ?_⟩, ⟨1, 2, ?_⟩⟩,
    ⟨⟨2 * ksRounds k, 2, ?_⟩, ⟨2, 2, ?_⟩⟩⟩
  · intro n hn
    rw [Nat.mul_right_comm]
    exact (compactAdd_round_bounds n k hn hk).2
  · intro n hn
    have := (compactAdd_round_bounds n k hn hk).1
    have := Nat.le_mul_of_pos_right (6 * n ^ 2) (one_le_ksRounds k)
    omega
  · intro n hn
    rw [Nat.mul_right_comm]
    exact (ksPiniAdd_round_bounds n k hn hk).2.2.2
  · intro n hn
    exact (Nat.le_mul_of_pos_right _ (one_le_ksRounds k)).trans
      (ksPiniAdd_round_bounds n k hn hk).2.2.1

private theorem gate_bounds (m : ℕ) : Rec.Bounds (fun n k => pathGates n k m) (25*m + 40) := by
  constructor
  · intro n k
    have b := (min_le_right _ _ : inputGates n k ≤ (xorRecB2A n k).size).trans
      (xorRec_size_le n k).2
    have a := (xorRec_size_le n k).1
    have s : n ≤ ksRounds k * n ^ 2 :=
      (Nat.le_self_pow (by decide) n).trans (Nat.le_mul_of_pos_left _ (one_le_ksRounds k))
    refine le_trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left (m+1) b) (Nat.mul_le_mul_left m s)) a) ?_
    exact le_of_eq (by ring)
  · intro n k hn
    have hs : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    have h := Nat.mul_le_mul_left (ksRounds k - 1) (show n ^ 2 ≤ 7 * n ^ 2 - 2 * n by omega)
    have := (xorRecA2B_root hn k).1
    have e : ksRounds k * n ^ 2 = (ksRounds k - 1) * n ^ 2 + n ^ 2 := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (one_le_ksRounds k)]
    dsimp only [pathGates]
    omega

private theorem word_bounds (m : ℕ) : Rec.Bounds (fun n k => pathWords n k m) (6*m + 10) := by
  constructor
  · intro n k
    have b : inputWords n k ≤ (recB2A n k).randCount := by
      rw [recB2A_randCount]
      exact min_le_right _ _
    have a := Rec.wordBounds.upper n k
    dsimp only [pathWords]
    rw [(xorRecA2B_savings n k).2]
    refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left (m+1)
      (b.trans (Rec.bWordBounds.upper n k))) a) ?_
    exact le_of_eq (by ring)
  · intro n k hn
    dsimp only [pathWords]
    rw [(xorRecA2B_savings n k).2]
    exact (Rec.wordBounds.lower n k hn).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- At every fixed width and length, both minima over the fifteen paths
have quadratic growth in the number of shares. -/
theorem path_quadratic (k m : ℕ) :
    IsThetaAtTop (fun n => pathGates n k m) (fun n => n ^ 2) ∧
    IsThetaAtTop (fun n => pathWords n k m) (fun n => n ^ 2) :=
  ⟨(gate_bounds m).quadratic k, (word_bounds m).quadratic k⟩

/-- At fixed `n ≥ 2` and length the two minima grow logarithmically in the width. -/
theorem path_logarithmic {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    IsThetaAtTop (fun k => pathGates n k m) (fun k => Nat.log 2 k) ∧
    IsThetaAtTop (fun k => pathWords n k m) (fun k => Nat.log 2 k) :=
  ⟨(gate_bounds m).logarithmic n hn, (word_bounds m).logarithmic n hn⟩

/-- At fixed width compact addition has lower growth than BCZ in both measures. -/
theorem compact_littleO_bcz (k : ℕ) :
    ((fun n => ((compactAdd n k).size : ℝ)) =o[atTop] fun n => ((bczB2A n k).size : ℝ)) ∧
    ((fun n => ((compactAdd n k).randCount : ℝ)) =o[atTop]
      fun n => ((bczB2A n k).randCount : ℝ)) := by
  have hg : IsBigOAtTop (fun n => (compactAdd n k).size) (fun n => (recB2A n k).size) :=
    (isBigOAtTop_iff _ _).mpr ⟨1, 2, fun n hn => by
      rw [one_mul]
      exact (compact_lt_input hn (B := recB2A n k) (.inr (.inl rfl))).1.le⟩
  have hw : IsBigOAtTop (fun n => (compactAdd n k).randCount) (fun n => (recB2A n k).randCount) :=
    (isBigOAtTop_iff _ _).mpr ⟨1, 2, fun n hn => by
      rw [one_mul]
      exact (compact_lt_input hn (B := recB2A n k) (.inr (.inl rfl))).2.le⟩
  obtain ⟨a,b⟩ := recB2A_cost_isLittleO_bczB2A k
  exact ⟨hg.trans_isLittleO a, hw.trans_isLittleO b⟩

/-- At each fixed width one share threshold works for all lengths.
The strict comparison includes the conversion of a single operand. -/
theorem compact_eventually_lt (k : ℕ) :
    ∀ᶠ n in atTop, ∀ m, (directSum (compactAdd n k) m).net.gates < pathGates n k m ∧
      (directSum (compactAdd n k) m).net.rands < pathWords n k m := by
  filter_upwards [eventually_ge_atTop 2, ksB2A_eventually_lt k] with n hn h
  intro m
  obtain ⟨bg,bw⟩ := compact_lt_input hn (B := ksB2A n k) (.inr (.inr rfl))
  obtain ⟨xg,xw⟩ := compact_lt_input hn (B := xorRecB2A n k) (.inl rfl)
  have hg : (compactAdd n k).size < inputGates n k := by
    rw [(prefix_counts n k).1, prefixB]
    split <;> omega
  have hw : (compactAdd n k).randCount < inputWords n k := by
    rw [(prefix_counts n k).2, prefixB]
    split <;> omega
  rw [(directSum_cost _ _).1, (directSum_cost _ _).2, pathGates, pathWords,
    Nat.succ_mul, Nat.succ_mul]
  have := Nat.mul_le_mul_left m hg.le
  have := Nat.mul_le_mul_left m hw.le
  omega

end Masking.PINIJoined
