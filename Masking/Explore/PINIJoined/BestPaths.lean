/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.SumWidths

/-!
# The least costs among the fifteen conversion paths

Two input candidates suffice for each minimum. The minimizer can differ
between the two resources. Both use the same output conversion.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINIMixed

variable {n k : ℕ}

/-- The choice between Coron and BCZ belongs to the five input candidates. -/
theorem prefixB_choice (n k : ℕ) : InputChoice (prefixB n k) := by
  unfold prefixB
  split
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- The smallest input gate count among the five circuits. -/
def inputGates (n k : ℕ) : ℕ :=
  min (min (bczGates n) (coronGates n) + 1) (xorRecB2A n k).size

/-- The smallest input word count among the five circuits. -/
def inputWords (n k : ℕ) : ℕ := min (bczRand n) (recB2ARand n k)

/-- Only the best width-independent conversion and the balanced XOR conversion
are needed to attain the two minima. -/
theorem prefix_counts (n k : ℕ) :
    inputGates n k = min (prefixB n k).size (xorRecB2A n k).size ∧
    inputWords n k = min (prefixB n k).randCount (xorRecB2A n k).randCount := by
  have hg : (prefixB n k).size = _ := (prefixB_cell n k).gates
  have hw : (prefixB n k).randCount = _ := (prefixB_cell n k).rands
  rw [hg, hw, (xorRecB2A_savings n k).2, recB2A_randCount]
  exact ⟨rfl,rfl⟩

/-- No input candidate improves either of these two lower bounds. -/
theorem InputChoice.bounds {B : ConvCircuit n k} (hb : InputChoice B) :
    inputGates n k ≤ B.size ∧ inputWords n k ≤ B.randCount := by
  have hs := xorRecB2A_savings n k
  have hw := recB2A_randCount n k
  have hc := (prefixAdder_minima n k).2
  simp only [prefixAdder, convAdder_rands, bczB2A_randCount, coronB2A_randCount] at hc
  have hw' : (prefixB n k).randCount = bczRand n := (prefixB_cell n k).rands
  rw [hw'] at hc
  unfold inputGates inputWords
  rcases hb with (rfl | rfl | rfl) | rfl | rfl
  · omega
  · omega
  · by_cases hl : 4 ≤ n
    · have := (recB2A_size_lt_ksB2A_iff n k).mpr (.inr hl)
      have := (recB2A_randCount_lt_ksB2A_iff n k).mpr hl
      omega
    rw [ksB2A_size_eq, ksB2A_randCount_eq]
    have := one_le_ksRounds k
    rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl | rfl | rfl | rfl <;>
      norm_num [ksB2ALayers, bczGates, coronGates, bczRand] <;> omega
  · rw [bczB2A_size, bczB2A_randCount]
    omega
  · rw [coronB2A_size, coronB2A_randCount]
    omega

private theorem attain (f : ConvCircuit n k → ℕ) :
    ∃ B : ConvCircuit n k, InputChoice B ∧ f B = min (f (prefixB n k)) (f (xorRecB2A n k)) := by
  rcases le_total (f (prefixB n k)) (f (xorRecB2A n k)) with h | h
  · exact ⟨_, prefixB_choice n k, (min_eq_left h).symm⟩
  · exact ⟨_, .inl (.inl rfl), (min_eq_right h).symm⟩

/-- Each resource has a minimizing circuit. The gates and words may use different inputs. -/
theorem input_minima (n k : ℕ) :
    IsLeast {g | ∃ B : ConvCircuit n k, InputChoice B ∧ B.size = g} (inputGates n k) ∧
    IsLeast {w | ∃ B : ConvCircuit n k, InputChoice B ∧ B.randCount = w} (inputWords n k) := by
  obtain ⟨B,hb,g⟩ := attain (n := n) (k := k) (·.size)
  obtain ⟨C,hc,w⟩ := attain (n := n) (k := k) (·.randCount)
  refine ⟨⟨⟨B, hb, g.trans (prefix_counts n k).1.symm⟩, ?_⟩,
    ⟨⟨C, hc, w.trans (prefix_counts n k).2.symm⟩, ?_⟩⟩
  · rintro _ ⟨D,hd,rfl⟩
    exact hd.bounds.1
  · rintro _ ⟨D,hd,rfl⟩
    exact hd.bounds.2

/-- Every pair in the comparison gives an addition circuit and a sum circuit
at the specified order. Both use exactly the component costs. -/
theorem path_circuits {B A : ConvCircuit n k} (hb : InputChoice B) (ha : OutputChoice A)
    (m t : ℕ) :
    let S := convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m
    ConversionUse (Conv.ofCircuit B) (Conv.ofCircuit A)
      (2 * B.size + n + A.size) (2 * B.randCount + A.randCount) ∧
    S.net.Performs S.out t ((m+1) * B.size + m*n + A.size)
      ((m+1) * B.randCount + A.randCount) (fun s _ => ∑ i, s i) :=
  ⟨conversionUse hb.valid ha.valid, convSum_performs (hb.valid.b2a t) (ha.valid.a2b t) m⟩

/-- Least gate count of the fifteen sums at this length. -/
def pathGates (n k m : ℕ) :=
  (m+1) * inputGates n k + m*n + (xorRecA2B n k).size

/-- Least word count of the fifteen sums at this length. -/
def pathWords (n k m : ℕ) :=
  (m+1) * inputWords n k + (xorRecA2B n k).randCount

/-- Both minima over the five input and three output candidates, at every length. -/
theorem path_minima (n k m : ℕ) :
    IsLeast {g | ∃ B A : ConvCircuit n k, InputChoice B ∧ OutputChoice A ∧
      (convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m).net.gates = g} (pathGates n k m) ∧
    IsLeast {w | ∃ B A : ConvCircuit n k, InputChoice B ∧ OutputChoice A ∧
      (convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m).net.rands = w} (pathWords n k m) := by
  obtain ⟨⟨⟨B,hb,g⟩,_⟩,⟨⟨C,hc,w⟩,_⟩⟩ := input_minima n k
  refine ⟨⟨⟨B,_,hb,.inl rfl,?_⟩,?_⟩,⟨⟨C,_,hc,.inl rfl,?_⟩,?_⟩⟩
  · rw [(convSum_cost _ _ _).1, Conv.ofCircuit_gates, Conv.ofCircuit_gates, g, pathGates]
  · rintro _ ⟨D,A,hd,ha,rfl⟩
    rw [(convSum_cost _ _ _).1, Conv.ofCircuit_gates, Conv.ofCircuit_gates]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd.bounds.1) _) ha.minimum.1
  · rw [(convSum_cost _ _ _).2, Conv.ofCircuit_rands, Conv.ofCircuit_rands, w, pathWords]
  · rintro _ ⟨D,A,hd,ha,rfl⟩
    rw [(convSum_cost _ _ _).2, Conv.ofCircuit_rands, Conv.ofCircuit_rands]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hd.bounds.2) ha.minimum.2

/-- The same minima at one addition use the costs of the actual adder networks. -/
theorem adder_minima (n k : ℕ) :
    IsLeast {g | ∃ B A : ConvCircuit n k, InputChoice B ∧ OutputChoice A ∧
      (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).gates = g} (pathGates n k 1) ∧
    IsLeast {w | ∃ B A : ConvCircuit n k, InputChoice B ∧ OutputChoice A ∧
      (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).rands = w} (pathWords n k 1) := by
  simpa only [convAdder_gates, convAdder_rands, (convSum_cost _ _ _).1,
    (convSum_cost _ _ _).2, Nat.one_mul] using path_minima n k 1

/-- With at least two shares the compact circuit strictly beats both minima. -/
theorem compact_lt_minima (hn : 2 ≤ n) (k : ℕ) :
    (compactAdd n k).size < pathGates n k 1 ∧
    (compactAdd n k).randCount < pathWords n k 1 := by
  have := compact_lt_output hn (A := xorRecA2B n k) (.inl rfl)
  unfold pathGates pathWords
  omega

/-- At any given length, strict savings among the fifteen paths are possible
exactly when the better of Coron and BCZ with the XOR output saves that resource. -/
theorem path_savings (n k m : ℕ) :
    let S := convSum (Conv.ofCircuit (prefixB n k)) (Conv.ofCircuit (xorRecA2B n k)) m
    let D := directSum (compactAdd n k) m
    (pathGates n k m < D.net.gates ↔ S.net.gates < D.net.gates) ∧
    (pathWords n k m < D.net.rands ↔ S.net.rands < D.net.rands) := by
  have h := compact_vs_prefix_sums (B := xorRecB2A n k) (.inl rfl)
    (Conv.ofCircuit (xorRecA2B n k)) m
  simp only [pathGates, pathWords, (prefix_counts n k).1, (prefix_counts n k).2,
    (convSum_cost _ _ _).1, (convSum_cost _ _ _).2, mul_min] at h ⊢
  omega

/-- Exact first widths for long sums, with each resource minimized separately. -/
theorem path_widths (n k : ℕ) :
    ((∃ m, pathGates n k m < (directSum (compactAdd n k) m).net.gates) ↔
      2 ≤ n ∧ gateStart n (min (bczGates n) (coronGates n) + 1) ≤ k) ∧
    ((∃ m, pathWords n k m < (directSum (compactAdd n k) m).net.rands) ↔
      2 ≤ n ∧ wordStart n (bczRand n) ≤ k) := by
  simp only [(path_savings n k _).1, (path_savings n k _).2]
  have h := exists_saving_iff (Conv.ofCircuit (prefixB n k)) (Conv.ofCircuit (xorRecA2B n k))
  rw [(prefixB_cell n k).gates, (prefixB_cell n k).rands] at h
  exact h

end Masking.PINIJoined
