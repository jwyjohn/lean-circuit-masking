/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.TwoWidths
public import Masking.Explore.PINIJoined.ConversionCosts
public import Masking.Explore.PINIConv.B2AComparison

/-!
# Length and width thresholds for sums

The first conversion and the return conversion are fixed costs. The
other operands each need one B2A and one share-wise addition. Inverting
the round bound gives the first width at which long sums can save cost.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed PINIConv

variable {n k : ℕ}

private theorem within_two (f p d : ℕ) (h : p < d) (hf : f < 2 * (d - p)) :
    f / (d - p) + 1 = if f + p < d then 1 else 2 := by
  have hd : 0 < d - p := by omega
  have hu := (Nat.div_lt_iff_lt_mul hd).mpr hf
  have hl : f / (d - p) < 1 ↔ f < 1 * (d - p) := Nat.div_lt_iff_lt_mul hd
  rw [Nat.one_mul] at hl
  have := Nat.zero_le (f / (d - p))
  split <;> omega

/-- Exact least numbers of additions for the two separate minima over the nine pairs. -/
theorem twoSum_vs_compact (k m : ℕ) :
    let D := directSum (compactAdd 2 k) m
    ((twoGateSum k m).net.gates < D.net.gates ↔
      2 ≤ k ∧ (if GateWidths k then 1 else 2) ≤ m) ∧
    ((twoWordSum k m).net.rands < D.net.rands ↔
      2 ≤ k ∧ (if 4 ≤ k then 1 else 2) ≤ m) := by
  have g := (convSum_lt_directSum_iff (Conv.ofCircuit (oneWordB2A k))
    (Conv.ofCircuit (twoGateA k)) (compactAdd 2 k) m).1
  have w := (convSum_lt_directSum_iff (Conv.goubinB2A k)
    (Conv.goubinA2B k) (compactAdd 2 k) m).2
  dsimp only [twoGateSum, twoWordSum]
  rw [g, w, Conv.ofCircuit_gates, Conv.ofCircuit_gates, oneWordB2A_size,
    (twoGateA_cost k).1, Conv.goubinB2A_rands, Conv.goubinA2B_rands]
  by_cases hk : 2 ≤ k
  · obtain ⟨hg,hw⟩ := compactAdd_two_cost k hk
    obtain ⟨ha,_,_,hb,_⟩ := twoAdder_vs_compact k
    rw [(twoGateAdder_cost k).1] at ha
    rw [goubinAdder_rands] at hb
    have hr := one_le_ksRounds k
    have h :
        7 + min (10 + 5 * (k - 1)) (28 * ksRounds k - 1) <
          2 * ((compactAdd 2 k).size - (7 + 2)) := by
      by_cases h : ksRounds k = 1
      · have := (prefix_interval k 1).mp h
        norm_num at this
        omega
      omega
    rw [within_two _ _ _ (by omega) h, within_two (1+1) 1 (compactAdd 2 k).randCount
      (by omega) (by omega)]
    simp only [← ha, ← hb]
    split_ifs <;> omega
  have := compactAdd_cost_small 2 k (.inl (by omega))
  omega

/-- The first width of at least two at which an affine cost in the
extra rounds strictly exceeds the per-addition cost `p`. Use a positive step. -/
def firstWidth (initial step p : ℕ) : ℕ :=
  if p < initial then 2 else 2 ^ ((p - initial) / step + 1) + 2

/-- The extra two in the second branch accounts for the strict comparison
and the argument `k - 1` of the ceiling logarithm. -/
theorem firstWidth_le_iff {i s : ℕ} (hs : 0 < s) (p k : ℕ) :
    firstWidth i s p ≤ k ↔ 2 ≤ k ∧ p < i + (ksRounds k - 1) * s := by
  unfold firstWidth
  split
  next h => omega
  have h := B2A.widthFits_iff i s (p+1) k
  rw [B2A.WidthFits, or_iff_right (Nat.ne_of_gt hs),
    show p + 1 - i - 1 = p - i by omega] at h
  have := Nat.zero_le (2 ^ ((p - i) / s))
  omega

/-- First profitable width for gates with a fixed B2A size `b` and at least two shares. -/
def gateStart (n b : ℕ) := firstWidth (7 * n ^ 2) (7 * n ^ 2 - 2 * n) (b + n)

/-- First profitable width for words with a fixed B2A tape and at least two shares. -/
def wordStart (n w : ℕ) := firstWidth (3 * (n * (n - 1) / 2)) (3 * (n * (n - 1) / 2)) w

/-- The two marginal costs determine whether any sum length can save gates or words. -/
theorem compact_margins (n k b w : ℕ) :
    (b + n < (compactAdd n k).size ↔ 2 ≤ n ∧ gateStart n b ≤ k) ∧
    (w < (compactAdd n k).randCount ↔ 2 ≤ n ∧ wordStart n w ≤ k) := by
  by_cases hn : 2 ≤ n
  · have sq : 2 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
    have := Rec.pairs n
    rw [gateStart, wordStart, firstWidth_le_iff (by omega), firstWidth_le_iff (by omega)]
    by_cases hk : 2 ≤ k
    · obtain ⟨hg,hw⟩ := compactAdd_cost n k hn hk
      have e : 3 * ksRounds k * (n * (n - 1) / 2) =
          3 * (n * (n - 1) / 2) + (ksRounds k - 1) * (3 * (n * (n - 1) / 2)) := by
        rw [Nat.mul_right_comm, mul_ksRounds]
      rw [hw, e, hg]
      omega
    have := compactAdd_cost_small n k (.inl (by omega))
    omega
  have := compactAdd_cost_small n k (.inr (by omega))
  omega

/-- The length thresholds count additions, including all fixed conversion costs. -/
theorem convSum_vs_compact (B A : Conv n k) (m : ℕ) :
    let S := convSum B A m
    let D := directSum (compactAdd n k) m
    (S.net.gates < D.net.gates ↔ 2 ≤ n ∧ gateStart n B.gates ≤ k ∧
      (B.gates + A.gates) / (compactGates n k - (B.gates + n)) + 1 ≤ m) ∧
    (S.net.rands < D.net.rands ↔ 2 ≤ n ∧ wordStart n B.rands ≤ k ∧
      (B.rands + A.rands) / (prefixAddWords n k - B.rands) + 1 ≤ m) := by
  obtain ⟨hg,hw⟩ := compact_margins n k B.gates B.rands
  obtain ⟨g,w⟩ := convSum_lt_directSum_iff B A (compactAdd n k) m
  dsimp only
  rw [g, w, hg, hw, (compact_cost n k).1, (compact_cost n k).2, and_assoc, and_assoc]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A saving at some length exists exactly from the given width if the input
conversion has fixed counts. The output conversion may vary arbitrarily. -/
theorem exists_saving_iff (B A : Conv n k) :
    ((∃ m, (convSum B A m).net.gates < (directSum (compactAdd n k) m).net.gates) ↔
      2 ≤ n ∧ gateStart n B.gates ≤ k) ∧
    ((∃ m, (convSum B A m).net.rands < (directSum (compactAdd n k) m).net.rands) ↔
      2 ≤ n ∧ wordStart n B.rands ≤ k) := by
  have he (z : ℕ) : ∃ x, z ≤ x := ⟨z, le_rfl⟩
  simp only [(convSum_vs_compact B A _).1, (convSum_vs_compact B A _).2,
    exists_and_left, he, and_true, iff_self, and_self]

/-- With BCZ these are the exact first widths for every choice of return conversion. -/
theorem bcz_saving_iff (A : Conv n k) :
    ((∃ m, (convSum (Conv.bcz n k) A m).net.gates <
      (directSum (compactAdd n k) m).net.gates) ↔ 2 ≤ n ∧ gateStart n (bczGates n + 1) ≤ k) ∧
    ((∃ m, (convSum (Conv.bcz n k) A m).net.rands <
      (directSum (compactAdd n k) m).net.rands) ↔ 2 ≤ n ∧ wordStart n (bczRand n) ≤ k) := by
  simpa only [Conv.bcz_gates, Conv.bcz_rands, bczB2A_size, bczB2A_randCount] using
    exists_saving_iff (Conv.bcz n k) A

/-- Exact strict savings with a prefix B2A, even at zero additions.
At most one share leaves just the conversion costs as the difference. -/
theorem compact_vs_prefix_sums_iff {B : ConvCircuit n k} (hb : PrefixInput B)
    (A : Conv n k) (m : ℕ) :
    let S := convSum (Conv.ofCircuit B) A m
    let D := directSum (compactAdd n k) m
    D.net.gates ≤ S.net.gates ∧ D.net.rands ≤ S.net.rands ∧
    (D.net.gates < S.net.gates ↔ 2 ≤ n ∨ 0 < B.size ∨ 0 < A.gates) ∧
    (D.net.rands < S.net.rands ↔ 2 ≤ n ∨ 0 < B.randCount ∨ 0 < A.rands) := by
  dsimp only
  rw [(directSum_cost _ _).1, (directSum_cost _ _).2, (convSum_cost _ _ _).1,
    (convSum_cost _ _ _).2, Conv.ofCircuit_gates, Conv.ofCircuit_rands,
    Nat.succ_mul, Nat.succ_mul]
  by_cases hn : 2 ≤ n
  · obtain ⟨hg,hw⟩ := compact_lt_input hn hb
    have := Nat.mul_le_mul_left m hg.le
    have := Nat.mul_le_mul_left m hw.le
    omega
  obtain ⟨hg,hw⟩ := compactAdd_cost_small n k (.inr (by omega))
  rw [hg,hw,Nat.mul_zero]
  have g : B.size = 0 → m * B.size = 0 := fun h => by rw [h, Nat.mul_zero]
  have w : B.randCount = 0 → m * B.randCount = 0 := fun h => by rw [h, Nat.mul_zero]
  omega

/-- Against any B2A with a prefix loop, direct summation never costs more.
It saves both resources strictly for two or more shares and at least one addition. -/
theorem compact_vs_prefix_sums {B : ConvCircuit n k} (hb : PrefixInput B)
    (A : Conv n k) (m : ℕ) :
    let S := convSum (Conv.ofCircuit B) A m
    let D := directSum (compactAdd n k) m
    D.net.gates ≤ S.net.gates ∧ D.net.rands ≤ S.net.rands ∧
    (2 ≤ n → 0 < m → D.net.gates < S.net.gates ∧ D.net.rands < S.net.rands) := by
  obtain ⟨g,w,h,r⟩ := compact_vs_prefix_sums_iff hb A m
  exact ⟨g,w,fun hn _ => ⟨h.mpr (.inl hn), r.mpr (.inl hn)⟩⟩

end Masking.PINIJoined
