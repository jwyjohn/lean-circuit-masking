/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Sums
public import Masking.Explore.PINIMixed.TwoCosts
public import Masking.Explore.PINIMixed.PrefixCosts
public import Masking.Explore.PINIJoined.GateBounds

/-!
# Exact savings for a sum

The conversion path pays a fixed cost for the first operand and the
return conversion. Each further operand needs one input conversion
and one addition. The thresholds count additions, so a threshold of
four corresponds to five input words.
-/

@[expose] public section

namespace Masking.PINIMixed

open PINIConv PINIJoined

variable {n k t : ℕ}

/-- A fixed cost `f` and a cost `p` per addition beat a direct cost `d`
per addition exactly from the indicated number of additions. -/
theorem sum_threshold (f p d m : ℕ) :
    f + m * p < m * d ↔ p < d ∧ f / (d - p) + 1 ≤ m := by
  by_cases h : p < d
  · rw [and_iff_right h, ← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul (by omega),
      Nat.mul_sub]
    omega
  · have := Nat.mul_le_mul_left m (le_of_not_gt h)
    omega

/-- Exact thresholds for arbitrary conversions and any direct addition.
The two comparisons can use different minimizing pairs. -/
theorem convSum_lt_directSum_iff (B A : Conv n k) (c : AddCircuit n k) (m : ℕ) :
    let S := convSum B A m
    let D := directSum c m
    (S.net.gates < D.net.gates ↔ B.gates + n < c.size ∧
      (B.gates + A.gates) / (c.size - (B.gates + n)) + 1 ≤ m) ∧
    (S.net.rands < D.net.rands ↔ B.rands < c.randCount ∧
      (B.rands + A.rands) / (c.randCount - B.rands) + 1 ≤ m) := by
  dsimp only
  obtain ⟨sg,sw⟩ := convSum_cost B A m
  obtain ⟨dg,dw⟩ := directSum_cost c m
  rw [sg,sw,dg,dw, ← sum_threshold, ← sum_threshold, Nat.succ_mul m, Nat.succ_mul m,
    Nat.mul_add]
  omega

/-- Sum with the two-share gate minimizers. -/
abbrev twoGateSum (k m : ℕ) :=
  convSum (Conv.ofCircuit (oneWordB2A k)) (Conv.ofCircuit (twoGateA k)) m

/-- Sum with a one-word circuit at each conversion. -/
abbrev twoWordSum (k m : ℕ) := convSum (Conv.goubinB2A k) (Conv.goubinA2B k) m

/-- For `n,k ≥ 2` and correct conversions with a common PINI order `t ≥ 1`,
each independent operand conversion and the final conversion need a fresh word. -/
theorem convSum_rands_lower (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (B A : ConvCircuit n k) (hb : (Conv.ofCircuit B).IsB2A) (ha : (Conv.ofCircuit A).IsA2B)
    (pb : IsPINI (B.toGadget (wordInterp k)) t) (pa : IsPINI (A.toGadget (wordInterp k)) t)
    (m : ℕ) :
    m + 2 ≤ (convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m).net.rands := by
  have hB := PINILimits.one_le_randCount_of_isPINI_b2a hn hk ht B hb pb
  have hA := PINILimits.one_le_randCount_of_isPINI_a2b hn hk ht A ha pa
  rw [(convSum_cost _ _ _).2, Conv.ofCircuit_rands, Conv.ofCircuit_rands]
  change m + 1 + 1 ≤ _
  exact Nat.add_le_add (Nat.le_mul_of_pos_right (m + 1) hB) hA

/-- Exact word minimum over all complete pairs of well-formed two-share
conversion circuits with a common positive PINI order. -/
theorem isLeast_convSum_rands_two (k m t : ℕ) (ht : 1 ≤ t) :
    IsLeast {w | ∃ B A : ConvCircuit 2 k, B.WellFormed ∧ B.Complete ∧ A.WellFormed ∧ A.Complete ∧
      (Conv.ofCircuit B).IsB2A ∧ (Conv.ofCircuit A).IsA2B ∧
      IsPINI (B.toGadget (wordInterp k)) t ∧ IsPINI (A.toGadget (wordInterp k)) t ∧
      (convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m).net.rands = w}
      (if k ≤ 1 then 0 else m + 2) := by
  split
  · rename_i hk
    obtain ⟨_, _, ha, hb, hw⟩ := gate_minima_small hk
    have hc : (a2bWires k).Complete := MaskedCircuit.complete_build _ _ _ _ _ _
    refine ⟨⟨a2bWires k, a2bWires k, hb.1, hc, ha.1, hc, hb.2.1, ha.2.1,
      wiring_isPINI k t, wiring_isPINI k t, ?_⟩, fun _ _ => Nat.zero_le _⟩
    rw [(convSum_cost _ _ _).2, Conv.ofCircuit_rands, hw, Nat.mul_zero]
  · have hb := TwoB.valid (B := goubinB2AOneRand k) (.inr (.inl rfl))
    have ha := TwoA.valid (A := goubinA2BOneRand k) (.inl rfl)
    refine ⟨⟨_, _, hb.wf, hb.complete, ha.wf, ha.complete, hb.correct, ha.correct,
      hb.pini t, ha.pini t, ?_⟩, ?_⟩
    · rw [(convSum_cost _ _ _).2, Conv.ofCircuit_rands, Conv.ofCircuit_rands,
        goubinB2AOneRand_randCount, goubinA2BOneRand_randCount, Nat.mul_one]
    · rintro _ ⟨B, A, _, _, _, _, hB, hA, pB, pA, rfl⟩
      exact convSum_rands_lower le_rfl (by omega) ht B A hB hA pB pA m

/-- Both selected networks attain their respective minima for every sum length. -/
theorem twoSum_minima {B A : ConvCircuit 2 k} (hb : TwoB B) (ha : TwoA A) (m : ℕ) :
    let S := convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m
    (twoGateSum k m).net.gates ≤ S.net.gates ∧ (twoWordSum k m).net.rands ≤ S.net.rands := by
  dsimp only [twoGateSum, twoWordSum]
  rw [(convSum_cost _ _ _).1, (convSum_cost _ _ _).1, (convSum_cost _ _ _).2,
    (convSum_cost _ _ _).2, Conv.goubinB2A_rands, Conv.goubinA2B_rands, Conv.ofCircuit_gates,
    Conv.ofCircuit_gates, Conv.ofCircuit_gates, Conv.ofCircuit_gates, Conv.ofCircuit_rands,
    Conv.ofCircuit_rands, oneWordB2A_size, hb.cost.2]
  exact ⟨Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb.cost.1) _) ha.cost.1,
    Nat.add_le_add_left ha.cost.2 _⟩

/-- Closed costs and correctness of the two minimizing sums, including their circuits. -/
theorem twoSum_performs (k m t : ℕ) :
    let G := twoGateSum k m
    let W := twoWordSum k m
    G.net.Performs G.out t (9 * m + 7 + min (10 + 5 * (k - 1)) (28 * ksRounds k - 1))
      (m + 1 + if 27 ≤ k then 4 else 1) (fun s _ => ∑ i, s i) ∧
    W.net.Performs W.out t (9 * m + 17 + 5 * (k - 1)) (m + 2) (fun s _ => ∑ i, s i) := by
  have h₁ := convSum_performs ((TwoB.valid (B := oneWordB2A k) (.inl rfl)).b2a t)
    ((twoGateA_mem k).valid.a2b t) m
  have h₂ := convSum_performs ((TwoB.valid (B := goubinB2AOneRand k) (.inr (.inl rfl))).b2a t)
    ((TwoA.valid (A := goubinA2BOneRand k) (.inl rfl)).a2b t) m
  dsimp only at h₁ h₂
  rw [oneWordB2A_size, oneWordB2A_randCount, (twoGateA_cost k).1, (twoGateA_cost k).2,
    Nat.mul_one, show (m + 1) * 7 + m * 2 = 9 * m + 7 by omega] at h₁
  rw [goubinB2AOneRand_size, goubinB2AOneRand_randCount, goubinA2BOneRand_size_all,
    goubinA2BOneRand_randCount, Nat.mul_one,
    show (m + 1) * 7 + m * 2 + (10 + 5 * (k - 1)) = 9 * m + 17 + 5 * (k - 1) by omega] at h₂
  exact ⟨h₁,h₂⟩

/-- Exact minimum lengths for strict savings against direct carry addition.
At width two, the first gate saving occurs with five operands. -/
theorem twoSum_vs_carry (k m : ℕ) :
    let D := directSum (carryAdd 2 k) m
    ((twoGateSum k m).net.gates < D.net.gates ↔
      2 ≤ k ∧ (if k = 2 then 4 else if k ≤ 4 then 2 else 1) ≤ m) ∧
    ((twoWordSum k m).net.rands < D.net.rands ↔
      2 ≤ k ∧ (if k = 2 then 3 else if k = 3 then 2 else 1) ≤ m) := by
  dsimp only
  obtain ⟨hg, hw⟩ := twoSum_performs k m 1
  obtain ⟨dg, dw⟩ := directSum_cost (carryAdd 2 k) m
  rw [hg.gates, hw.rands, dg, dw]
  by_cases hk : 2 ≤ k
  · obtain ⟨cg,cw⟩ := carryAdd_two_cost k hk
    rw [cg,cw, and_iff_right hk, and_iff_right hk]
    by_cases hl : 5 ≤ k
    · have hl₁ : 7 + min (10 + 5 * (k - 1)) (28 * ksRounds k - 1) < 12 * k - 8 - 9 := by
        omega
      have h := sum_threshold (7 + min (10 + 5 * (k - 1)) (28 * ksRounds k - 1)) 9 (12*k-8) m
      have h' := sum_threshold 2 1 k m
      rw [Nat.div_eq_of_lt hl₁, Nat.mul_comm m 9] at h
      rw [Nat.div_eq_of_lt (show 2 < k - 1 by omega), Nat.mul_one] at h'
      split_ifs <;> omega
    · have h := logA2B_lt_goubinOne_iff k
      rw [logA2B_size, goubinA2BOneRand_size_all] at h
      rw [min_eq_left (by omega)]
      rcases show k = 2 ∨ k = 3 ∨ k = 4 by omega with rfl | rfl | rfl <;> norm_num <;> omega
  · obtain ⟨cg,cw⟩ := carryAdd_cost_small 2 k (.inl (by omega))
    rw [cg,cw]
    omega

/-- The least-cost input conversion among Coron and BCZ with the prefix A2B. -/
abbrev prefixSum (n k m : ℕ) :=
  convSum (Conv.ofCircuit (prefixB n k)) (Conv.ofCircuit (ksCgvA2B n k)) m

/-- Both costs stay minimal among the two input conversions at every length. -/
theorem prefixSum_minima (n k m : ℕ) :
    let A := Conv.ofCircuit (ksCgvA2B n k)
    let D := convSum (Conv.bcz n k) A m
    let E := convSum (Conv.coron n k) A m
    (prefixSum n k m).net.gates = min D.net.gates E.net.gates ∧
    (prefixSum n k m).net.rands = min D.net.rands E.net.rands := by
  have h := prefixAdder_minima n k
  dsimp only [prefixAdder] at h
  dsimp only [prefixSum]
  rw [convAdder_gates, convAdder_gates, convAdder_gates, convAdder_rands,
    convAdder_rands, convAdder_rands] at h
  rw [(convSum_cost _ _ _).1, (convSum_cost _ _ _).1, (convSum_cost _ _ _).1,
    (convSum_cost _ _ _).2, (convSum_cost _ _ _).2, (convSum_cost _ _ _).2]
  have lin (x y z a b : ℕ) (he : 2*x + a + b = min (2*y + a + b) (2*z + a + b)) (p q : ℕ) :
      (m+1)*x + p + q = min ((m+1)*y + p + q) ((m+1)*z + p + q) := by
    rcases le_total y z with hl | hl
    · have := Nat.mul_le_mul_left (m+1) hl
      rw [show x = y by omega]
      omega
    · have := Nat.mul_le_mul_left (m+1) hl
      rw [show x = z by omega]
      omega
  refine ⟨lin _ _ _ _ _ h.1 _ _, ?_⟩
  simpa only [Nat.add_zero] using
    lin _ _ _ 0 _ (by simpa only [Nat.add_zero] using h.2) 0
      (Conv.ofCircuit (ksCgvA2B n k)).rands

/-- The high-order sum and its single circuit have exact costs at every width. -/
theorem prefixSum_performs (n k m t : ℕ) :
    let S := prefixSum n k m
    S.net.Performs S.out t
      ((m+1) * (min (bczGates n) (coronGates n) + 1) + m*n + (ksCgvGates n k + 1))
      ((m+1) * bczRand n + ksCgvRand n k) (fun s _ => ∑ i, s i) := by
  have h := convSum_performs ((prefixB_cell n k).b2a t) ((ksCgvA2B_cell n k).a2b t) m
  dsimp -proj only at h
  rw [(prefixB_cell n k).gates, (prefixB_cell n k).rands, (ksCgvA2B_cell n k).gates,
    (ksCgvA2B_cell n k).rands] at h
  exact h

/-- The exact addition thresholds for the prefix path. If a cost per
additional operand reaches the direct cost, no length saves that resource. -/
theorem prefixSum_vs_carry (n k m : ℕ) :
    let S := prefixSum n k m
    let D := directSum (carryAdd n k) m
    let b := min (bczGates n) (coronGates n) + 1
    let d := if k ≤ 1 ∨ n ≤ 1 then n else n ^ 2 + 3 * n ^ 2 * (k - 1)
    let w := if k ≤ 1 ∨ n ≤ 1 then 0 else k * (n * (n - 1) / 2)
    (S.net.gates < D.net.gates ↔ b + n < d ∧
      (b + (ksCgvGates n k + 1)) / (d - (b + n)) + 1 ≤ m) ∧
    (S.net.rands < D.net.rands ↔ bczRand n < w ∧
      (bczRand n + ksCgvRand n k) / (w - bczRand n) + 1 ≤ m) := by
  have h := convSum_lt_directSum_iff (Conv.ofCircuit (prefixB n k))
    (Conv.ofCircuit (ksCgvA2B n k)) (carryAdd n k) m
  dsimp -proj only at h
  rw [(prefixB_cell n k).gates, (prefixB_cell n k).rands, (ksCgvA2B_cell n k).gates,
    (ksCgvA2B_cell n k).rands] at h
  by_cases hs : k ≤ 1 ∨ n ≤ 1
  · obtain ⟨hg,hw⟩ := carryAdd_cost_small n k hs
    simpa only [prefixSum, hg, hw, hs, ite_true] using h
  · obtain ⟨hg,hw⟩ := carryAdd_cost n k (by omega) (by omega)
    simpa only [prefixSum, hg, hw, hs, ite_false] using h

end Masking.PINIMixed
