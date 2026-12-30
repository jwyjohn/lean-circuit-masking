/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.BestPaths
public import Masking.Explore.PINIJoined.Pareto

/-!
# The two-share choices together with the general conversions

The best gate count for the return conversion changes at width 25.
At those widths the compact adder dominates one addition through the
balanced conversion. The first saving lengths for sums stay the same.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed PINIConv

variable {k : ℕ}

/-- The balanced output beats the gate minimum of the three specialized
output circuits exactly from width 25. -/
theorem xorRecA2B_lt_twoGateA_iff (k : ℕ) :
    (xorRecA2B 2 k).size < (twoGateA k).size ↔ 25 ≤ k := by
  rw [(xorRecA2B_two_cost k).1, (twoGateA_cost k).1]
  have h := logA2B_lt_goubinOne_iff k
  rw [logA2B_size, goubinA2BOneRand_size_all] at h
  by_cases hk : k ≤ 12
  · rw [ksRounds_small _ hk]
    split_ifs <;> omega
  have hr := Nat.clog_le_iff_le_pow (b := 2) (x := k-1) (y := 3) (by decide)
  have hu := (prefix_interval k 4).mpr
  have hv := (prefix_interval k 5).mpr
  norm_num at hr hu hv
  have : 4 ≤ ksRounds k := by unfold ksRounds; omega
  omega

/-- The output conversion minimizing gates among the six candidates. -/
def combinedA (k : ℕ) : ConvCircuit 2 k :=
  if 25 ≤ k then xorRecA2B 2 k else goubinA2BOneRand k

/-- The chosen circuit realizes the minimum of the two groups. -/
theorem combinedA_cost (k : ℕ) :
    (combinedA k).size = min (twoGateA k).size (xorRecA2B 2 k).size ∧
    (combinedA k).randCount = if 25 ≤ k then 3 * ksRounds k + 1 else 1 := by
  have h := xorRecA2B_lt_twoGateA_iff k
  unfold combinedA
  split
  next hk => exact ⟨(min_eq_right (h.mpr hk).le).symm, (xorRecA2B_two_cost k).2⟩
  next hk =>
    rw [min_eq_left (le_of_not_gt (mt h.mp hk)), twoGateA, ite_eq_right (by omega),
      goubinA2BOneRand_randCount]
    exact ⟨rfl,rfl⟩

private theorem combined_input {B : ConvCircuit 2 k} (h : TwoB B ∨ InputChoice B) :
    7 ≤ B.size ∧ 1 ≤ B.randCount := by
  rcases h with h | h
  · exact ⟨h.cost.1, h.cost.2.ge⟩
  obtain ⟨g,w⟩ := h.bounds
  rw [inputGates] at g
  rw [inputWords, ← recB2A_randCount, ← (xorRecB2A_savings 2 k).2] at w
  have y := (compact_lt_input le_rfl (B := xorRecB2A 2 k) (.inl rfl)).2
  norm_num [bczGates, coronGates, bczRand] at g w
  have : 7 ≤ (xorRecA2B 2 k).size := by rw [(xorRecA2B_two_cost k).1]; omega
  rw [xorRecA2B, (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) 2).2.1] at this
  rw [xorRecB2A, (Rec.Adder.b2a_spec (xorRefreshAdder_sound k) 2).2.1,
    Rec.Adder.b2aGates, ite_eq_left le_rfl] at g
  omega

/-- The two minima over eight input choices and six output choices. The
gate minimizer is a valid sum at every order. The word witness is the
one-word Goubin path. -/
theorem combined_minima (k m t : ℕ) :
    let S := convSum (Conv.ofCircuit (oneWordB2A k)) (Conv.ofCircuit (combinedA k)) m
    S.net.Performs S.out t (9*m + 7 + (combinedA k).size)
      (m + 1 + (combinedA k).randCount) (fun s _ => ∑ i, s i) ∧
    (twoWordSum k m).net.rands = m + 2 ∧
    ∀ B A : ConvCircuit 2 k, (TwoB B ∨ InputChoice B) → (TwoA A ∨ OutputChoice A) →
      let T := convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m
      S.net.gates ≤ T.net.gates ∧ m + 2 ≤ T.net.rands := by
  have hb := TwoB.valid (B := oneWordB2A k) (.inl rfl)
  have ha : Conv.Valid (combinedA k) Conv.IsA2B (combinedA k).size (combinedA k).randCount := by
    unfold combinedA
    split
    · exact OutputChoice.valid (.inl rfl)
    · exact TwoA.valid (.inl rfl)
  refine ⟨?_, ?_, fun B A hB hA => ?_⟩
  · have h := convSum_performs (hb.b2a t) (ha.a2b t) m
    dsimp -proj only at h
    rw [hb.gates, ha.gates, hb.rands, ha.rands, oneWordB2A_size, oneWordB2A_randCount,
      Nat.mul_one, show (m+1)*7 + m*2 = 9*m + 7 by omega] at h
    exact h
  · rw [twoWordSum, (convSum_cost _ _ _).2, Conv.goubinB2A_rands,
      Conv.goubinA2B_rands, Nat.mul_one]
  obtain ⟨gb,wb⟩ := combined_input hB
  have ⟨ga,wa⟩ : (combinedA k).size ≤ A.size ∧ 1 ≤ A.randCount := by
    rw [(combinedA_cost k).1]
    rcases hA with h | h
    · exact ⟨le_trans (min_le_left _ _) h.cost.1, h.cost.2⟩
    exact ⟨le_trans (min_le_right _ _) h.minimum.1,
      le_trans (by rw [(xorRecA2B_two_cost k).2]; omega) h.minimum.2⟩
  simp only [(convSum_cost _ _ _).1, (convSum_cost _ _ _).2, oneWordB2A_size]
  have := Nat.mul_le_mul_left (m+1) gb
  have := Nat.mul_le_mul_left (m+1) wb
  omega

/-- The extra choices do not change the first profitable length for either resource. -/
theorem combined_vs_compact (k m : ℕ) :
    let S := convSum (Conv.ofCircuit (oneWordB2A k)) (Conv.ofCircuit (combinedA k)) m
    let D := directSum (compactAdd 2 k) m
    (S.net.gates < D.net.gates ↔ 2 ≤ k ∧ (if GateWidths k then 1 else 2) ≤ m) ∧
    ((twoWordSum k m).net.rands < D.net.rands ↔ 2 ≤ k ∧ (if 4 ≤ k then 1 else 2) ≤ m) := by
  refine ⟨?_, (twoSum_vs_compact k m).2⟩
  rw [← (twoSum_vs_compact k m).1, twoGateSum, (convSum_cost _ _ _).1,
    (convSum_cost _ _ _).1, (directSum_cost _ _).1, Conv.ofCircuit_gates,
    Conv.ofCircuit_gates, Conv.ofCircuit_gates, oneWordB2A_size, (combinedA_cost k).1]
  by_cases hk : 25 ≤ k
  · by_cases hm : 2 ≤ m
    · have h := (twoSum_vs_compact k m).1.mpr ⟨by omega, by split <;> omega⟩
      rw [twoGateSum, (convSum_cost _ _ _).1, (directSum_cost _ _).1,
        Conv.ofCircuit_gates, Conv.ofCircuit_gates, oneWordB2A_size] at h
      omega
    have := (xorRecA2B_lt_twoGateA_iff k).mpr hk
    have := (compact_lt_output le_rfl (A := xorRecA2B 2 k) (.inl rfl)).1
    rcases show m = 0 ∨ m = 1 by omega with rfl | rfl <;> simp only [zero_mul, one_mul] <;> omega
  rw [min_eq_left (le_of_not_gt (mt (xorRecA2B_lt_twoGateA_iff k).mp hk))]

/-- Every path with one of the three general output conversions is
dominated by compact addition, even with a specialized input conversion. -/
theorem compact_dominates_output (B : Conv 2 k) {A : ConvCircuit 2 k} (ha : OutputChoice A) :
    let N := convAdder B (Conv.ofCircuit A)
    Dominates (directCost (compactAdd 2 k)) (N.gates, N.rands) := by
  obtain ⟨g, w, h, _⟩ := compact_vs_paths B ha
  exact ⟨g, w, .inl (h.mpr (.inl le_rfl))⟩

private theorem insert_dominated {x y z : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (hz : z ∈ ps) (h : Dominates z y) (hx : x ∈ ps) :
    OnFrontier x (y :: ps) ↔ OnFrontier x ps := by
  simp only [OnFrontier, List.mem_cons, hx, or_true, true_and, forall_eq_or_imp]
  refine ⟨And.right, fun hn => ⟨?_,hn⟩⟩
  specialize hn z hz
  unfold Dominates at *
  omega

private theorem insert_present {y : ℕ × ℕ} {ps : List (ℕ × ℕ)} (hy : y ∈ ps) (x : ℕ × ℕ) :
    OnFrontier x (y :: ps) ↔ OnFrontier x ps := by
  have e (p) : p ∈ y :: ps ↔ p ∈ ps := by
    rw [List.mem_cons]
    exact or_iff_right_of_imp (fun h => h.symm ▸ hy)
  simp only [OnFrontier, e]

/-- For one addition, inserting the gate minimizer over 48 paths preserves
frontier membership of the two representatives and the three direct costs. -/
theorem combined_frontier (k : ℕ) :
    let N := convAdder (Conv.ofCircuit (oneWordB2A k)) (Conv.ofCircuit (combinedA k))
    let S := twoWordCost k :: twoGateCost k :: directCosts 2 k
    (OnFrontier (N.gates, N.rands) ((N.gates, N.rands) :: S) ↔ 4 ≤ k ∧ k ≤ 24) ∧
    ∀ x ∈ S, OnFrontier x ((N.gates, N.rands) :: S) ↔ OnFrontier x S := by
  intro N S
  by_cases hk : 25 ≤ k
  · have h : Dominates (directCost (compactAdd 2 k)) (N.gates, N.rands) := by
      unfold N combinedA
      rw [ite_eq_left hk]
      exact compact_dominates_output _ (.inl rfl)
    have hm : directCost (compactAdd 2 k) ∈ S := by simp [S, directCosts]
    refine ⟨⟨fun hx => False.elim (hx.2 _ (List.mem_cons_of_mem _ hm) h),
      fun _ => by omega⟩, fun x => insert_dominated hm h⟩
  have e : (N.gates, N.rands) = twoGateCost k := by
    unfold N combinedA twoGateCost twoGateAdder twoGateA
    rw [ite_eq_right hk, ite_eq_right (by omega)]
  rw [e]
  have same := insert_present (show twoGateCost k ∈ S by simp [S])
  rw [same, show OnFrontier (twoGateCost k) S ↔ 4 ≤ k from (two_frontier_both k).2.2.2.1]
  exact ⟨by omega, fun x _ => same x⟩

/-- One addition from the three direct circuits or any of the 48 conversion pairs. -/
def Available (k : ℕ) (p : ℕ × ℕ) : Prop :=
  p ∈ directCosts 2 k ∨
    ∃ B A : ConvCircuit 2 k, (TwoB B ∨ InputChoice B) ∧ (TwoA A ∨ OutputChoice A) ∧
      let N := convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)
      p = (N.gates, N.rands)

private def representatives (k : ℕ) := twoWordCost k :: twoGateCost k :: directCosts 2 k

private theorem member {p : ℕ × ℕ} (hp : p ∈ representatives k) : Available k p := by
  simp only [representatives, List.mem_cons] at hp
  rcases hp with rfl | rfl | hp
  · exact .inr ⟨goubinB2AOneRand k, goubinA2BOneRand k, .inl (.inr (.inl rfl)),
      .inl (.inl rfl), rfl⟩
  · exact .inr ⟨oneWordB2A k, twoGateA k, .inl (.inl rfl), .inl (twoGateA_mem k), rfl⟩
  exact .inl hp

private theorem cover {p : ℕ × ℕ} (hp : Available k p) :
    ∃ q ∈ representatives k, q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  rcases hp with h | ⟨B,A,hb,ha,rfl⟩
  · exact ⟨_, by simp [representatives, h], le_rfl, le_rfl⟩
  rcases ha with ha | ha
  · obtain ⟨g,w⟩ := combined_input hb
    have r := two_representatives (B := oneWordB2A k) (.inl rfl) ha
    simp only [convAdder_gates, convAdder_rands, oneWordB2A_size, oneWordB2A_randCount,
      Prod.ext_iff, Dominates] at r ⊢
    rcases r with e | e | e | e
    · exact ⟨twoGateCost k, by simp [representatives], by omega⟩
    · exact ⟨twoWordCost k, by simp [representatives], by omega⟩
    · exact ⟨twoGateCost k, by simp [representatives], by omega⟩
    · exact ⟨twoWordCost k, by simp [representatives], by omega⟩
  have h := compact_dominates_output (Conv.ofCircuit B) ha
  exact ⟨directCost (compactAdd 2 k), by simp [representatives, directCosts], h.1, h.2.1⟩

/-- For one addition the five representatives preserve the frontier of all 51 costs. -/
theorem full_frontier (k : ℕ) (p : ℕ × ℕ) :
    (Available k p ∧ ∀ q, Available k q → ¬ Dominates q p) ↔
    OnFrontier p (twoWordCost k :: twoGateCost k :: directCosts 2 k) := by
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨q,hq,g,w⟩ := cover hp
    have he := h q (member hq)
    unfold Dominates at he
    have eq : q = p := Prod.ext (by omega) (by omega)
    exact ⟨eq ▸ hq, fun x hx => h x (member hx)⟩
  rintro ⟨hp,h⟩
  refine ⟨member hp, fun q hq hqp => ?_⟩
  obtain ⟨x,hx,g,w⟩ := cover hq
  apply h x hx
  unfold Dominates at *
  omega

end Masking.PINIJoined
