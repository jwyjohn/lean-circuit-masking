/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.SmallGates
public import Masking.Explore.PINIJoined.GeneralWidths
import Mathlib.Tactic.IntervalCases

/-!
# Sums with eight output conversions

The sparse tree minimizes gates. The interval tree without registers
minimizes words. These are separate optima over the same 48 pairs.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIConv PINIMixed
variable {n k m : ℕ}

/-- The six general outputs and both interval returns. -/
def PairOutput (c : ConvCircuit n k) :=
  GeneralOutput c ∨ c = pairRecA2B n k ∨ c = strongPairA2B n k

/-- Each pair implements an adder and every finite sum at all orders. -/
theorem pair_circuits {B A : ConvCircuit n k} (hb : Price.DirectB B) (ha : PairOutput A)
    (m t : ℕ) :
    let S := convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m
    ConversionUse (Conv.ofCircuit B) (Conv.ofCircuit A)
      (2 * B.size + n + A.size) (2 * B.randCount + A.randCount) ∧
    S.net.Performs S.out t ((m+1)*B.size + m*n + A.size)
      ((m+1)*B.randCount + A.randCount) (fun s _ => ∑ i, s i) := by
  have b := (Price.directB_family n k).valid hb
  rcases ha with h | h
  · exact general_circuits hb h m t
  have a : Conv.Valid A Conv.IsA2B A.size A.randCount := by
    rcases h with rfl | rfl
    · exact (Price.withPair_family n k).valid (.inr rfl)
    · exact (Price.strongWithPair_family n k).valid (.inr rfl)
  exact ⟨conversionUse b a,convSum_performs (b.b2a t) (a.a2b t) m⟩

/-- The two cheapest returns in the eight-element list. -/
theorem PairOutput.minimum {c : ConvCircuit n k} (h : PairOutput c) :
    (sparseRecA2B n k).size ≤ c.size ∧ (pairRecA2B n k).randCount ≤ c.randCount := by
  have h₁ := (pairRecA2B_savings n k).2.1
  have h₂ := (sparseRecA2B_savings n k).1
  have h₃ := (pairRecA2B_gates n k).1
  have h₄ := pairRecA2B_cost n k
  have h₅ := strongPairA2B_cost n k
  have l : (piniRecA2B n k).size ≤ (pairRecA2B n k).size := by
    by_cases e : 2 ≤ n
    · exact ((pairRecA2B_gates n k).2.mpr e).le
    omega
  rcases h with h | rfl | rfl
  · have := h.minimum
    omega
  · omega
  · omega

/-- Minimum number of random words among the 48 paths for m additions. -/
def pairWords (n k m : ℕ) :=
  (m+1)*min (bczRand n) (piniRecB2A n k).randCount + (pairRecA2B n k).randCount

/-- Separate minima for the costs of actual sum networks at every length. -/
theorem pair_minima (n k m : ℕ) :
    IsLeast {g | ∃ B A : ConvCircuit n k, Price.DirectB B ∧ PairOutput A ∧
      (convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m).net.gates = g} (generalGates n k m) ∧
    IsLeast {w | ∃ B A : ConvCircuit n k, Price.DirectB B ∧ PairOutput A ∧
      (convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m).net.rands = w} (pairWords n k m) := by
  obtain ⟨B,A,hb,ha,g⟩ := (general_minima n k m).1.1
  obtain ⟨⟨_,lg⟩,⟨⟨C,hc,w⟩,lw⟩⟩ := Price.b2a_minima n k
  refine ⟨⟨⟨B,A,hb,.inl ha,g⟩,?_⟩,⟨⟨C,_,hc,.inr (.inl rfl),?_⟩,?_⟩⟩
  · rintro _ ⟨D,E,hd,he,rfl⟩
    rw [(convSum_cost _ _ _).1, Conv.ofCircuit_gates, Conv.ofCircuit_gates]
    exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (lg ⟨D,hd,rfl⟩)) _) he.minimum.1
  · rw [(convSum_cost _ _ _).2, Conv.ofCircuit_rands, Conv.ofCircuit_rands, w,pairWords]
  · rintro _ ⟨D,E,hd,he,rfl⟩
    rw [(convSum_cost _ _ _).2, Conv.ofCircuit_rands, Conv.ofCircuit_rands]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (lw ⟨D,hd,rfl⟩)) he.minimum.2

/-- The single-addition networks attain the same minima as sums with two operands. -/
theorem pair_adder_minima (n k : ℕ) :
    IsLeast {g | ∃ B A : ConvCircuit n k, Price.DirectB B ∧ PairOutput A ∧
      (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).gates = g} (generalGates n k 1) ∧
    IsLeast {w | ∃ B A : ConvCircuit n k, Price.DirectB B ∧ PairOutput A ∧
      (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).rands = w} (pairWords n k 1) := by
  simpa only [convAdder_gates, convAdder_rands, (convSum_cost _ _ _).1,
    (convSum_cost _ _ _).2,Nat.one_mul] using pair_minima n k 1

/-- The word saving against the 36 paths depends only on the return. -/
theorem pair_gain (n k m : ℕ) :
    generalWords n k m = pairWords n k m + ksRounds k * Direct.pairCount n ∧
    (pairWords n k m < generalWords n k m ↔ 2 ≤ n) := by
  have h := (pairRecA2B_savings n k).2.2
  unfold generalWords pairWords
  rw [(sparseRecA2B_savings n k).2]
  refine ⟨?_,by omega⟩
  rw [(pairRecA2B_cost n k).2,piniRecA2B_randCount_eq]
  ring

private theorem fixed (hn : 2 ≤ n) (k m : ℕ) :
    (pairWords n k m < m*(compactAdd n k).randCount ↔
      (m+1)*bczRand n + (pairRecA2B n k).randCount < m*(compactAdd n k).randCount) ∧
    (pairWords n k m ≤ m*(compactAdd n k).randCount ↔
      (m+1)*bczRand n + (pairRecA2B n k).randCount ≤ m*(compactAdd n k).randCount) := by
  have h := (compact_vs_sparse hn k).2.2.2
  have := Nat.mul_le_mul_left m h.le
  rw [pairWords,mul_min,Nat.succ_mul _ (piniRecB2A n k).randCount]
  omega

/-- Minimum addition count for a word saving when the marginal cost permits one. -/
def pairWordLength (n k : ℕ) :=
  (bczRand n + (pairRecA2B n k).randCount) / (prefixAddWords n k - bczRand n) + 1

/-- The gate threshold and both marginal tests are unchanged. -/
theorem pair_lengths (n k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (generalGates n k m < D.net.gates ↔ 2 ≤ n ∧
      gateStart n (min (bczGates n) (coronGates n) + 1) ≤ k ∧ generalGateLength n k ≤ m) ∧
    (pairWords n k m < D.net.rands ↔ 2 ≤ n ∧
      wordStart n (bczRand n) ≤ k ∧ pairWordLength n k ≤ m) := by
  refine ⟨(general_lengths n k m).1,?_⟩
  by_cases hn : 2 ≤ n
  · have h := (convSum_vs_compact (Conv.ofCircuit (prefixB n k))
      (Conv.ofCircuit (pairRecA2B n k)) m).2
    rw [(convSum_cost _ _ _).2, (prefixB_cell n k).rands, Conv.ofCircuit_rands,
      (directSum_cost _ _).2] at h
    rw [(directSum_cost _ _).2]
    exact (fixed hn k m).1.trans h
  rw [(directSum_cost _ _).2,(compactAdd_cost_small n k (.inr (by omega))).2]
  simp [hn]

/-- Saving at some length has the same width test in both families. -/
theorem pair_exists_saving (n k : ℕ) :
    (∃ m, pairWords n k m < (directSum (compactAdd n k) m).net.rands) ↔
      2 ≤ n ∧ wordStart n (bczRand n) ≤ k := by
  constructor
  · rintro ⟨m,h⟩
    exact ((pair_lengths n k m).2.mp h).imp_right And.left
  rintro ⟨hn,hk⟩
  exact ⟨_,(pair_lengths n k _).2.mpr ⟨hn,hk,le_rfl⟩⟩

open Direct

private theorem splitCount (h : 2 ≤ n) :
    pairCount n = pairCount (n/2) + pairCount (n-n/2) + n*(n-1)/2 := by
  rw [← tree_pairs, Rec.treeSum_split _ h,tree_pairs,tree_pairs]

private theorem child_count (h : 2 ≤ n) : n*(n-1)/2 + (n-2) ≤ pairCount n := by
  have f (i : ℕ) : i-1 ≤ pairCount i := by
    by_cases hi : 2 ≤ i
    · have := root_le i hi
      have := Nat.mul_le_mul_right (i-1) hi
      omega
    omega
  have := f (n/2)
  have := f (n-n/2)
  rw [splitCount h]
  omega

private theorem three_pairs (hn : 5 ≤ n) : 3*(n*(n-1)/2) ≤ 2*pairCount n := by
  have h : 2 ≤ n := by omega
  have e (i : ℕ) : pairCount i + leftCount i = 2*(i*(i-1)/2) := by
    have a := pair_partition i
    rw [tree_pairs] at a
    have b := Rec.pairs i
    rw [Nat.mul_sub,Nat.mul_one,← pow_two] at a b ⊢
    omega
  have left : leftCount n = leftCount (n/2) + leftCount (n-n/2) + n/2 := by
    rw [← tree_left,Rec.treeSum_split _ h,tree_left,tree_left]
  have := splitCount h
  have := e n
  have := e (n/2)
  have := e (n-n/2)
  have := child_count (n := n/2) (by omega)
  have := child_count (n := n-n/2) (by omega)
  omega

/-- The excess word cost of the direct sum per round, before the input conversions. -/
def pairStep (n m : ℕ) := m*(3*(n*(n-1)/2)) - 2*pairCount n

/-- One addition can give a word saving only with two, three or four shares. -/
theorem pairStep_pos (n m : ℕ) :
    0 < pairStep n m ↔ 2 ≤ n ∧ (2 ≤ m ∨ m = 1 ∧ n ≤ 4) := by
  unfold pairStep
  by_cases hn : 2 ≤ n
  · by_cases hm : 2 ≤ m
    · have e := (tree_steps_lt hn).2
      rw [(tree_steps_eq _).2] at e
      have := Nat.mul_le_mul_right (3*(n*(n-1)/2)) hm
      omega
    rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
    · simp
    rw [one_mul]
    by_cases h : n ≤ 4
    · interval_cases n <;> decide
    have := three_pairs (n := n) (by omega)
    omega
  have e : n - 1 = 0 := by omega
  simp [e,hn]

/-- First width of a strict word saving when the step is positive. -/
def pairWordWidth (n m : ℕ) :=
  firstWidth (pairStep n m) (pairStep n m) ((m+1)*bczRand n)

/-- First width of a word tie or saving when the step is positive. -/
def pairWordMatch (n m : ℕ) :=
  firstWidth (pairStep n m) (pairStep n m) ((m+1)*bczRand n - 1)

private theorem compare_rounds {x a b j : ℕ} (hx : 0 < x) :
    (x + a*j < b*j ↔ 0 < b-a ∧ x < (b-a)*j) ∧
    (x + a*j ≤ b*j ↔ 0 < b-a ∧ x-1 < (b-a)*j) := by
  rw [Nat.sub_mul]
  by_cases h : a < b
  · omega
  have := Nat.mul_le_mul_right j (Nat.le_of_not_lt h)
  omega

/-- Strict and weak comparisons for all lengths at two or more shares. -/
theorem pair_widths (hn : 2 ≤ n) (k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (pairWords n k m < D.net.rands ↔ 0 < pairStep n m ∧ pairWordWidth n m ≤ k) ∧
    (pairWords n k m ≤ D.net.rands ↔ 0 < pairStep n m ∧ pairWordMatch n m ≤ k) := by
  have x : 0 < (m+1)*bczRand n := Nat.mul_pos (by omega)
    ((Price.b2a_positive n k hn).2.trans_le (min_le_left _ _))
  dsimp only
  rw [(directSum_cost _ _).2,(fixed hn k m).1,(fixed hn k m).2,(pairRecA2B_cost n k).2,
    Nat.mul_right_comm 2]
  by_cases hk : 2 ≤ k
  · rw [(compactAdd_cost n k hn hk).2,Nat.mul_right_comm 3,← Nat.mul_assoc m,
      (compare_rounds x).1,(compare_rounds x).2]
    unfold pairWordWidth pairWordMatch
    change (0 < pairStep n m ∧ _ ↔ _) ∧ (0 < pairStep n m ∧ _ ↔ _)
    by_cases s : 0 < pairStep n m
    · rw [firstWidth_le_iff s,firstWidth_le_iff s,← mul_ksRounds]
      simp only [pairStep,hk,true_and]
    simp [s]
  rw [(compactAdd_cost_small n k (.inl (by omega))).2,mul_zero]
  by_cases s : 0 < pairStep n m
  · rw [pairWordWidth,pairWordMatch,firstWidth_le_iff s,firstWidth_le_iff s]
    omega
  omega

/-- The gate criterion is unchanged. The word criterion includes one
addition exactly when the share count is between two and four. -/
theorem pair_fixed_length_widths (n k m : ℕ) :
    let D := directSum (compactAdd n k) m
    (generalGates n k m < D.net.gates ↔ 2 ≤ n ∧ 2 ≤ m ∧ generalGateWidth n m ≤ k) ∧
    (pairWords n k m < D.net.rands ↔ 2 ≤ n ∧ (2 ≤ m ∨ m = 1 ∧ n ≤ 4) ∧
      pairWordWidth n m ≤ k) := by
  refine ⟨(general_fixed_length_widths n k m).1,?_⟩
  by_cases h : 2 ≤ n
  · rw [(pair_widths h k m).1,pairStep_pos,and_assoc]
  rw [(directSum_cost _ _).2,(compactAdd_cost_small n k (.inr (by omega))).2]
  simp [h]

/-- At one addition the gate comparison stays strict for every split.
The two word cutoffs delimit the tie widths. -/
theorem compact_vs_pair (n k : ℕ) :
    ((compactAdd n k).size < generalGates n k 1 ↔ 2 ≤ n) ∧
    (pairWords n k 1 < (compactAdd n k).randCount ↔
      n = 2 ∧ 18 ≤ k ∨ n = 3 ∧ 16386 ≤ k ∨ n = 4 ∧ 262146 ≤ k) ∧
    ((compactAdd n k).randCount < pairWords n k 1 ↔
      n = 2 ∧ k < 10 ∨ n = 3 ∧ k < 8194 ∨ n = 4 ∧ k < 131074 ∨ 5 ≤ n) := by
  refine ⟨(compact_vs_general n k).1,?_⟩
  by_cases hn : 2 ≤ n
  · have h := pair_widths hn k 1
    dsimp only at h
    rw [(directSum_cost _ _).2,one_mul,pairStep_pos] at h
    rw [h.1,← not_le,h.2]
    by_cases hu : n ≤ 4
    · have e : (pairWordWidth n 1,pairWordMatch n 1) =
          if n = 2 then (18,10) else if n = 3 then (16386,8194) else (262146,131074) := by
        interval_cases n <;> decide +kernel
      split at e <;> try split at e
      all_goals simp only [Prod.mk.injEq] at e; omega
    omega
  have := Prod.mk.inj (general_leaf_costs (n := n) (by omega) k 1)
  have := (pair_gain n k 1).1
  have := (compactAdd_cost_small n k (.inr (by omega))).2
  omega

end Masking.PINIJoined
