/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.BestPaths
public import Masking.Explore.PINIConv.RecWidth

/-!
# Exact first widths at a fixed sum length

One further round costs less across the entire balanced conversion
than across two direct additions. Thus even a three-operand sum can
save both resources when the width grows with the share count fixed.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed PINIConv Filter

/-- Gate increment for one further round across the whole balanced XOR tree. -/
def treeGateStep := Rec.treeSum (fun i => 7*i^2 - 2*i)

/-- Random word increment for one further round across the whole balanced tree. -/
def treeWordStep := Rec.treeSum (fun i => 3*(i*(i-1)/2))

private theorem split_bound (n : ℕ) :
    2 * (n / 2) ^ 2 + 2 * (n - n / 2) ^ 2 ≤ n ^ 2 + 1 := by
  let a := n / 2
  let b := n - n / 2
  have h : n = a + b := by omega
  have e : 2*a^2 + 2*b^2 + 2*a*b = n^2 + (a^2 + b^2) := by
    rw [h]
    ring
  have u : a^2 + b^2 ≤ 2*a*b + 1 := by
    rcases (show b = a ∨ b = a + 1 by omega) with t | t <;> rw [t] <;> nlinarith
  change 2*a^2 + 2*b^2 ≤ _
  omega

private theorem step_bounds (n : ℕ) (hn : 0 < n) :
    treeGateStep n + 7*(n+1) ≤ 14*n^2 ∧
    2*treeWordStep n + 3*(n+1) ≤ 6*n^2 ∧
    (2 ≤ n → 2*treeWordStep n + 3*(n+1) + 3*n ≤ 6*n^2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 2 ≤ n
    · obtain ⟨gl,wl,_⟩ := ih (n/2) (by omega) (by omega)
      obtain ⟨gr,wr,_⟩ := ih (n-n/2) (by omega) (by omega)
      have := split_bound n
      have := Rec.pairs n
      unfold treeGateStep treeWordStep at *
      rw [Rec.treeSum_split _ h, Rec.treeSum_split (fun i => 3*(i*(i-1)/2)) h]
      omega
    rw [show n = 1 by omega]
    simp [treeGateStep, treeWordStep, Rec.treeSum_leaf _ (show 1 < 2 by decide)]

/-- The strict slope advantage already holds with two additions. -/
theorem tree_steps_lt {n : ℕ} (hn : 2 ≤ n) :
    treeGateStep n < 2 * (7*n^2 - 2*n) ∧
    treeWordStep n < 2 * (3*(n*(n-1)/2)) := by
  obtain ⟨g,_,w⟩ := step_bounds n (by omega)
  specialize w hn
  have := Rec.pairs n
  omega

/-- Both costs of the return conversion are affine in the number of extra rounds. -/
theorem xorRecA2B_affine (n k : ℕ) :
    (xorRecA2B n k).size = (xorRecA2B n 1).size + (ksRounds k - 1) * treeGateStep n ∧
    (xorRecA2B n k).randCount =
      recA2BRand n 1 + (ksRounds k - 1) * treeWordStep n := by
  rw [(xorRecA2B_savings n k).2, recA2B_randCount, xorRecA2B, xorRecA2B,
    (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n).2.1,
    (Rec.Adder.a2b_spec (xorRefreshAdder_sound 1) n).2.1]
  unfold treeGateStep treeWordStep recA2BRand
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨gl, wl⟩ := ih (n/2) (by omega)
      obtain ⟨gr, wr⟩ := ih (n-n/2) (by omega)
      simp only [Rec.treeSum_split _ hn, gl, gr, wl, wr, xor_merge_cost, Rec.words_eq,
        show ksRounds 1 = 1 by decide, Nat.sub_self, zero_mul, Nat.add_zero, Nat.mul_add]
      rw [mul_ksRounds 3]
      constructor <;> ring
    simp [Rec.treeSum_leaf _ (show n < 2 by omega)]

/-- Extra gates in a balanced XOR B2A for one further round. The final
addition at the root follows the balanced A2B. -/
def xorInputStep (n : ℕ) := treeGateStep n + (7*n^2 - 2*n)

private theorem gate_step_le (n : ℕ) :
    treeGateStep n ≤ Rec.treeSum (fun i => 9*i^2 - 3*i) n := by
  unfold treeGateStep
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [Rec.treeSum_split _ hn, Rec.treeSum_split (fun i => 9*i^2 - 3*i) hn]
      have : n ≤ n^2 := Nat.le_self_pow (by decide) _
      exact Nat.add_le_add (Nat.add_le_add (ih _ (by omega)) (ih _ (by omega))) (by omega)
    simp [Rec.treeSum_leaf _ (show n < 2 by omega)]

/-- Each balanced input conversion adds at least twice the cost of
one more compact round. The XOR variant saves gates and ties in words. -/
theorem balanced_input_steps {n : ℕ} (hn : 2 ≤ n) :
    2 * (7*n^2 - 2*n) ≤ xorInputStep n ∧ xorInputStep n < Rec.gateStep n ∧
    Rec.randStep n = treeWordStep n + 3*(n*(n-1)/2) ∧
    2 * (3*(n*(n-1)/2)) ≤ Rec.randStep n := by
  have h := gate_step_le n
  have : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have g : 7*n^2 - 2*n ≤ treeGateStep n := by
    rw [treeGateStep, Rec.treeSum_split _ hn]
    exact Nat.le_add_left _ _
  have w : 3*(n*(n-1)/2) ≤ treeWordStep n := by
    rw [treeWordStep, Rec.treeSum_split _ hn]
    exact Nat.le_add_left _ _
  rw [xorInputStep, Rec.gateStep, Rec.randStep, Rec.step, Rec.step, ite_eq_left hn,
    ite_eq_left hn, ← treeWordStep]
  omega

/-- Exact costs of both balanced B2A circuits as functions of the number
of rounds after the first. The two tape lengths agree at every width. -/
theorem balanced_input_affine {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (xorRecB2A n k).size = (xorRecB2A n 1).size + (ksRounds k - 1) * xorInputStep n ∧
    (recB2A n k).size = (recB2A n 1).size + (ksRounds k - 1) * Rec.gateStep n ∧
    (xorRecB2A n k).randCount = (recB2A n k).randCount ∧
    (recB2A n k).randCount = (recB2A n 1).randCount + (ksRounds k - 1) * Rec.randStep n := by
  refine ⟨?_, ?_, (xorRecB2A_savings n k).2, ?_⟩
  · have h := (xorRecA2B_affine n k).1
    rw [xorRecA2B, xorRecA2B, (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n).2.1,
      (Rec.Adder.a2b_spec (xorRefreshAdder_sound 1) n).2.1] at h
    have g := xor_merge_cost n k
    have g₁ := xor_merge_cost n 1
    rw [Rec.Adder.nodeGates] at g g₁
    rw [show ksRounds 1 = 1 by decide, Nat.sub_self, zero_mul] at g₁
    rw [xorRecB2A, xorRecB2A, (Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n).2.1,
      (Rec.Adder.b2a_spec (xorRefreshAdder_sound 1) n).2.1, Rec.Adder.b2aGates,
      Rec.Adder.b2aGates, ite_eq_left hn, ite_eq_left hn, xorInputStep, Nat.mul_add]
    omega
  · rw [recB2A_size, recB2A_size, Rec.gate_affine n k]
  · rw [recB2A_randCount, recB2A_randCount, Rec.rand_affine n k]

/-- First width for gate savings at fixed share count and at least two additions. -/
def gateWidth (n m : ℕ) :=
  firstWidth (m * (7*n^2)) (m * (7*n^2 - 2*n) - treeGateStep n)
    ((m+1) * (min (bczGates n) (coronGates n) + 1) + m*n + (xorRecA2B n 1).size)

/-- First width for word savings at fixed share count and at least two additions. -/
def wordWidth (n m : ℕ) :=
  let p := 3*(n*(n-1)/2)
  firstWidth (m*p) (m*p - treeWordStep n) ((m+1)*bczRand n + recA2BRand n 1)

private theorem move_step (i s a d m r : ℕ) (h : a ≤ m*s) :
    i + r*a < m*(d + r*s) ↔ i < m*d + r*(m*s-a) := by
  rw [Nat.mul_add, Nat.mul_left_comm m r, Nat.mul_sub]
  have := Nat.mul_le_mul_left r h
  omega

/-- Exact width intervals for the two minima at every length with at least three operands. -/
theorem fixed_length_widths {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (k : ℕ) :
    let D := directSum (compactAdd n k) m
    (pathGates n k m < D.net.gates ↔ gateWidth n m ≤ k) ∧
    (pathWords n k m < D.net.rands ↔ wordWidth n m ≤ k) := by
  obtain ⟨g,w⟩ := tree_steps_lt hn
  have hg := lt_of_lt_of_le g (Nat.mul_le_mul_right _ hm)
  have hw := lt_of_lt_of_le w (Nat.mul_le_mul_right _ hm)
  obtain ⟨pg,pw⟩ := path_savings n k m
  dsimp only
  rw [pg, pw, (directSum_cost _ _).1, (directSum_cost _ _).2, (convSum_cost _ _ _).1,
    (convSum_cost _ _ _).2, (prefixB_cell n k).gates, (prefixB_cell n k).rands,
    Conv.ofCircuit_gates, Conv.ofCircuit_rands, gateWidth, wordWidth,
    firstWidth_le_iff (Nat.sub_pos_of_lt hg), firstWidth_le_iff (Nat.sub_pos_of_lt hw)]
  by_cases hk : 2 ≤ k
  · obtain ⟨dg,dw⟩ := compactAdd_cost n k hn hk
    have e : 3 * ksRounds k * (n*(n-1)/2) =
        3*(n*(n-1)/2) + (ksRounds k-1) * (3*(n*(n-1)/2)) := by
      rw [Nat.mul_right_comm, mul_ksRounds]
    rw [dg, dw, e, (xorRecA2B_affine n k).1, (xorRecA2B_affine n k).2,
      and_iff_right hk, and_iff_right hk, ← Nat.add_assoc _ _ ((ksRounds k - 1) * treeGateStep n),
      ← Nat.add_assoc _ _ ((ksRounds k - 1) * treeWordStep n)]
    exact ⟨move_step _ _ _ _ _ _ hg.le, move_step _ _ _ _ _ _ hw.le⟩
  obtain ⟨dg,dw⟩ := compactAdd_cost_small n k (.inl (by omega))
  rw [dg,dw,Nat.mul_zero]
  omega

/-- At fixed share count, two additions suffice for all sufficiently large
widths. The same width threshold works for every larger sum. -/
theorem paths_eventually_lt {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ k in atTop, ∀ m, 2 ≤ m →
      pathGates n k m < (directSum (compactAdd n k) m).net.gates ∧
      pathWords n k m < (directSum (compactAdd n k) m).net.rands := by
  filter_upwards [eventually_ge_atTop (gateWidth n 2), eventually_ge_atTop (wordWidth n 2)]
    with k hg hw
  obtain ⟨g,w⟩ := fixed_length_widths hn (m := 2) le_rfl k
  have G := (path_savings n k 2).1.mp (g.mpr hg)
  have W := (path_savings n k 2).2.mp (w.mpr hw)
  intro m hm
  rw [(path_savings n k m).1, (path_savings n k m).2]
  rw [(convSum_lt_directSum_iff _ _ _ _).1] at G ⊢
  rw [(convSum_lt_directSum_iff _ _ _ _).2] at W ⊢
  exact ⟨⟨G.1, G.2.trans hm⟩, ⟨W.1, W.2.trans hm⟩⟩

end Masking.PINIJoined
