/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PriceLimits
public import Masking.Explore.PINIJoined.FixedLength

/-!
# Sums through six B2A and six A2B circuits

Each operand uses an independent copy of the same input conversion.
The sparse return minimizes both costs. The best input can depend on
which cost we minimize.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINIMixed

variable {n k : ℕ}

/-- The six A2B circuits based on prefix addition. -/
def GeneralOutput (A : ConvCircuit n k) : Prop :=
  OutputChoice A ∨ A = piniRecA2B n k ∨ A = sparseRecA2B n k ∨ A = strongSparseA2B n k

/-- Each of the 36 choices has the adder and sum contracts at every order. -/
theorem general_circuits {B A : ConvCircuit n k} (hb : Price.DirectB B) (ha : GeneralOutput A)
    (m t : ℕ) :
    let S := convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m
    ConversionUse (Conv.ofCircuit B) (Conv.ofCircuit A)
      (2 * B.size + n + A.size) (2 * B.randCount + A.randCount) ∧
    S.net.Performs S.out t ((m+1) * B.size + m*n + A.size)
      ((m+1) * B.randCount + A.randCount) (fun s _ => ∑ i, s i) := by
  have b : Conv.Valid B Conv.IsB2A B.size B.randCount := by
    rcases hb with h | rfl
    · exact h.valid
    exact ⟨piniRecB2A_wellFormed n k, piniRecB2A_complete n k,
      piniRecB2A_implements n k, piniRecB2A_isPINI n k, rfl, rfl⟩
  have a : Conv.Valid A Conv.IsA2B A.size A.randCount := by
    rcases ha with h | rfl | rfl | rfl
    · exact h.valid
    · exact ⟨piniRecA2B_wellFormed n k, piniRecA2B_complete n k,
        piniRecA2B_implements n k, piniRecA2B_isPINI n k, rfl, rfl⟩
    · exact ⟨(sparseRecA2B_interfaces n k).1,(sparseRecA2B_interfaces n k).2,
        sparseRecA2B_implements n k, sparseRecA2B_isPINI n k, rfl, rfl⟩
    · exact ⟨(strongSparseA2B_interfaces n k).1,(strongSparseA2B_interfaces n k).2,
        strongSparseA2B_implements n k, strongSparseA2B_isPINI n k, rfl, rfl⟩
  exact ⟨conversionUse b a, convSum_performs (b.b2a t) (a.a2b t) m⟩

/-- The sparse return attains both minima in this family. -/
theorem GeneralOutput.minimum {A : ConvCircuit n k} (h : GeneralOutput A) :
    (sparseRecA2B n k).size ≤ A.size ∧ (sparseRecA2B n k).randCount ≤ A.randCount := by
  have := sparseRecA2B_savings n k
  rcases h with h | rfl | rfl | rfl
  · have := h.minimum
    have := piniRecA2B_savings n k
    omega
  · omega
  · exact ⟨le_rfl,le_rfl⟩
  · have := strongSparseA2B_cost n k
    omega

/-- Least gate count for a sum of `m+1` operands over the 36 pairs. -/
def generalGates (n k m : ℕ) :=
  (m+1) * min (min (bczGates n) (coronGates n) + 1) (piniRecB2A n k).size +
    m*n + (sparseRecA2B n k).size

/-- Least random word count over the same 36 pairs. -/
def generalWords (n k m : ℕ) :=
  (m+1) * min (bczRand n) (piniRecB2A n k).randCount + (sparseRecA2B n k).randCount

/-- Actual sum networks attain both minima. The input choices can differ. -/
theorem general_minima (n k m : ℕ) :
    IsLeast {g | ∃ B A : ConvCircuit n k, Price.DirectB B ∧ GeneralOutput A ∧
      (convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m).net.gates = g} (generalGates n k m) ∧
    IsLeast {w | ∃ B A : ConvCircuit n k, Price.DirectB B ∧ GeneralOutput A ∧
      (convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m).net.rands = w} (generalWords n k m) := by
  obtain ⟨⟨⟨B,hb,g⟩,lg⟩,⟨⟨C,hc,w⟩,lw⟩⟩ := Price.b2a_minima n k
  have a : GeneralOutput (sparseRecA2B n k) := .inr (.inr (.inl rfl))
  refine ⟨⟨⟨B,_,hb,a,?_⟩,?_⟩,⟨⟨C,_,hc,a,?_⟩,?_⟩⟩
  · rw [(convSum_cost _ _ _).1, Conv.ofCircuit_gates, Conv.ofCircuit_gates, g, generalGates]
  · rintro _ ⟨D,A,hd,ha,rfl⟩
    rw [(convSum_cost _ _ _).1, Conv.ofCircuit_gates, Conv.ofCircuit_gates]
    exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (lg ⟨D,hd,rfl⟩)) _) ha.minimum.1
  · rw [(convSum_cost _ _ _).2, Conv.ofCircuit_rands, Conv.ofCircuit_rands, w, generalWords]
  · rintro _ ⟨D,A,hd,ha,rfl⟩
    rw [(convSum_cost _ _ _).2, Conv.ofCircuit_rands, Conv.ofCircuit_rands]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (lw ⟨D,hd,rfl⟩)) ha.minimum.2

/-- Both witnesses work at all orders, including below the privacy threshold. -/
theorem general_witnesses (n k m : ℕ) :
    ∃ B C : ConvCircuit n k, Price.DirectB B ∧ Price.DirectB C ∧
      let A := Conv.ofCircuit (sparseRecA2B n k)
      let S := convSum (Conv.ofCircuit B) A m
      let T := convSum (Conv.ofCircuit C) A m
      ∀ t, S.net.Performs S.out t (generalGates n k m) S.net.rands (fun s _ => ∑ i, s i) ∧
        T.net.Performs T.out t T.net.gates (generalWords n k m) (fun s _ => ∑ i, s i) := by
  obtain ⟨⟨⟨B,hb,g⟩,_⟩,⟨⟨C,hc,w⟩,_⟩⟩ := Price.b2a_minima n k
  have a : GeneralOutput (sparseRecA2B n k) := .inr (.inr (.inl rfl))
  refine ⟨B,C,hb,hc,fun t => ?_⟩
  rw [generalGates, generalWords, ← g, ← w, (convSum_cost _ _ _).2, (convSum_cost _ _ _).1]
  exact ⟨(general_circuits hb a m t).2, (general_circuits hc a m t).2⟩

/-- The single-addition networks have the same two minima as sums at `m=1`. -/
theorem general_adder_minima (n k : ℕ) :
    IsLeast {g | ∃ B A : ConvCircuit n k, Price.DirectB B ∧ GeneralOutput A ∧
      (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).gates = g} (generalGates n k 1) ∧
    IsLeast {w | ∃ B A : ConvCircuit n k, Price.DirectB B ∧ GeneralOutput A ∧
      (convAdder (Conv.ofCircuit B) (Conv.ofCircuit A)).rands = w} (generalWords n k 1) := by
  simpa only [convAdder_gates, convAdder_rands, (convSum_cost _ _ _).1,
    (convSum_cost _ _ _).2, Nat.one_mul] using general_minima n k 1

/-- The two new conversions are wires on leaves. -/
theorem general_leaf_costs (hn : n ≤ 1) (k m : ℕ) :
    (generalGates n k m, generalWords n k m) = (m*n, 0) := by
  have hg := sparseRecA2B_savings n k
  have hd : (piniRecA2B n k).size = 0 := by
    rw [piniRecA2B_size, piniRecA2BGates, Rec.treeSum_leaf _ (by omega)]
  have hw : (piniRecA2B n k).randCount = 0 := by
    rw [piniRecA2B_randCount, piniRecA2BRand, Rec.treeSum_leaf _ (by omega)]
  simp [generalGates, generalWords, piniRecB2A_size, piniRecB2A_randCount, piniRecB2AGates,
    piniRecB2ARand, show ¬2 ≤ n by omega, hg.2, hw,
    show (sparseRecA2B n k).size = 0 by omega]

/-- Express the large compact branch in pairs and shares.
Adding one gives the dense node cost. -/
theorem compact_node (n k : ℕ) :
    7*n^2 + (ksRounds k-1)*(7*n^2-2*n) =
      14 * ksRounds k * (n*(n-1)/2) + (5 * ksRounds k + 2)*n := by
  have h := Rec.pairs n
  rw [show 7*n^2-2*n = 14*(n*(n-1)/2) + 5*n by omega, ← h,
    ← Nat.sub_add_cancel (one_le_ksRounds k), Nat.add_sub_cancel]
  ring

private theorem root_costs (hn : 2 ≤ n) (k : ℕ) :
    (compactAdd n k).size ≤ 14 * ksRounds k * (n*(n-1)/2) + (5 * ksRounds k + 2)*n ∧
    (compactAdd n k).randCount ≤ 3 * ksRounds k * (n*(n-1)/2) := by
  rw [← compact_node]
  by_cases hk : 2 ≤ k
  · have := compactAdd_cost n k hn hk
    omega
  have := compactAdd_cost_small n k (.inl (by omega))
  have : n ≤ n^2 := Nat.le_self_pow (by decide) _
  omega

/-- The sparse output alone costs at least one compact addition. The new
input conversion strictly exceeds that cost whenever there is a split. -/
theorem compact_vs_sparse (hn : 2 ≤ n) (k : ℕ) :
    (compactAdd n k).size ≤ (sparseRecA2B n k).size ∧
    (compactAdd n k).randCount ≤ (sparseRecA2B n k).randCount ∧
    (compactAdd n k).size < (piniRecB2A n k).size ∧
    (compactAdd n k).randCount < (piniRecB2A n k).randCount := by
  have h := root_costs hn k
  have g := (sparseRecA2B_savings n k).1
  have w := (sparseRecA2B_savings n k).2
  rw [piniRecA2B_size_eq] at g
  rw [piniRecA2B_randCount_eq] at w
  have mass : n ≤ Direct.mass n := by
    rw [← Direct.tree_mass, Rec.treeSum_split _ hn]
    exact Nat.le_add_left _ _
  have count : Direct.leftCount n ≤ Direct.mass n - 1 := by
    have aux (i : ℕ) : 2 * Direct.leftCount i ≤ Direct.mass i := by
      rw [← Direct.tree_left, ← Direct.tree_mass]
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        by_cases hi : 2 ≤ i
        · have := ih (i/2) (by omega)
          have := ih (i-i/2) (by omega)
          rw [Rec.treeSum_split _ hi, Rec.treeSum_split id hi, id_eq]
          omega
        simp [Rec.treeSum_leaf _ (show i < 2 by omega)]
    have := aux n
    omega
  have := Nat.mul_le_mul_left (14 * ksRounds k) (Direct.root_le n hn)
  have := Nat.mul_le_mul_left (3 * ksRounds k) (Direct.root_le n hn)
  have u := Nat.mul_le_mul_left (5 * ksRounds k + 1) mass
  have extra (i : ℕ) : (5 * ksRounds k + 2) * i = (5 * ksRounds k + 1) * i + i :=
    Nat.succ_mul _ i
  rw [extra] at g h
  rw [piniRecB2A_size_eq n k hn, Direct.gates_eq, piniRecB2A_randCount_eq n k hn,
    extra]
  omega

/-- For one addition both strict savings hold exactly from two shares. -/
theorem compact_vs_general (n k : ℕ) :
    ((compactAdd n k).size < generalGates n k 1 ↔ 2 ≤ n) ∧
    ((compactAdd n k).randCount < generalWords n k 1 ↔ 2 ≤ n) := by
  by_cases hn : 2 ≤ n
  · have := compact_vs_sparse hn k
    have := Price.b2a_positive n k hn
    unfold generalGates generalWords
    simp only [one_mul]
    omega
  have h := Prod.mk.inj (general_leaf_costs (n := n) (by omega) k 1)
  rw [one_mul] at h
  have := compactAdd_cost_small n k (.inr (by omega))
  omega

end Masking.PINIJoined
