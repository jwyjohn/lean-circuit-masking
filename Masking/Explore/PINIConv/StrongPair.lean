/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Family

/-!
# Full SNI with fewer random words

A single output refresh suffices for the interval tree after register
erasure. Its tape is strictly shorter than that of the two direct
trees at every width from three shares on.
-/

@[expose] public section

namespace Masking.PINIConv

open Direct PINIMixed

/-- The interval products followed by one full Boolean refresh. -/
def strongPairA2B (n k : ℕ) : Rec.Circuit n k :=
  thenRefresh (pairRecA2B n k) (pairRecA2B_valid n k).1

/-- All inputs and outputs occur in the composite. -/
theorem strongPairA2B_valid (n k : ℕ) :
    (strongPairA2B n k).WellFormed ∧ (strongPairA2B n k).Complete :=
  ⟨seqCircuit_wellFormed _ _ _ (fullRefresh_wellFormed n k),
    PINIJoined.seqCircuit_complete _ _ _ (pairRecA2B_valid n k).2⟩

/-- The refresh preserves the decoded sum. -/
theorem strongPairA2B_implements (n k : ℕ) :
    Implements ((strongPairA2B n k).toGadget (wordInterp k))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s) :=
  thenRefresh_implements _ _ (pairRecA2B_implements n k)

/-- Joint simulation with the full SNI budget at every width. -/
theorem strongPairA2B_isSNI (n k : ℕ) :
    IsSNI ((strongPairA2B n k).toGadget (wordInterp k)) (n-1) :=
  thenRefresh_isSNI _ _ (pairRecA2B_isPINI n k (n-1)).isNI

/-- The refreshed construction has PINI at all orders. -/
theorem strongPairA2B_isPINI (n k t : ℕ) :
    IsPINI ((strongPairA2B n k).toGadget (wordInterp k)) t :=
  (strongPairA2B_isSNI n k).isPINI_each_order t

/-- Probing security for private arithmetic shares. -/
theorem strongPairA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((strongPairA2B (n+1) k).toGadget (wordInterp k))
      (addEncoding (n+1) (BitVec k)) n :=
  (strongPairA2B_isSNI (n+1) k).isProbingSecure (addEncoding_isPrivate n (BitVec k))

/-- Exact cost of the ordinary circuit including the root refresh. -/
theorem strongPairA2B_cost (n k : ℕ) :
    (strongPairA2B n k).size = 20 * ksRounds k * pairCount n + 7 * ksRounds k * mass n +
      n * (n-1) ∧
    (strongPairA2B n k).randCount = 2 * ksRounds k * pairCount n + n * (n-1) / 2 := by
  rw [strongPairA2B, thenRefresh_size, thenRefresh_randCount,
    (pairRecA2B_cost n k).1, (pairRecA2B_cost n k).2]
  exact ⟨rfl,rfl⟩

/-- Direct comparison with both unrefreshed trees and the refreshed sparse tree. -/
theorem strongPairA2B_savings (n k : ℕ) :
    (strongPairA2B n k).randCount + ksRounds k * pairCount n = (strongSparseA2B n k).randCount ∧
    ((strongPairA2B n k).randCount < (strongSparseA2B n k).randCount ↔ 2 ≤ n) ∧
    ((strongPairA2B n k).randCount < (piniRecA2B n k).randCount ↔ 3 ≤ n ∨ 2 ≤ n ∧ 4 ≤ k) ∧
    ((strongPairA2B n k).randCount < (sparseRecA2B n k).randCount ↔ 3 ≤ n ∨ 2 ≤ n ∧ 4 ≤ k) := by
  rw [(sparseRecA2B_savings n k).2, and_self, (strongSparseA2B_vs_direct n k).2.1,
    (strongPairA2B_cost n k).2, piniRecA2B_randCount_eq, Nat.mul_assoc 2, Nat.mul_assoc 3]
  have hr := one_le_ksRounds k
  have h : 0 < ksRounds k * pairCount n ↔ 2 ≤ n := by
    rw [Nat.mul_pos_iff_of_pos_left hr, pair_pos]
  refine ⟨by omega,by omega,?_⟩
  by_cases hn : 3 ≤ n
  · have hs := Rec.treeSum_split (fun i => i * (i-1) / 2) (by omega : 2 ≤ n)
    simp only [tree_pairs] at hs
    have := pair_pos (n-n/2)
    have := Nat.le_mul_of_pos_left (pairCount n) hr
    omega
  by_cases hx : n = 2
  · subst n
    have he := Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) (x := k-1) (y := 1)
    norm_num at he
    rw [show pairCount 2 = 1 by decide, Nat.mul_one]
    unfold ksRounds
    omega
  omega

/-- The gate price of saving tape is strict for two or more shares. -/
theorem strongPairA2B_gate_comparison (n k : ℕ) :
    (strongSparseA2B n k).size < (strongPairA2B n k).size ↔ 2 ≤ n := by
  rw [strongPairA2B, thenRefresh_size, (strongSparseA2B_cost n k).1, Nat.add_lt_add_iff_right]
  have := (pairRecA2B_gates n k).2
  have := (sparseRecA2B_savings n k).1
  by_cases hn : 2 ≤ n
  · omega
  have : leftCount n = 0 := by rw [← tree_left, Rec.treeSum_leaf _ (by omega)]
  omega

namespace Price

/-- Add the refreshed interval tree to the five full-order SNI candidates. -/
def StrongWithPair {n k : ℕ} (c : Rec.Circuit n k) : Prop := Strong c ∨ c = strongPairA2B n k

/-- Compare CGV with the refreshed sparse tree for gates and with the refreshed
interval tree for words. The two minima range over `StrongWithPair`. -/
theorem strongWithPair_family (n k : ℕ) :
    Family (StrongWithPair (n := n) (k := k)) Conv.IsA2B (n-1)
      (min (cgvA2B n k).size (strongSparseA2B n k).size)
      (min (cgvA2B n k).randCount (strongPairA2B n k).randCount) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro c (h | rfl)
    · exact (strong_family n k).valid h
    exact ⟨(strongPairA2B_valid n k).1,(strongPairA2B_valid n k).2,strongPairA2B_implements n k,
      strongPairA2B_isPINI n k,rfl,rfl⟩
  · rintro c (h | rfl)
    · exact (strong_family n k).strong h
    exact strongPairA2B_isSNI n k
  · obtain ⟨⟨u,hu,e⟩,low⟩ := (sni_minima n k).1
    refine ⟨⟨u,.inl hu,e⟩,?_⟩
    rintro _ ⟨c,h | rfl,rfl⟩
    · exact low ⟨c,h,rfl⟩
    have := strongPairA2B_gate_comparison n k
    by_cases hn : 2 ≤ n
    · omega
    have hp : pairCount n = 0 := by have := pair_pos n; omega
    have hm : mass n = 0 := by rw [← tree_mass, Rec.treeSum_leaf _ (by omega)]
    rw [(strongSparseA2B_vs_direct n k).1, piniRecA2B_size_eq, hp, hm]
    simp [show n-1 = 0 by omega]
  have ha : StrongWithPair (cgvA2B n k) := .inl (.inr (.inl rfl))
  have hb : StrongWithPair (strongPairA2B n k) := .inr rfl
  constructor
  · rcases le_total (cgvA2B n k).randCount (strongPairA2B n k).randCount with h | h
    · exact ⟨_,ha,(min_eq_left h).symm⟩
    exact ⟨_,hb,(min_eq_right h).symm⟩
  rintro _ ⟨c,h | rfl,rfl⟩
  · have low : min (cgvA2B n k).randCount (strongSparseA2B n k).randCount ≤ c.randCount :=
      (sni_minima n k).2.2 ⟨c,h,rfl⟩
    have := (strongPairA2B_savings n k).1
    omega
  exact min_le_right _ _

end Price

end Masking.PINIConv
