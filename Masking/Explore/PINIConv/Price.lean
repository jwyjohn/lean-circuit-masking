/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectB2ACost
public import Masking.Explore.PINIConv.SparseA2B
public import Masking.Explore.PINIConv.Table
public import Masking.Explore.PINIJoined.BestPaths
public import Masking.Explore.PINILimits.Four

/-!
# The price of strong noninterference

One output refresh suffices for the entire sparse tree. Compare the
result with each balanced conversion, both chains and the conversions
with costs independent of width. The last two minima range over all
well-formed correct two-share 1-SNI word conversions at width two.
-/

@[expose] public section

namespace Masking.PINIConv

open Direct PINIJoined PINIMixed

/-- One full refresh after the sparse conversion. -/
def strongSparseA2B (n k : ℕ) : Rec.Circuit n k :=
  thenRefresh (sparseRecA2B n k) (sparseRecA2B_interfaces n k).1

/-- The output refresh preserves both circuit interface conditions. -/
theorem strongSparseA2B_interfaces (n k : ℕ) :
    (strongSparseA2B n k).WellFormed ∧ (strongSparseA2B n k).Complete :=
  ⟨seqCircuit_wellFormed _ _ _ (fullRefresh_wellFormed n k),
    seqCircuit_complete _ _ _ (sparseRecA2B_interfaces n k).2⟩

/-- The final refresh preserves the XOR of the sparse tree. -/
theorem strongSparseA2B_implements (n k : ℕ) :
    Implements ((strongSparseA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (xorEncoding n k) (fun s => s) :=
  thenRefresh_implements _ _ (sparseRecA2B_implements n k)

/-- A single refresh gives SNI at the full order. -/
theorem strongSparseA2B_isSNI (n k : ℕ) :
    IsSNI ((strongSparseA2B n k).toGadget (wordInterp k)) (n - 1) :=
  thenRefresh_isSNI _ _ (sparseRecA2B_isPINI n k (n - 1)).isNI

/-- The refreshed tree meets PINI at every order. -/
theorem strongSparseA2B_isPINI (n k t : ℕ) :
    IsPINI ((strongSparseA2B n k).toGadget (wordInterp k)) t :=
  (strongSparseA2B_isSNI n k).isPINI_each_order t

/-- The conversion protects additive inputs with one more share than probes. -/
theorem strongSparseA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((strongSparseA2B (n + 1) k).toGadget (wordInterp k))
      (addEncoding (n + 1) (BitVec k)) n :=
  (strongSparseA2B_isSNI (n + 1) k).isProbingSecure (addEncoding_isPrivate n (BitVec k))

/-- The extra cost is one pairwise refresh at the root. -/
theorem strongSparseA2B_cost (n k : ℕ) :
    (strongSparseA2B n k).size = (sparseRecA2B n k).size + n * (n - 1) ∧
    (strongSparseA2B n k).randCount = (sparseRecA2B n k).randCount + n * (n - 1) / 2 :=
  ⟨thenRefresh_size _ _, thenRefresh_randCount _ _⟩

/-- A single output refresh saves all the pairs below the root. -/
theorem strongSparseA2B_savings (n k : ℕ) :
    (strongSparseA2B n k).size + pairCount n = (xorRecA2B n k).size ∧
    (strongSparseA2B n k).randCount + (pairCount n - n * (n - 1) / 2) =
      (xorRecA2B n k).randCount := by
  have h := pair_partition n
  rw [tree_pairs] at h
  have := strongSparseA2B_cost n k
  have := sparseRecA2B_savings n k
  have := piniRecA2B_savings n k
  have : n * (n - 1) / 2 ≤ pairCount n := by
    by_cases hn : 2 ≤ n
    · exact root_le n hn
    simp [show n - 1 = 0 by omega]
  omega

/-- The pairwise XOR tree uses more gates from two shares and more words from three. -/
theorem strongSparseA2B_lt_iff (n k : ℕ) :
    ((strongSparseA2B n k).size < (xorRecA2B n k).size ↔ 2 ≤ n) ∧
    ((strongSparseA2B n k).randCount < (xorRecA2B n k).randCount ↔ 3 ≤ n) := by
  have := strongSparseA2B_savings n k
  have := pair_pos n
  by_cases hn : 2 ≤ n
  · have h := Rec.treeSum_split (fun i => i * (i - 1) / 2) hn
    simp only [tree_pairs] at h
    have := pair_pos (n / 2)
    have := pair_pos (n - n / 2)
    omega
  omega

namespace Price

variable {n k : ℕ}

/-- SNI candidates for arbitrary share counts, including the two chains. -/
def Strong (c : Rec.Circuit n k) : Prop :=
  OutputChoice c ∨ c = cgvA2B n k ∨ c = strongSparseA2B n k

/-- Extend the SNI family by the two direct PINI trees. -/
def DirectA (c : Rec.Circuit n k) : Prop :=
  Strong c ∨ c = piniRecA2B n k ∨ c = sparseRecA2B n k

/-- The three earlier prefix circuits, the two exponential circuits and the new B2A. -/
def DirectB (c : Rec.Circuit n k) : Prop :=
  InputChoice c ∨ c = piniRecB2A n k

/-- Each resource has its own minimum over the specified family. -/
def Minima (F : Rec.Circuit n k → Prop) (g r : ℕ) : Prop :=
  IsLeast {i | ∃ c, F c ∧ c.size = i} g ∧
  IsLeast {i | ∃ c, F c ∧ c.randCount = i} r

private theorem least {F : Rec.Circuit n k → Prop} {u v : Rec.Circuit n k}
    (hu : F u) (hv : F v) (f : Rec.Circuit n k → ℕ)
    (h : ∀ c, F c → min (f u) (f v) ≤ f c) :
    IsLeast {i | ∃ c, F c ∧ f c = i} (min (f u) (f v)) := by
  refine ⟨?_, ?_⟩
  · rcases le_total (f u) (f v) with e | e
    · exact ⟨u, hu, (min_eq_left e).symm⟩
    · exact ⟨v, hv, (min_eq_right e).symm⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact h c hc

private theorem minima {F : Rec.Circuit n k → Prop} {u v : Rec.Circuit n k}
    (hu : F u) (hv : F v) (h : ∀ c, F c →
      min u.size v.size ≤ c.size ∧ min u.randCount v.randCount ≤ c.randCount) :
    Minima F (min u.size v.size) (min u.randCount v.randCount) :=
  ⟨least hu hv _ (fun c hc => (h c hc).1), least hu hv _ (fun c hc => (h c hc).2)⟩

private theorem strong_le (c : Rec.Circuit n k) (hc : Strong c) :
    min (cgvA2B n k).size (strongSparseA2B n k).size ≤ c.size ∧
    min (cgvA2B n k).randCount (strongSparseA2B n k).randCount ≤ c.randCount := by
  rcases hc with h | rfl | rfl
  · have := h.minimum
    have := strongSparseA2B_savings n k
    omega
  · exact ⟨min_le_left _ _, min_le_left _ _⟩
  · exact ⟨min_le_right _ _, min_le_right _ _⟩

/-- Among the five SNI circuits the carry chain and the refreshed sparse tree suffice. -/
theorem sni_minima (n k : ℕ) :
    Minima (Strong (n := n) (k := k)) (min (cgvA2B n k).size (strongSparseA2B n k).size)
      (min (cgvA2B n k).randCount (strongSparseA2B n k).randCount) :=
  minima (.inr (.inl rfl)) (.inr (.inr rfl)) strong_le

/-- Among all seven A2B circuits the carry chain and the sparse tree suffice. -/
theorem pini_minima (n k : ℕ) :
    Minima (DirectA (n := n) (k := k)) (min (cgvA2B n k).size (sparseRecA2B n k).size)
      (min (cgvA2B n k).randCount (sparseRecA2B n k).randCount) := by
  apply minima (.inl (.inr (.inl rfl))) (.inr (.inr rfl))
  rintro c (h | rfl | rfl)
  · have := strong_le c h
    have := strongSparseA2B_cost n k
    omega
  · have := sparseRecA2B_savings n k
    omega
  · exact ⟨min_le_right _ _, min_le_right _ _⟩

/-- Both notions have the same B2A candidates and the same two minima. -/
theorem b2a_minima (n k : ℕ) :
    Minima (DirectB (n := n) (k := k))
      (min (min (bczGates n) (coronGates n) + 1) (piniRecB2A n k).size)
      (min (bczRand n) (piniRecB2A n k).randCount) := by
  rw [← (prefixB_cell n k).gates, ← (prefixB_cell n k).rands]
  apply minima (.inl (prefixB_choice n k)) (.inr rfl)
  rintro c (h | rfl)
  · obtain ⟨a,b⟩ := h.bounds
    rw [(prefix_counts n k).1] at a
    rw [(prefix_counts n k).2] at b
    have := piniRecB2A_savings n k
    omega
  · exact ⟨min_le_right _ _, min_le_right _ _⟩

/-- Closed gate count of the BCZ core, including the parity correction. -/
theorem bczGates_closed (n : ℕ) (hn : 1 ≤ n) :
    3 * bczGates n + 15 * n + 26 = 22 * 2 ^ n + (if n % 2 = 0 then 1 else 0) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_succ, bczGates]
    split_ifs at * <;> omega

end Price

open PINILimits

/-- Four gates suffice and are necessary even with SNI at two shares and width two. -/
theorem isLeast_size_isSNI_a2b_two :
    IsLeast {g : ℕ | ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2)
        (fun s => s) ∧ IsSNI (c.toGadget (wordInterp 2)) 1 ∧ c.size = g} 4 := by
  refine ⟨⟨_, (isSecureA2B_a2bTwoBit).1, a2bTwoBit_implements,
    (fastIsSNI_iff _ 1).mp (by decide +kernel), a2bTwoBit_size⟩, ?_⟩
  rintro _ ⟨c, hw, hc, hs, rfl⟩
  exact four_le_size_of_isPINI_a2b le_rfl c hw hc (hs.isPINI_each_order 1)

/-- The same four-gate minimum holds for B2A with SNI at two shares and width two. -/
theorem isLeast_size_isSNI_b2a_two :
    IsLeast {g : ℕ | ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
        (fun s => s) ∧ IsSNI (c.toGadget (wordInterp 2)) 1 ∧ c.size = g} 4 := by
  refine ⟨⟨_, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ b2aTwoBit_buildOk, b2aTwoBit_implements,
    (fastIsSNI_iff _ 1).mp (by decide +kernel), b2aTwoBit_size⟩, ?_⟩
  rintro _ ⟨c, hw, hc, hs, rfl⟩
  exact four_le_size_of_isPINI_b2a le_rfl c hw hc (hs.isPINI_each_order 1)

end Masking.PINIConv
