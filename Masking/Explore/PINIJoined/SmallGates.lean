/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.StrongGates
public import Masking.Explore.PINIJoined.GeneralPaths
public import Masking.Explore.PINILimits.GateTransfer
public import Masking.Explore.PINILimits.Seven
public import Masking.Explore.PINIConv.StrongPair
public import Masking.Explore.A2BCost.Short

/-!
# Two-share conversion costs with the short carry circuits

The three-bit witness needs a refresh for the strong upper bound.
At four bits the same circuit supplies both bounds.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINILimits PINIMixed A2BCostAlt

/-- Gate upper endpoint at widths from three. The flag requests SNI. -/
def shortUpper (strong : Bool) (k : ℕ) : ℕ :=
  if k = 3 then (if strong then 15 else 13)
  else if k = 4 then 23 else Reuse.gates k + 2

/-- Both order-one gate intervals and all four tape minima at every width. -/
theorem joined_two_share_costs (k : ℕ) :
    (if k ≤ 2 then
      piniA2BGateComplexity k = (if k = 2 then 4 else 0) ∧
      piniB2AGateComplexity k = (if k = 2 then 4 else 0) ∧
      sniA2BGateComplexity k = ↑(2*k) ∧ sniB2AGateComplexity k = ↑(2*k)
    else
      (5 ≤ piniA2BGateComplexity k ∧ piniA2BGateComplexity k ≤ ↑(shortUpper false k) ∧
       5 ≤ piniB2AGateComplexity k ∧ piniB2AGateComplexity k ≤ 7) ∧
      (5 ≤ sniA2BGateComplexity k ∧ sniA2BGateComplexity k ≤ ↑(shortUpper true k) ∧
       5 ≤ sniB2AGateComplexity k ∧ sniB2AGateComplexity k ≤ 7)) ∧
    LeastWords (IsPINIA2B (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsPINIB2A (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIA2B (k := k)) (if 1 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIB2A (k := k)) (if 1 ≤ k then 1 else 0) := by
  obtain ⟨h,w⟩ := two_share_costs k
  refine ⟨?_,w⟩
  split
  next hk => simpa only [ite_eq_left hk] using h
  next hk =>
    rw [ite_eq_right hk] at h
    refine ⟨⟨h.1.1,?_,h.1.2.2⟩,⟨h.2.1,?_,h.2.2.2⟩⟩
    · by_cases h3 : k = 3
      · subst k
        exact piniA2BGateComplexity_three_le_thirteen
      by_cases h4 : k = 4
      · subst k
        exact piniA2BGateComplexity_four_le
      simpa only [shortUpper, gateUpper, ite_eq_right h3, ite_eq_right h4] using h.1.2.1
    · by_cases h3 : k = 3
      · subst k
        obtain ⟨hw,hc,hp⟩ := thirteen_isPINIA2B
        have e := sniA2B_le_refresh (c := thirteen)
          ⟨hw,hc,hp.isNI.isProbingSecure (addEncoding_isPrivate 1 _)⟩
        rw [thirteen_cost.1] at e
        exact e
      by_cases h4 : k = 4
      · subst k
        have hs : IsSNIA2B twentyThree :=
          ⟨twentyThree_isPINIA2B.1,twentyThree_isPINIA2B.2.1,twentyThree_isSNI⟩
        have e := minCost_le (cost := fun c : A2BCircuit 4 => c.size) hs
        rw [twentyThree_cost.1] at e
        exact e
      simpa only [shortUpper, gateUpper, ite_eq_right h3, ite_eq_right h4] using h.2.2.1

/-- The refreshed shared-product cost reaches the new endpoint from five
bits. It beats the one-word Goubin count from eight bits. -/
theorem reuse_cutoffs (strong : Bool) {k : ℕ} (hk : 3 ≤ k) :
    let u := Reuse.gates k + 2
    (shortUpper strong k < gateUpper strong k ↔ k ≤ 4) ∧
    (shortUpper strong k = u ↔ 5 ≤ k) ∧
    (u < (goubinA2BOneRand k).size ↔ 8 ≤ k) ∧
    (u = (goubinA2BOneRand k).size ↔ k ≤ 7) ∧
    u < (evenA2B k).size ∧ u < (logA2B k).size ∧
    ∀ c : ConvCircuit 2 k, GeneralOutput c ∨ c = pairRecA2B 2 k ∨
      c = strongPairA2B 2 k → u < c.size := by
  dsimp only
  rw [goubinA2BOneRand_size _ (by omega), evenA2B_size _ (by omega), logA2B_size]
  have h : Reuse.gates k + 2 ≤ 5*k+5 ∧ (Reuse.gates k + 2 = 5*k+5 ↔ k ≤ 7) ∧
      Reuse.gates k + 2 < 28*ksRounds k-1 ∧ Reuse.gates k + 2 < 24*ksRounds k+4 := by
    by_cases e : k = 3
    · subst k
      decide
    have h := gate_candidate_widths false hk
    simp only [gateUpper, ite_eq_right e, Bool.false_eq_true, ite_false] at h
    omega
  refine ⟨?_,?_,by omega,h.2.1,by omega,h.2.2.1,?_⟩
  · by_cases e : k = 3
    · subst k
      cases strong <;> decide
    by_cases f : k = 4
    · subst k
      cases strong <;> decide
    simp [shortUpper,gateUpper,e,f,show ¬ k ≤ 4 by omega]
  · by_cases e : k = 3
    · subst k
      cases strong <;> decide
    by_cases f : k = 4
    · subst k
      cases strong <;> decide
    simp [shortUpper,e,f,show 5 ≤ k by omega]
  intro c hc
  have lt : Reuse.gates k + 2 < (sparseRecA2B 2 k).size :=
    (sparse_two_cost k).1.symm ▸ h.2.2.2
  rcases hc with hc | rfl | rfl
  · exact lt.trans_le hc.minimum.1
  all_goals
    have l := (GeneralOutput.minimum (n := 2) (k := k) (A := piniRecA2B 2 k)
      (.inr (.inl rfl))).1
    have p := (pairRecA2B_gates 2 k).2.mpr le_rfl
    have q := (pairRecA2B_cost 2 k).1
    have s := strongPairA2B_cost 2 k
    omega

/-- Both seven-gate inputs in the two-share family attain the restricted
minimum, including when SNI is required. -/
theorem xorMask_minima {k : ℕ} (hk : 3 ≤ k) :
    (∀ c : ConvCircuit 2 k, TwoB c → c.size = 7 → XorMasks c ∧ IsSNIB2A c) ∧
    IsLeast {m : ℕ | ∃ c : A2BCircuit k, XorMasks c ∧ IsPINIB2A c ∧ c.size = m} 7 ∧
    IsLeast {m : ℕ | ∃ c : A2BCircuit k, XorMasks c ∧ IsSNIB2A c ∧ c.size = m} 7 := by
  have each (c : ConvCircuit 2 k) (h : TwoB c) (e : c.size = 7) :
      XorMasks c ∧ IsSNIB2A c := by
    have hw := h.valid.1
    rcases h with rfl | rfl | rfl
    · exact ⟨oneWordB2A_xorMasks k,hw,oneWordB2A_implements k,oneWordB2A_isSNI k⟩
    · exact ⟨goubinB2AOneRand_xorMasks k,hw,goubinB2AOneRand_implements k,
        goubinB2AOneRand_isSNI k⟩
    rw [evenB2A_size] at e
    contradiction
  have a := each _ (.inl rfl) (oneWordB2A_size k)
  refine ⟨each,isLeast_size_isPINI_b2a_xorMasks hk,
    ⟨_,a.1,a.2,oneWordB2A_size k⟩,?_⟩
  rintro _ ⟨c,hm,h,rfl⟩
  exact seven_le_size_of_xorMasks_b2a hk c hm ⟨h.1,h.2.1,h.2.2.isPINI_each_order 1⟩

/-- The original seven-gate program also computes both masks.
This statement concerns its gates alone. -/
theorem original_xorMasks (k : ℕ) : XorMasks (goubinB2A k) := by
  refine ⟨⟨rfl,rfl⟩,⟨0,by change 0 < 7; decide⟩,⟨3,by change 3 < 7; decide⟩,
    fun h => (by decide : (0 : ℕ) ≠ 3) (congrArg Fin.val h),fun _ _ _ => rfl,?_⟩
  exact fun _ b r => BitVec.xor_comm r b

private theorem fast_costs {k : ℕ} (hk : 2 ≤ k) :
    (Reuse.gates k + 2 < (fast k).size ↔ k = 2 ∨ 10 ≤ k) ∧
    (Reuse.gates k + 2 < (fast k).size + 2 ↔ k = 2 ∨ 8 ≤ k) := by
  rw [(fast_spec k).2.2.1,ite_eq_right (by omega)]
  by_cases h : 10 ≤ k
  · have he : 0 < A2BCostAlt.exponent k := by
      have e := A2BCostAlt.exponent_le_iff k 0
      rw [rounds_le_iff] at e
      norm_num at e
      omega
    have v := Reuse.gates_le k (A2BCostAlt.exponent k) (rounds k (A2BCostAlt.exponent k))
      ((rounds_le_iff _ _ _).mp le_rfl)
    rw [Reuse.cost,ite_eq_right (by
      have t := rounds_le_iff k (A2BCostAlt.exponent k) 0
      rw [zero_mul] at t
      omega),ite_eq_right (by omega)] at v
    unfold A2BCostAlt.gates
    omega
  have : k ≤ 9 := by omega
  interval_cases k <;> decide

/-- Include width two and the probing circuits in the size comparisons.
The extra two gates represent an arithmetic input refresh. -/
theorem explicit_cutoffs {k : ℕ} (hk : 2 ≤ k) :
    let u := Reuse.gates k + 2
    (u < (goubinA2BOneRand k).size ↔ k = 2 ∨ 8 ≤ k) ∧
    (u < (fast k).size ↔ k = 2 ∨ 10 ≤ k) ∧
    (u < (fast k).size + 2 ↔ k = 2 ∨ 8 ≤ k) ∧
    (3 ≤ k → (u < (shortA2B k).size ↔ 10 ≤ k) ∧ (u < (shortA2B k).size + 2 ↔ 8 ≤ k)) ∧
    u < (cgvA2B 2 k).size ∧ u < (ksA2B k).size ∧ u < (evenA2B k).size ∧
    u < (logA2B k).size ∧ u < (sparseRecA2B 2 k).size := by
  dsimp only
  obtain ⟨a,b⟩ := fast_costs hk
  refine ⟨?_,a,b,?_,?_⟩
  · rcases hk.eq_or_lt with rfl | h
    · rw [goubinA2BOneRand_size _ (by decide)]
      decide
    have := (reuse_cutoffs false h).2.2.1
    omega
  · intro h
    rw [shortA2B_size h]
    have v := Reuse.gates_le k 1 ((k-1)/2) (by norm_num; omega)
    simp [Reuse.cost,show (k-1)/2 ≠ 0 by omega] at v
    by_cases t : 10 ≤ k
    · omega
    have : k ≤ 9 := by omega
    interval_cases k <;> decide
  · rw [cgvA2B_size,ksA2B_size,evenA2B_size _ (by omega),logA2B_size,(sparse_two_cost k).1]
    change Reuse.gates k + 2 < 2 + 1 * (2 + (8+2+(k-1)*(8+4)+2)) + 1 ∧ _
    by_cases e : k ≤ 3
    · interval_cases k <;> decide
    have v := le_two_pow_ksRounds k
    have hr : 2 ≤ ksRounds k := by
      by_contra! l
      rw [show ksRounds k = 1 by have := one_le_ksRounds k; omega] at v
      norm_num at v
      omega
    have w := Reuse.gates_le k (ksRounds k) 1 (by omega)
    simp [Reuse.cost,show ksRounds k ≠ 0 by omega] at w
    have y := (gate_candidate_widths false (k := k) (by omega)).2.2.2.1
    rw [gateUpper,ite_eq_right (by omega)] at y
    omega

end Masking.PINIJoined
