/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.SmallGates
public import Masking.Explore.PINILimits.OneCount

/-!
# Two shares with the shifted seed

The endpoints refer to one resource at a time. The strong flag selects
SNI at order one. All unrestricted minima allow arbitrary word gates.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINILimits A2BCostAlt

/-- A least cost exists in the closed interval. The upper cost is attainable. -/
def CostRange (S : Set ℕ) (l u : ℕ) : Prop :=
  u ∈ S ∧ ∃ a, IsLeast S a ∧ l ≤ a ∧ a ≤ u

/-- An attained endpoint and a universal lower bound give a range. -/
theorem CostRange.of_mem {S : Set ℕ} {l u : ℕ} (hu : u ∈ S)
    (hl : ∀ a ∈ S, l ≤ a) : CostRange S l u := by
  classical
  have h : ∃ a, a ∈ S := ⟨u,hu⟩
  exact ⟨hu,Nat.find h,⟨Nat.find_spec h,fun _ ha => Nat.find_min' h ha⟩,
    hl _ (Nat.find_spec h),Nat.find_min' h hu⟩

/-- Equal endpoints certify a minimum. -/
theorem CostRange.exact_cost {S : Set ℕ} {l : ℕ} (h : CostRange S l l) : IsLeast S l :=
  ⟨h.1,fun _ ha => by obtain ⟨_,hm,hl,_⟩ := h.2; exact hl.trans (hm.2 ha)⟩

/-- The endpoint ratio bounds the cost of the witness divided by the optimum. -/
theorem CostRange.ratio {S : Set ℕ} {l u : ℕ} (h : CostRange S l u) (hl : 0 < l) :
    ∃ a, IsLeast S a ∧ 1 ≤ (u : ℚ) / a ∧ (u : ℚ) / a ≤ (u : ℚ) / l := by
  obtain ⟨a,hm,ha,hb⟩ := h.2
  have hp : 0 < (a : ℚ) := by exact_mod_cast hl.trans_le ha
  exact ⟨a,hm,(one_le_div hp).mpr (by exact_mod_cast hb),
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast ha)⟩

/-- A2B with a two-gate arithmetic refresh on the shared-product program. -/
def freshReuse (k : ℕ) :=
  seqCircuit (reuse k) (addRefreshTwo k) (addRefreshTwo_wellFormed k)

/-- The actual refreshed circuit uses two gates at widths zero and one. -/
theorem freshReuse_spec (k : ℕ) :
    IsSNIA2B (freshReuse k) ∧
    (freshReuse k).size = (if k ≤ 1 then 2 else Reuse.gates k + 2) := by
  have h := Joined.isSecureA2B_reuse k
  refine ⟨⟨seqCircuit_wellFormed _ _ _ h.1,
    seqCircuit_implements (wordInterp k) h.2.1 (addRefreshTwo_implements k),
    refresh_secure_a2b_isSNI h⟩,?_⟩
  rw [freshReuse,seqCircuit_size,(reuse_spec k).2.2.1,show (addRefreshTwo k).size = 2 by rfl]
  split <;> omega

private theorem seed_reuse (k : ℕ) :
    ((shiftSeed k).size < (freshReuse k).size ↔ 3 ≤ k ∧ k ≤ 9) ∧
    ((freshReuse k).size < (shiftSeed k).size ↔ k ≤ 1 ∨ 10 ≤ k) := by
  rw [(shiftSeed_cost k).1,(freshReuse_spec k).2]
  by_cases h : k ≤ 9
  · interval_cases k <;> decide
  have v := Reuse.gates_le k 1 ((k-1)/2) (by norm_num; omega)
  simp [Reuse.cost,show (k-1)/2 ≠ 0 by omega] at v
  rw [ite_eq_right (by omega)]
  omega

/-- Both strict directions for every pair of width-parametric A2B candidates. -/
theorem seed_widths (k : ℕ) :
    let s := (shiftSeed k).size
    let u := (freshReuse k).size
    let g := (goubinA2BOneRand k).size
    (s < u ↔ 3 ≤ k ∧ k ≤ 9) ∧ (u < s ↔ k ≤ 1 ∨ 10 ≤ k) ∧
    (s < g ↔ 2 ≤ k) ∧ (g < s ↔ k ≤ 1) ∧
    (u < g ↔ k ≤ 2 ∨ 8 ≤ k) ∧ (g < u ↔ False) := by
  refine ⟨(seed_reuse k).1,(seed_reuse k).2,?_⟩
  simp only [(shiftSeed_cost k).1,(freshReuse_spec k).2]
  have eq : (goubinA2BOneRand k).size = if k = 0 then 10 else 5*k+5 := by
    split
    next e => subst k; decide +kernel
    next => exact goubinA2BOneRand_size _ (by omega)
  simp only [eq]
  by_cases h : k ≤ 2
  · interval_cases k <;> decide
  obtain ⟨_,_,a,b,_⟩ := reuse_cutoffs false (k := k) (by omega)
  rw [goubinA2BOneRand_size _ (by omega)] at a b
  rw [ite_eq_right (by omega : ¬ k ≤ 1),ite_eq_right (by omega : k ≠ 0)]
  refine ⟨by omega,by omega,a.trans (by simp only [h,false_or]),iff_of_false ?_ id⟩
  apply not_lt.mpr
  by_cases t : 8 ≤ k
  · exact (a.mpr t).le
  exact (b.mpr (by omega)).le

/-- Fixed witnesses in increasing order of size at their respective widths.
Both seven-gate B2A programs tie at every width. -/
theorem fixed_seed_costs (k : ℕ) :
    (thirteen.size, strongThree.size, (shiftSeed 3).size, (freshReuse 3).size,
      (goubinA2BOneRand 3).size) = (13,15,16,20,20) ∧
    ((shiftSeed 4).size, twentyThree.size, (freshReuse 4).size,
      (goubinA2BOneRand 4).size) = (21,23,25,25) ∧
    (oneWordB2A k).size = (goubinB2AOneRand k).size ∧
    (goubinB2AOneRand k).size < (evenB2A k).size ∧
    ¬ IsSNIA2B thirteen ∧ IsSNIA2B strongThree := by
  simp only [(freshReuse_spec 3).2,(freshReuse_spec 4).2,thirteen_cost.1,strongThree_cost.1,
    (shiftSeed_cost 3).1,(shiftSeed_cost 4).1,twentyThree_cost.1,
    goubinA2BOneRand_size 3 (by decide),goubinA2BOneRand_size 4 (by decide),oneWordB2A_size,
    goubinB2AOneRand_size,evenB2A_size]
  exact ⟨by decide,by decide,trivial,by decide,fun h => thirteen_not_isSNI h.2.2,
    strongThree_isPINIA2B.1,strongThree_isPINIA2B.2.1,strongThree_isSNI⟩

/-- Upper gate endpoint for two shares from width three. -/
def seedUpper (strong : Bool) (k : ℕ) : ℕ :=
  if k = 3 then (if strong then 15 else 13)
  else if k ≤ 9 then 5*k+1 else Reuse.gates k+2

/-- Exact savings against the previous endpoints for both notions. -/
theorem seed_savings (strong : Bool) {k : ℕ} (hk : 3 ≤ k) :
    seedUpper strong k = min (shortUpper strong k) (shiftSeed k).size ∧
    ((shiftSeed k).size < shortUpper strong k ↔ 4 ≤ k ∧ k ≤ 9) ∧
    (shortUpper strong k < (shiftSeed k).size ↔ k = 3 ∨ 10 ≤ k) := by
  have h := seed_reuse k
  rw [(freshReuse_spec k).2,ite_eq_right (by omega),(shiftSeed_cost k).1] at h
  rw [(shiftSeed_cost k).1]
  by_cases e : k ≤ 4
  · interval_cases k <;> cases strong <;> decide
  simp only [shortUpper,seedUpper,ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 4)]
  split <;> omega

variable {k : ℕ}

/-- Gate counts of a two-share class. -/
def twoGates (P : A2BCircuit k → Prop) : Set ℕ := {g | ∃ c, P c ∧ c.size = g}

private theorem least_of_eq {P : A2BCircuit k → Prop} {g : ℕ}
    (h : minCost P (·.size) = g) : IsLeast (twoGates P) g := by
  have he : ∃ c, P c := by
    by_contra! hn
    exact ENat.natCast_ne_top g (h.symm.trans (minCost_eq_top_iff.mpr hn))
  obtain ⟨c,hc,e⟩ := exists_cost_eq_minCost (cost := fun c => c.size) he
  refine ⟨⟨c,hc,ENat.natCast_inj.mp (e.trans h)⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact ENat.natCast_le_natCast.mp (h.ge.trans (minCost_le hd))

private theorem seed_mem (hk : 3 ≤ k) :
    seedUpper false k ∈ twoGates (IsPINIA2B (k := k)) ∧
    seedUpper true k ∈ twoGates (IsSNIA2B (k := k)) := by
  by_cases h : k = 3
  · subst k
    exact ⟨⟨_,thirteen_isPINIA2B,thirteen_cost.1⟩,
      _,(fixed_seed_costs 3).2.2.2.2.2,strongThree_cost.1⟩
  simp only [seedUpper,ite_eq_right h]
  split
  · have t := shiftSeed_isPINIA2B k
    have e : (shiftSeed k).size = 5*k+1 := by rw [(shiftSeed_cost k).1]; omega
    exact ⟨⟨_,t,e⟩,shiftSeed k,⟨t.1,t.2.1,shiftSeed_isSNI k⟩,e⟩
  obtain ⟨t,e⟩ := freshReuse_spec k
  rw [ite_eq_right (by omega)] at e
  exact ⟨⟨freshReuse k,⟨t.1,t.2.1,t.2.2.isPINI_each_order 1⟩,e⟩,_,t,e⟩

/-- All eight unrestricted order-one costs. For larger widths the four gate
ranges give witness-to-minimum ratios at most the upper endpoint over five. -/
theorem seed_two_share_costs (k : ℕ) :
    (if k ≤ 2 then
      IsLeast (twoGates (IsPINIA2B (k := k))) (if k = 2 then 4 else 0) ∧
      IsLeast (twoGates (IsPINIB2A (k := k))) (if k = 2 then 4 else 0) ∧
      IsLeast (twoGates (IsSNIA2B (k := k))) (2*k) ∧
      IsLeast (twoGates (IsSNIB2A (k := k))) (2*k)
    else
      CostRange (twoGates (IsPINIA2B (k := k))) 5 (seedUpper false k) ∧
      CostRange (twoGates (IsPINIB2A (k := k))) 5 7 ∧
      CostRange (twoGates (IsSNIA2B (k := k))) 5 (seedUpper true k) ∧
      CostRange (twoGates (IsSNIB2A (k := k))) 5 7) ∧
    LeastWords (IsPINIA2B (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsPINIB2A (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIA2B (k := k)) (if 1 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIB2A (k := k)) (if 1 ≤ k then 1 else 0) := by
  refine ⟨?_,word_minima k⟩
  split
  next hk =>
    have h := (joined_two_share_costs k).1
    rw [ite_eq_left hk] at h
    refine ⟨least_of_eq ?_,least_of_eq ?_,least_of_eq h.2.2.1,least_of_eq h.2.2.2⟩
    · simpa [piniA2BGateComplexity] using h.1
    · simpa [piniB2AGateComplexity] using h.2.1
  next hk =>
    have h : 3 ≤ k := by omega
    obtain ⟨a,b⟩ := seed_mem h
    obtain ⟨c,hc,hs,e⟩ := (isLeast_size_isSNI_b2a_lowMasks h).1
    refine ⟨CostRange.of_mem a ?_,CostRange.of_mem
      ⟨c,⟨hs.1,hs.2.1,hs.2.2.isPINI_each_order 1⟩,e⟩ ?_,
      CostRange.of_mem b ?_,CostRange.of_mem ⟨c,hs,e⟩ ?_⟩
    all_goals rintro _ ⟨d,hd,rfl⟩
    · exact five_le_size_of_isPINI_a2b h d hd.1 hd.2.1 hd.2.2
    · exact five_le_size_of_isPINI_b2a h d hd.1 hd.2.1 hd.2.2
    · exact five_le_size_of_isPINI_a2b h d hd.1 hd.2.1 (hd.2.2.isPINI_each_order 1)
    · exact five_le_size_of_isPINI_b2a h d hd.1 hd.2.1 (hd.2.2.isPINI_each_order 1)

/-- Bounds under the low-three-bit projection and mask hypotheses. -/
theorem seed_classes (hk : 3 ≤ k) :
    (∀ c : A2BCircuit k, IsPINIA2B c ∨ IsPINIB2A c →
      (c.countOps outsideLow = 0 → 6 ≤ c.size) ∧ (LowMasks c → 7 ≤ c.size)) ∧
    IsLeast (twoGates (fun c : A2BCircuit k => LowMasks c ∧ IsPINIB2A c)) 7 ∧
    IsLeast (twoGates (fun c : A2BCircuit k => LowMasks c ∧ IsSNIB2A c)) 7 := by
  refine ⟨?_,?_,?_⟩
  · rintro c (hc|hc)
    · exact ⟨fun hb => six_le_size_of_basis_a2b hk hb hc,
        fun hm => seven_le_size_of_lowMasks_a2b hk hm hc⟩
    exact ⟨fun hb => six_le_size_of_basis_b2a hk hb hc,
      fun hm => seven_le_size_of_lowMasks_b2a hk hm hc⟩
  · simpa only [twoGates,and_assoc] using isLeast_size_isPINI_b2a_lowMasks hk
  · simpa only [twoGates,and_assoc] using isLeast_size_isSNI_b2a_lowMasks hk

/-- Requiring SNI costs at most two gates in either direction. -/
theorem seed_gap (k : ℕ) :
    piniA2BGateComplexity k ≤ sniA2BGateComplexity k ∧
    sniA2BGateComplexity k ≤ piniA2BGateComplexity k + 2 ∧
    piniB2AGateComplexity k ≤ sniB2AGateComplexity k ∧
    sniB2AGateComplexity k ≤ piniB2AGateComplexity k + 2 := by
  refine ⟨minCost_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.isPINI_each_order 1⟩),?_,
    minCost_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.isPINI_each_order 1⟩),?_⟩
  · obtain ⟨c,hc,e⟩ := exists_cost_eq_minCost (good := IsPINIA2B)
      (cost := fun c : A2BCircuit k => c.size) ⟨_,shiftSeed_isPINIA2B k⟩
    have v := sniA2B_le_refresh (c := c)
      ⟨hc.1,hc.2.1,hc.2.2.isNI.isProbingSecure (addEncoding_isPrivate 1 _)⟩
    rw [Nat.cast_add,e,Nat.cast_ofNat] at v
    exact v
  have h := (joined_two_share_costs k).1
  split at h
  next hk =>
    rw [h.2.1,h.2.2.2]
    interval_cases k <;> norm_num
  next =>
    calc
      _ ≤ 7 := h.2.2.2.2
      _ = 5 + (2 : ℕ∞) := by norm_num
      _ ≤ _ := add_le_add_left h.1.2.2.1 2

end Masking.PINIJoined
