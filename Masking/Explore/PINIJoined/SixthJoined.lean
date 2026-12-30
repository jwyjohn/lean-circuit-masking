/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.SixthBounds
public import Masking.Explore.PINILimits.StrongThirteen
public import Masking.Explore.PINIJoined.DecodePaths
public import Masking.Explore.PINIJoined.ManyComparisons
public import Masking.Explore.PINIModQ.BlockBounds
public import Masking.Explore.PINIModQ.Order
public import Masking.Explore.PINIModQ.Small

/-!
# Joined statements of the sixth pass

This module records the new endpoint supplied by the strong three-bit
conversion and exposes the carry-save and modular path certificates.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv PINILimits PINIModQ PINIMixed PINIMixed.Pipeline Prefix

variable {k : ℕ}

/-- The best A2B upper endpoint supplied by the current two-share tree. -/
def joinedSeedUpper (strong : Bool) (k : ℕ) : ℕ :=
  if k = 3 then 13 else seedUpper strong k

private theorem joined_seed_mem (k : ℕ) (hk : 3 ≤ k) :
    joinedSeedUpper false k ∈ twoGates (IsPINIA2B (k := k)) ∧
    joinedSeedUpper true k ∈ twoGates (IsSNIA2B (k := k)) := by
  by_cases h3 : k = 3
  · subst k
    exact ⟨⟨_,thirteen_isPINIA2B,thirteen_cost.1⟩,
      ⟨_,strongThirteen_isSNIA2B,strongThirteen_cost.1⟩⟩
  by_cases h9 : k ≤ 9
  · have hs := shiftSeed_isPINIA2B k
    have he : (shiftSeed k).size = 5*k+1 := by
      rw [(shiftSeed_cost k).1]
      omega
    have eu : joinedSeedUpper false k = (shiftSeed k).size := by
      simp [joinedSeedUpper,h3,h9,seedUpper,he]
    have ev : joinedSeedUpper true k = (shiftSeed k).size := by
      simp [joinedSeedUpper,h3,h9,seedUpper,he]
    exact ⟨⟨_,hs,eu.symm⟩,
      ⟨_,⟨hs.1,hs.2.1,shiftSeed_isSNI k⟩,ev.symm⟩⟩
  have hr := freshReuse_spec k
  have eu : joinedSeedUpper false k = (freshReuse k).size := by
    simp [joinedSeedUpper,h3,h9,seedUpper,hr.2,show ¬ k ≤ 1 by omega]
  have ev : joinedSeedUpper true k = (freshReuse k).size := by
    simp [joinedSeedUpper,h3,h9,seedUpper,hr.2,show ¬ k ≤ 1 by omega]
  exact ⟨⟨_,⟨hr.1.1,hr.1.2.1,hr.1.2.2.isPINI_each_order 1⟩,eu.symm⟩,
    ⟨_,hr.1,ev.symm⟩⟩

/-- The eight two-share order-one gate and word bounds after adding the
thirteen-gate SNI witness. Exact values are stated by `IsLeast`, and the
remaining values are closed intervals with an attainable upper endpoint. -/
theorem joined_two_share_costs_sixth (k : ℕ) :
    (if k ≤ 2 then
      IsLeast (twoGates (IsPINIA2B (k := k))) (if k = 2 then 4 else 0) ∧
      IsLeast (twoGates (IsPINIB2A (k := k))) (if k = 2 then 4 else 0) ∧
      IsLeast (twoGates (IsSNIA2B (k := k))) (2*k) ∧
      IsLeast (twoGates (IsSNIB2A (k := k))) (2*k)
    else
      CostRange (twoGates (IsPINIA2B (k := k))) 5 (joinedSeedUpper false k) ∧
      CostRange (twoGates (IsPINIB2A (k := k))) 5 7 ∧
      CostRange (twoGates (IsSNIA2B (k := k))) 5 (joinedSeedUpper true k) ∧
      CostRange (twoGates (IsSNIB2A (k := k))) 5 7) ∧
    LeastWords (IsPINIA2B (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsPINIB2A (k := k)) (if 2 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIA2B (k := k)) (if 1 ≤ k then 1 else 0) ∧
    LeastWords (IsSNIB2A (k := k)) (if 1 ≤ k then 1 else 0) := by
  refine ⟨?_,word_minima k⟩
  split
  · have h := (seed_two_share_costs k).1
    rw [ite_eq_left ‹k ≤ 2›] at h
    exact h
  have hk : 3 ≤ k := by omega
  obtain ⟨a,b⟩ := joined_seed_mem k hk
  obtain ⟨c,hc,hs,e⟩ := (isLeast_size_isSNI_b2a_lowMasks hk).1
  refine ⟨CostRange.of_mem a ?_,CostRange.of_mem
      ⟨c,⟨hs.1,hs.2.1,hs.2.2.isPINI_each_order 1⟩,e⟩ ?_,
    CostRange.of_mem b ?_,CostRange.of_mem ⟨c,hs,e⟩ ?_⟩
  · rintro _ ⟨d,hd,rfl⟩
    exact five_le_size_of_isPINI_a2b hk d hd.1 hd.2.1 hd.2.2
  · rintro _ ⟨d,hd,rfl⟩
    exact five_le_size_of_isPINI_b2a hk d hd.1 hd.2.1 hd.2.2
  · rintro _ ⟨d,hd,rfl⟩
    exact five_le_size_of_isPINI_a2b hk d hd.1 hd.2.1 (hd.2.2.isPINI_each_order 1)
  · rintro _ ⟨d,hd,rfl⟩
    exact five_le_size_of_isPINI_b2a hk d hd.1 hd.2.1 (hd.2.2.isPINI_each_order 1)

/-- Ratios of the four positive-width two-share intervals. -/
theorem joined_two_share_ratios (k : ℕ) (hk : 3 ≤ k) :
    (∃ a, IsLeast (twoGates (IsPINIA2B (k := k))) a ∧
      1 ≤ (joinedSeedUpper false k : ℚ) / a ∧
      (joinedSeedUpper false k : ℚ) / a ≤ (joinedSeedUpper false k : ℚ) / 5) ∧
    (∃ a, IsLeast (twoGates (IsPINIB2A (k := k))) a ∧
      1 ≤ (7 : ℚ) / a ∧ (7 : ℚ) / a ≤ (7 : ℚ) / 5) ∧
    (∃ a, IsLeast (twoGates (IsSNIA2B (k := k))) a ∧
      1 ≤ (joinedSeedUpper true k : ℚ) / a ∧
      (joinedSeedUpper true k : ℚ) / a ≤ (joinedSeedUpper true k : ℚ) / 5) ∧
    (∃ a, IsLeast (twoGates (IsSNIB2A (k := k))) a ∧
      1 ≤ (7 : ℚ) / a ∧ (7 : ℚ) / a ≤ (7 : ℚ) / 5) := by
  have h := (joined_two_share_costs_sixth k).1
  rw [ite_eq_right (by omega)] at h
  exact ⟨CostRange.ratio h.1 (by norm_num),CostRange.ratio h.2.1 (by norm_num),
    CostRange.ratio h.2.2.1 (by norm_num),CostRange.ratio h.2.2.2 (by norm_num)⟩

/-- The shifted seed and the refreshed shared-product circuit have exact
pairwise width sets, and the new three-bit SNI witness fixes the width-three
SNI endpoint. -/
theorem joined_seed_comparisons (k : ℕ) :
    ((shiftSeed k).size < (freshReuse k).size ↔ 3 ≤ k ∧ k ≤ 9) ∧
    ((freshReuse k).size < (shiftSeed k).size ↔ k ≤ 1 ∨ 10 ≤ k) ∧
    ((shiftSeed k).size < (goubinA2BOneRand k).size ↔ 2 ≤ k) ∧
    ((freshReuse k).size < (goubinA2BOneRand k).size ↔ k ≤ 2 ∨ 8 ≤ k) ∧
    joinedSeedUpper true 3 = strongThirteen.size ∧
    joinedSeedUpper false 3 = thirteen.size := by
  have h := seed_widths k
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,?_,?_⟩
  · simp [joinedSeedUpper,strongThirteen_cost]
  · simp [joinedSeedUpper,thirteen_cost]

/-- The SNI and PINI gate minima coincide at widths zero and two. At width
one SNI costs two extra gates. At widths at least three both minima have the
same proved lower endpoint, and the tree leaves their exact gap open. -/
theorem joined_two_share_gap (k : ℕ) (hk : 3 ≤ k) :
    5 ≤ piniA2BGateComplexity k ∧ 5 ≤ sniA2BGateComplexity k ∧
    5 ≤ piniB2AGateComplexity k ∧ 5 ≤ sniB2AGateComplexity k ∧
    piniA2BGateComplexity k ≤ sniA2BGateComplexity k ∧
    piniB2AGateComplexity k ≤ sniB2AGateComplexity k ∧
    sniA2BGateComplexity k ≤ piniA2BGateComplexity k + 2 ∧
    sniB2AGateComplexity k ≤ piniB2AGateComplexity k + 2 := by
  have hs := sni_gate_intervals hk
  exact ⟨five_le_piniA2BGateComplexity hk,hs.1,
    five_le_piniB2AGateComplexity hk,hs.2.2.1,
    (seed_gap k).1,(seed_gap k).2.2.1,(seed_gap k).2.1,(seed_gap k).2.2.2⟩

/-- Full-order gate intervals with all current tree witnesses. -/
theorem joined_full_gate_intervals (n k : ℕ) (hk : 2 ≤ k) :
    CostRange (gateCosts false n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (n+(n-n/k)) (treeGatesA n k) ∧
    CostRange (gateCosts false n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (n+(n-n/k)) (treeGatesB n k) ∧
    CostRange (gateCosts true n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (2*n) (strongA2BUpper (n+1) k) ∧
    CostRange (gateCosts true n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (2*n) (PINILimits.b2aUpper (n+1) k) :=
  tree_gates n hk

/-- Full-order PINI and SNI tape intervals include the carry-save and pair
witnesses. -/
theorem joined_full_tape_intervals (n k : ℕ) :
    WordInterval n k (wordCosts n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (treeWordsA n k) ∧
    WordInterval n k (wordCosts n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (treeWordsB n k) :=
  tree_tapes n k

/-- Full-order SNI tape intervals use the lower bound for robustly refreshed
returns and the current strong tree witnesses. -/
theorem joined_full_sni_tape_intervals (n k : ℕ) :
    CostRange (strongWords n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k))
      (strongLower n k) (strongWordsA n k) ∧
    CostRange (strongWords n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)))
      (strongLower n k) (strongWordsB n k) :=
  strong_tree_tapes n k

/-- Every ordered pair of named trees has an exact gate and tape comparison.
The threshold predicates reduce to `wins` after unfolding `RoundCost`. -/
theorem joined_tree_comparisons (i j : TreeKind) (n k : ℕ) :
    ((i.circuit n k).size < (j.circuit n k).size ↔
      (i.gates n).cheaper (j.gates n) k) ∧
    ((i.circuit n k).randCount < (j.circuit n k).randCount ↔
      (i.words n).cheaper (j.words n) k) :=
  tree_widths i j n k

/-- Every ordered pair of registered conversion paths has exact resource and
serial-depth comparisons. -/
theorem joined_registered_comparisons (i j u v : RegTree) (n k m : ℕ) :
    let c := i.path j n k m
    let d := u.path v n k m
    (c.size < d.size ↔ RegTree.beats i j u v n k m Budget.gates) ∧
    (c.regCount < d.regCount ↔ RegTree.beats i j u v n k m Budget.regs) ∧
    (c.randCount < d.randCount ↔ RegTree.beats i j u v n k m Budget.words) ∧
    (c.depth regCost < d.depth regCost ↔
      (RegTree.serial i j n).cheaper (RegTree.serial u v n) k) :=
  compiled_comparisons i j u v n k m

/-- Register-count and register-depth intervals use the lower bounds from the
robust PINI model and the best named circuits in each direction. -/
theorem joined_register_intervals (n k t : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (ht : 1 ≤ t) :
    let a := regCosts n k t (addEncoding n (BitVec k)) (xorEncoding n k)
    let b := regCosts n k t (xorEncoding n k) (addEncoding n (BitVec k))
    CostRange (a (·.regCount)) n (bestRegsA n k) ∧
    CostRange (b (·.regCount)) n (bestRegsB n k) ∧
    CostRange (a (·.depth regCost)) 1 (bestDepthA n k) ∧
    CostRange (b (·.depth regCost)) 1 (bestDepthB n k) :=
  register_ranges hn hk ht

/-- The ordinary and registered decryption paths have exact budgets and PINI
certificates. -/
theorem joined_decode_budgets (n k q m : ℕ) :
    let c := decodeSum n k q m
    c.WellFormed ∧ c.Complete ∧ c.size = m*(n*8)+(decodeQ n k q).size ∧
    c.randCount = recA2BQRand n k + (6*ksRounds k-1)*(n*(n-1)/2) ∧
    (∀ t, IsPINI (c.toGadget (wordInterp k)) t) ∧
    CompiledMany (registeredDecodeSum n k q m)
      ⟨m*(n*8)+(intervalQGates n k + (2*addGates n k + 8*n)),
       intervalQRegs n k + 2*addRegs n k,intervalQWords n k + 2*addWords n k,
       if n = 0 then 0 else Nat.clog 2 n * RegSum.depth k + addDepth k⟩ :=
  decode_budgets n k q m

/-- The registered modular path has robust PINI at every order on its actual
glitch extension. -/
theorem joined_registered_decode_isRobustPINI (n k q m t : ℕ) :
    IsRobustPINI ((registeredDecodeSum n k q m).toGadget
      (regInterp (wordInterp k))) (registeredDecodeSum n k q m).glitchExt t := by
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := (decode_budgets n k q m).2.2.2.2.2
  exact h t

/-- Erasing the registered modular path gives ordinary PINI at every order. -/
theorem joined_erased_decode_isPINI (n k q m t : ℕ) :
    IsPINI ((eraseRegisters (registeredDecodeSum n k q m)).toGadget
      (wordInterp k)) t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := (decode_budgets n k q m).2.2.2.2.2
  exact h.2 t

/-- The modular paths are correct on the exact spare-bit domain. -/
theorem joined_decode_correct (n k q m : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k) :
    DecodesSum q ((decodeSum n k q m).toGadget (wordInterp k)) ∧
    DecodesSum q ((registeredDecodeSum n k q m).toGadget
      (regInterp (wordInterp k))) :=
  decode_sums n k q m hq hk

/-- The correctness domain of either modular path is exactly the scalar
decoder domain. -/
theorem joined_decode_domain (n k q m : ℕ) :
    (DecodesSum q ((decodeSum n k q m).toGadget (wordInterp k)) ↔
      DecodeDomain n k q m) ∧
    (DecodesSum q ((registeredDecodeSum n k q m).toGadget
      (regInterp (wordInterp k))) ↔ DecodeDomain n k q m) :=
  decode_domain_iff n k q m

/-- The modular conversion endpoint combines the block lower bound with the
balanced conversion upper endpoint. -/
theorem joined_modulus_word_interval (n k q : ℕ) (hq : 2 < q)
    (hk : 2*q ≤ 2^k) :
    ∃ w, IsLeast (wordCostsQ n k q n) w ∧ blockBits q * n ≤ k * w ∧
      w ≤ (recA2BQ (n+1) k q).randCount :=
  a2bQ_word_interval n k q hq hk

/-- For two shares the small modular conversion attains the least random-word
count in the residue conversion class. -/
theorem joined_modulus_two_minimum (k q t : ℕ) (hq : 0 < q)
    (hk : q ≤ 2^k) (ht : 1 ≤ t) :
    IsLeast (wordCostsQ 1 k q t) (smallA2BQ k q).randCount :=
  smallA2BQ_minimum k q t hq hk ht

end Masking.PINIJoined
