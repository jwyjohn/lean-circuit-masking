/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.ParityFlow
public import Masking.Explore.PINILimits.LowBasis
public import Masking.Explore.PINILimits.Thirteen
public import Masking.Explore.PINILimits.ShiftSeed
public import Masking.Explore.PINIJoined.StrongGates

/-!
# A single count comparison for two-share SNI

For a correct 1-PINI conversion it suffices to compare the counts
of zero and one at the second output on the zero sharing. The parity
law supplies all other counts there. Correctness transfers counts
between output positions. PINI transfers them between inputs.
-/

@[expose] public section

namespace Masking.PINILimits

open TwoBits PINIConv PINIJoined

variable {k : ℕ} {R W : Type*} [Fintype R] [Nonempty R] [DecidableEq W]
  {G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W}

/-- At zero input, output one takes values zero and one equally often. -/
def BalancedAtZero (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) R W) :=
  count (fun r => G.output 0 r 0 1) 0 = count (fun r => G.output 0 r 0 1) 1

private def partner (d : Bool) (s z : BitVec k) := if d then s ^^^ z else s - z

omit [Nonempty R] in
private theorem counts {f g : R → BitVec k} {s : BitVec k} (d : Bool)
    (h : ∀ r, join d (f r) (g r) = s) (z : BitVec k) :
    count f z = count g (partner d s z) := by
  unfold count
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro r _
  rw [← h r]
  cases d
  · simp [partner,join,eq_sub_iff_add_eq,add_comm,eq_comm]
  · simp only [partner,join,ite_true]
    rw [BitVec.xor_comm (f r),BitVec.xor_assoc]
    constructor
    · intro e
      simp [e]
    · intro e
      have h := congrArg (fun w => g r ^^^ w) e
      simp only [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at h
      have := congrArg (fun w => f r ^^^ w) h
      simpa [← BitVec.xor_assoc] using this

omit [Nonempty R] [DecidableEq W] in
private theorem even (he : EvenInvariant fun r (j : Fin 1) => G.output 0 r 0 j.succ)
    (u v : BitVec k) (h : par u = par v) :
    count (fun r => G.output 0 r 0 1) u = count (fun r => G.output 0 r 0 1) v := by
  have lift (z : BitVec k) : count (fun r => G.output 0 r 0 1) z =
      count (fun r (j : Fin 1) => G.output 0 r 0 j.succ) (fun _ => z) := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro r _
    exact ⟨fun e => funext fun j => by rw [Subsingleton.elim j 0]; exact e,
      fun e => congrFun e 0⟩
  rw [lift,lift]
  exact he _ _ (fun _ => h)

private theorem origin (hk : 1 ≤ k) (d : Bool)
    (hc : ∀ x r, join d (G.output x r 0 0) (G.output x r 0 1) = join (!d) (x 0 0) (x 0 1))
    (hp : IsPINI G 1) (he : EvenInvariant fun r (j : Fin 1) => G.output 0 r 0 j.succ) :
    IsSNI G 1 ↔ BalancedAtZero G := by
  let f (x : Fin 1 → Fin 2 → BitVec k) (i : Fin 2) (r : R) := G.output x r 0 i
  have eq (i : Fin 2) (x y : Fin 1 → Fin 2 → BitVec k) (h : x 0 i = y 0 i) (z) :
      count (f x i) z = count (f y i) z := by
    apply (sameDist_iff_count_eq _ _).mp
    exact ((isPINI_one_iff_wire _).mp hp).2 i x y (by
      intro l j hj
      rw [Subsingleton.elim l 0,Finset.mem_singleton.mp hj]
      exact h)
  have transfer (x : Fin 1 → Fin 2 → BitVec k) (z) :
      count (f x 0) z = count (f x 1) (partner d (join (!d) (x 0 0) (x 0 1)) z) :=
    counts d (hc x) z
  constructor
  · intro hs
    let x : Fin 1 → Fin 2 → BitVec k := fun _ => ![0,1]
    have e := (sameDist_iff_count_eq (f x 1) (f 0 1)).mp
      (((isSNI_one_iff_wire _).mp hs).2 0 1 x 0 (by simp [AgreeOn])) 1
    have t := transfer x 0
    have u := transfer 0 0
    have hx : partner d (join (!d) (x 0 0) (x 0 1)) 0 = 1 := by
      cases d <;> simp [partner,join,x]
    have hz : partner d (join (!d) (0 : BitVec k) 0) 0 = 0 := by
      cases d <;> simp [partner,join]
    rw [hx] at t
    change count (f 0 0) 0 = count (f 0 1) (partner d (join (!d) 0 0) 0) at u
    rw [hz] at u
    exact u.symm.trans ((eq 0 0 x rfl 0).trans (t.trans e))
  intro hb
  have flat (z : BitVec k) : count (f 0 1) z = count (f 0 1) 0 := by
    cases h : par z
    · exact even (G := G) he _ _ (h.trans par_zero.symm)
    · exact (even (G := G) he z 1 (h.trans (Uses.par_one hk).symm)).trans hb.symm
  have first (x : Fin 1 → Fin 2 → BitVec k) (z) : count (f x 0) z = count (f 0 1) 0 := by
    let y : Fin 1 → Fin 2 → BitVec k := fun _ => ![x 0 0,0]
    rw [eq 0 x y rfl,transfer y,eq 1 y 0 rfl]
    exact flat _
  have all (i : Fin 2) (x : Fin 1 → Fin 2 → BitVec k) (z) :
      count (f x i) z = count (f 0 1) 0 := by
    fin_cases i
    · exact first x z
    · have hc' (r) : join d (f x 1 r) (f x 0 r) = join (!d) (x 0 0) (x 0 1) := by
        rw [← hc x r]
        cases d
        · exact add_comm _ _
        · exact BitVec.xor_comm _ _
      exact (counts d hc' z).trans (first x _)
  apply isSNI_one_of_wire
  · intro w
    obtain ⟨S,hS,hw⟩ := ((isPINI_one_iff_wire _).mp hp).1 w
    exact ⟨fun _ => S,fun _ => hS,hw⟩
  · intro l i x x' _
    rw [Subsingleton.elim l 0]
    exact (sameDist_iff_count_eq _ _).mpr fun z => (all i x z).trans (all i x' z).symm

/-- At positive width one count comparison characterizes SNI for a 1-PINI A2B. -/
theorem isSNI_one_iff_balanced_a2b (hk : 1 ≤ k)
    (hc : Implements G (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s)
    (hp : IsPINI G 1) : IsSNI G 1 ↔ BalancedAtZero G := by
  refine origin hk true ?_ hp (evenInvariant_outputs_a2b hc hp 0)
  intro x r
  have h := hc x r 0
  simp only [xorEncoding,addEncoding,xorSum_two,Fin.sum_univ_two] at h
  exact h

/-- At positive width one count comparison characterizes SNI for a 1-PINI B2A. -/
theorem isSNI_one_iff_balanced_b2a (hk : 1 ≤ k)
    (hc : Implements G (xorEncoding 2 k) (addEncoding 2 (BitVec k)) fun s => s)
    (hp : IsPINI G 1) : IsSNI G 1 ↔ BalancedAtZero G := by
  refine origin hk false ?_ hp (evenInvariant_outputs_b2a hc hp 0)
  intro x r
  have h := hc x r 0
  simp only [xorEncoding,addEncoding,xorSum_two,Fin.sum_univ_two] at h
  exact h

omit [DecidableEq W] in
/-- Assume positive width and equal counts within each parity class at zero input.
With exactly 2^k tapes, balance is equivalent to reaching both zero and one
at the second output on zero input. -/
theorem balanced_iff_reaches (hk : 1 ≤ k) (hr : Fintype.card R = 2^k)
    (he : EvenInvariant fun r (j : Fin 1) => G.output 0 r 0 j.succ) :
    BalancedAtZero G ↔ (∃ r, G.output 0 r 0 1 = 0) ∧ (∃ r, G.output 0 r 0 1 = 1) := by
  let f := fun r => G.output 0 r 0 1
  have reach (z : BitVec k) : (∃ r, f r = z) ↔ count f z ≠ 0 := by
    rw [Ne,count_eq_zero_iff]
    simp
  have cases' (z : BitVec k) : count f z = count f 0 ∨ count f z = count f 1 := by
    cases h : par z
    · exact .inl (even (G := G) he _ _ (h.trans par_zero.symm))
    · exact .inr (even (G := G) he _ _ (h.trans (Uses.par_one hk).symm))
  change count f 0 = count f 1 ↔ (∃ r, f r = 0) ∧ (∃ r, f r = 1)
  rw [reach,reach]
  constructor
  · intro hb
    obtain ⟨r⟩ := ‹Nonempty R›
    have hz := (reach _).mp ⟨r,rfl⟩
    have := cases' (f r)
    omega
  · rintro ⟨h₀,h₁⟩
    have surj : Function.Surjective f := fun z => (reach z).mpr (by have := cases' z; omega)
    have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨surj,hr.trans (card_word k).symm⟩
    have u := isUniform_of_bijective bij
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos ((u 0).trans (u 1).symm)

/-- At all widths from three, the 1-SNI and 1-PINI B2A gate minima
in the class with both projected masks coincide at seven. -/
theorem isLeast_size_isSNI_b2a_lowMasks (hk : 3 ≤ k) :
    IsLeast {m : ℕ | ∃ c : A2BCircuit k, LowMasks c ∧ IsSNIB2A c ∧ c.size = m} 7 := by
  have h : IsSNIB2A (goubinB2AOneRand k) :=
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinB2AOneRand_buildOk k),
      goubinB2AOneRand_implements k,goubinB2AOneRand_isSNI k⟩
  refine ⟨⟨_,(goubinB2AOneRand_xorMasks k).low hk h.1,h,goubinB2AOneRand_size k⟩,?_⟩
  rintro _ ⟨c,hm,hc,rfl⟩
  exact seven_le_size_of_lowMasks_b2a hk hm ⟨hc.1,hc.2.1,hc.2.2.isPINI_each_order 1⟩

/-- The improved three-bit SNI endpoint uses only one word. -/
theorem sniA2BGateComplexity_three_le : sniA2BGateComplexity 3 ≤ 15 := by
  have h : IsSNIA2B strongThree :=
    ⟨strongThree_isPINIA2B.1,strongThree_isPINIA2B.2.1,strongThree_isSNI⟩
  have he := minCost_le (cost := fun c : A2BCircuit 3 => c.size) h
  rw [strongThree_cost.1] at he
  exact he

/-- The shifted seed supplies the four-bit SNI endpoint with a single word. -/
theorem sniA2BGateComplexity_four_le : sniA2BGateComplexity 4 ≤ 21 := by
  have h : IsSNIA2B (shiftSeed 4) :=
    ⟨(shiftSeed_isPINIA2B 4).1,shiftSeed_implements 4,shiftSeed_isSNI 4⟩
  have he := minCost_le (cost := fun c : A2BCircuit 4 => c.size) h
  rw [(shiftSeed_cost 4).1] at he
  exact he

end Masking.PINILimits
