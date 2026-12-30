/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Connected

/-!
# Full-order gate bounds for arbitrary word circuits

A Cartesian product in the support of the output tail forces both
a large live tape and a common component. At the full order PINI
supplies a parity class at every position. SNI supplies all words.
-/

@[expose] public section

namespace Masking.PINILimits

open MixedPINI

variable {n k : ℕ} (c : UnaryCircuit n k)
  {I O : Encoding (n+1) (BitVec k)}

namespace PortCount

private theorem product (A : Fin n → Finset (BitVec k)) (d : ℕ) (hd : 1 ≤ d)
    (ha : ∀ i, (A i).card = 2^d) (hz : ∀ i, y c 0 i.succ ∈ A i)
    (hs : ∀ u : Fin n → BitVec k, (∀ i, u i ∈ A i) → ∃ t, ∀ i, y c t i.succ = u i) :
    Varies c ∧ d*n ≤ k*(live c).card := by
  constructor
  · intro j
    have h : 1 < (A j).card := by
      rw [ha]
      exact Nat.one_lt_pow (by omega) (by decide)
    obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp h
    obtain ⟨z,hz',ne⟩ : ∃ z ∈ A j, z ≠ y c 0 j.succ := by
      by_cases he : v = y c 0 j.succ
      · exact ⟨u,hu,he ▸ hne⟩
      exact ⟨v,hv,he⟩
    obtain ⟨t,ht⟩ := hs (Function.update (fun i => y c 0 i.succ) j z) (by
      intro i
      by_cases h : i = j
      · subst i
        rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        exact hz i)
    refine ⟨t,?_,fun i hi => ?_⟩
    · rwa [ht,Function.update_self]
    · rw [ht,Function.update_of_ne hi]
  · let lift (s : ↥(live c) → BitVec k) (i : Fin c.randCount) :=
      if hi : i ∈ live c then s ⟨i,hi⟩ else 0
    let f (s : ↥(live c) → BitVec k) (i : Fin n) := y c (lift s) i.succ
    have sub : Fintype.piFinset A ⊆ Finset.univ.image f := by
      intro u hu
      obtain ⟨t,ht⟩ := hs u (Fintype.mem_piFinset.mp hu)
      let s (i : ↥(live c)) := t i
      have e : y c (lift s) = y c t := agree c _ _ _ (fun i hi => dite_eq_left hi)
      refine Finset.mem_image.mpr ⟨s,Finset.mem_univ _,funext fun i => ?_⟩
      exact (congrFun e i.succ).trans (ht i)
    have le := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Fintype.card_piFinset,Finset.card_univ,Fintype.card_fun,card_word,Fintype.card_coe] at le
    simpa only [ha,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,
      Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using le

/-- At zero input one whole parity class of tail vectors is attainable. -/
theorem parity (hk : 2 ≤ k) (he : EvenInvariant fun t (i : Fin n) => y c t i.succ) :
    Varies c ∧ n - n/k ≤ (live c).card := by
  let A (i : Fin n) := Finset.univ.filter fun v : BitVec k => par v = par (y c 0 i.succ)
  have h := product c A (k-1) (by omega) (fun i => card_filter_par (by omega) _)
    (fun i => by simp [A]) (by
      intro u hu
      let f (t : Fin c.randCount → BitVec k) (i : Fin n) := y c t i.succ
      have hc : count f u = count f (f 0) := he _ _ (fun i => (Finset.mem_filter.mp (hu i)).2)
      by_contra! hn
      have z := (count_eq_zero_iff f u).mpr (fun t h => by
        obtain ⟨i,hi⟩ := hn t
        exact hi (congrFun h i))
      exact (count_eq_zero_iff f (f 0)).mp (hc.symm.trans z) 0 rfl)
  exact ⟨h.1,(word_rounding (by omega) n _).mp h.2⟩

/-- A correct full-order SNI identity conversion needs n live words at positive
width when the input decoder is onto and the output decoder fixes a missing share.
The security and correctness hypotheses are part of the statement. -/
theorem uniform (hk : 1 ≤ k) (hi : I.IsSurjective) (ho : FixesShare O)
    (hc : Implements (c.toGadget (wordInterp k)) I O fun s => s)
    (hs : IsSNI (c.toGadget (wordInterp k)) n) :
    Varies c ∧ n ≤ (live c).card := by
  have h := product c (fun _ => Finset.univ) k hk
    (fun _ => by rw [Finset.card_univ,card_word]) (fun _ => Finset.mem_univ _) (by
      intro u _
      let v (i : {i : Fin (n+1) // i ≠ 0}) := Fin.cases (motive := fun _ => BitVec k) 0 u i.val
      have hu := isUniform_outputs_of_isSNI hc ho hi (l := 0)
        (fun x => ⟨fun _ => x,rfl⟩) hs 0 0 v
      let f := fun t (i : {i : Fin (n+1) // i ≠ 0}) => y c t i.val
      have hpos : count f v ≠ 0 := by
        intro z
        have e := hu
        change count f v * _ = _ at e
        rw [z,zero_mul] at e
        exact (Fintype.card_pos.ne' e.symm)
      obtain ⟨t,ht⟩ := not_forall.mp (mt (count_eq_zero_iff _ _).mpr hpos)
      refine ⟨t,fun i => ?_⟩
      simpa [f,v] using congrFun (not_not.mp ht) ⟨i.succ,i.succ_ne_zero⟩)
  exact ⟨h.1,Nat.le_of_mul_le_mul_left h.2 hk⟩

/-- For a well-formed correct identity conversion at positive width, assume
a surjective input encoding and both decoders fixing a missing share.
Full-order SNI needs two binary gates per share after the first. -/
theorem strong (hk : 1 ≤ k) (hi : I.IsSurjective) (fi : FixesShare I) (fo : FixesShare O)
    (hw : c.WellFormed) (hc : Implements (c.toGadget (wordInterp k)) I O fun s => s)
    (hs : IsSNI (c.toGadget (wordInterp k)) n) :
    2*n ≤ c.countOps binary := by
  obtain ⟨hv,le⟩ := uniform c hk hi fo hc hs
  have := connected c hk fi fo hw hc hv
  omega

end PortCount

open PortCount

/-- A well-formed correct full-order PINI A2B at width at least two
needs at least n + (n - n/k) binary gates. -/
theorem binary_le_of_isPINI_a2b (hk : 2 ≤ k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (n+1) (BitVec k))
      (xorEncoding (n+1) k) fun s => s) (hs : IsPINI (c.toGadget (wordInterp k)) n) :
    n + (n - n/k) ≤ c.countOps binary := by
  obtain ⟨hv,le⟩ := parity c hk (evenInvariant_outputs_a2b hc hs 0)
  exact (Nat.add_le_add_left le n).trans
    (connected c (by omega) (addEncoding_fixesShare _ (BitVec k))
      (xorEncoding_fixesShare _ _) hw hc hv)

/-- A well-formed correct full-order PINI B2A at width at least two
needs at least n + (n - n/k) binary gates. -/
theorem binary_le_of_isPINI_b2a (hk : 2 ≤ k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding (n+1) k)
      (addEncoding (n+1) (BitVec k)) fun s => s) (hs : IsPINI (c.toGadget (wordInterp k)) n) :
    n + (n - n/k) ≤ c.countOps binary := by
  obtain ⟨hv,le⟩ := parity c hk (evenInvariant_outputs_b2a hc hs 0)
  exact (Nat.add_le_add_left le n).trans
    (connected c (by omega) (xorEncoding_fixesShare _ _)
      (addEncoding_fixesShare _ (BitVec k)) hw hc hv)

/-- Full-order PINI gate bound for a correct A2B at width at least two. -/
theorem le_size_of_isPINI_a2b (hk : 2 ≤ k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (n+1) (BitVec k))
      (xorEncoding (n+1) k) fun s => s) (hs : IsPINI (c.toGadget (wordInterp k)) n) :
    n + (n - n/k) ≤ c.size :=
  (binary_le_of_isPINI_a2b c hk hw hc hs).trans (c.countOps_le_size _)

/-- Full-order PINI gate bound for a correct B2A at width at least two. -/
theorem le_size_of_isPINI_b2a (hk : 2 ≤ k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding (n+1) k)
      (addEncoding (n+1) (BitVec k)) fun s => s) (hs : IsPINI (c.toGadget (wordInterp k)) n) :
    n + (n - n/k) ≤ c.size :=
  (binary_le_of_isPINI_b2a c hk hw hc hs).trans (c.countOps_le_size _)

/-- Full-order SNI gate lower bound for A2B at every positive width. -/
theorem le_size_of_isSNI_a2b (hk : 1 ≤ k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (n+1) (BitVec k))
      (xorEncoding (n+1) k) fun s => s) (hs : IsSNI (c.toGadget (wordInterp k)) n) :
    2*n ≤ c.size :=
  (strong c hk (addEncoding_isSurjective _ (BitVec k)) (addEncoding_fixesShare _ _)
    (xorEncoding_fixesShare _ _) hw hc hs).trans (c.countOps_le_size _)

/-- Full-order SNI gate lower bound for B2A at every positive width. -/
theorem le_size_of_isSNI_b2a (hk : 1 ≤ k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding (n+1) k)
      (addEncoding (n+1) (BitVec k)) fun s => s) (hs : IsSNI (c.toGadget (wordInterp k)) n) :
    2*n ≤ c.size :=
  (strong c hk (xorEncoding_isSurjective _ _) (xorEncoding_fixesShare _ _)
    (addEncoding_fixesShare _ (BitVec k)) hw hc hs).trans (c.countOps_le_size _)

end Masking.PINILimits
