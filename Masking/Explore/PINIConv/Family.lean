/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectPrice
public import Masking.Explore.PINIConv.WordSaving

/-!
# Eligibility and prices of the conversion families

A family certificate records the contract of every member and both
resource minima. The gate and tape witnesses can be different circuits.
-/

@[expose] public section

namespace Masking.PINIConv.Price

open PINIMixed PINIJoined

variable {n k g w t : ℕ} {F : Rec.Circuit n k → Prop} {D : Conv n k → Prop}

/-- Every candidate is a conversion in the given direction. The order applies to SNI. -/
structure Family (F : Rec.Circuit n k → Prop) (D : Conv n k → Prop) (t g w : ℕ) : Prop where
  /-- Every member has the declared ports, function, costs and PINI at all orders. -/
  valid : ∀ {c}, F c → Conv.Valid c D c.size c.randCount
  /-- Every member admits a strong simulator up to the stated order. -/
  strong : ∀ {c}, F c → IsSNI (c.toGadget (wordInterp k)) t
  /-- The two costs are least among the members. -/
  minima : Minima F g w

/-- The witnesses carry all the obligations for use in a composition. -/
theorem Family.witnesses (h : Family F D t g w) :
    (∃ c, F c ∧ Conv.Valid c D g c.randCount ∧ IsSNI (c.toGadget (wordInterp k)) t) ∧
    (∃ c, F c ∧ Conv.Valid c D c.size w ∧ IsSNI (c.toGadget (wordInterp k)) t) := by
  constructor
  · obtain ⟨c,hc,e⟩ := h.minima.1.1
    exact ⟨c,hc,e ▸ h.valid hc,h.strong hc⟩
  obtain ⟨c,hc,e⟩ := h.minima.2.1
  exact ⟨c,hc,e ▸ h.valid hc,h.strong hc⟩

/-- Five conversions satisfy full SNI and attain the two strong prices. -/
theorem strong_family (n k : ℕ) :
    Family (Strong (n := n) (k := k)) Conv.IsA2B (n-1)
      (min (cgvA2B n k).size (strongSparseA2B n k).size)
      (min (cgvA2B n k).randCount (strongSparseA2B n k).randCount) := by
  refine ⟨?_, ?_, sni_minima n k⟩
  · rintro c (h | rfl | rfl)
    · exact h.valid
    · exact ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (cgvA2B_buildOk n k),
        MaskedCircuit.complete_build _ _ _ _ _ _, cgvA2B_implements n k,
        cgvA2B_isPINI n k,rfl,rfl⟩
    exact ⟨(strongSparseA2B_interfaces n k).1, (strongSparseA2B_interfaces n k).2,
      strongSparseA2B_implements n k, strongSparseA2B_isPINI n k,rfl,rfl⟩
  rintro c ((rfl | rfl | rfl) | rfl | rfl)
  · exact xorRecA2B_isSNI n k
  · exact recA2B_isSNI n k
  · exact ksCgvA2B_isSNI n k
  · exact cgvA2B_isSNI n k
  exact strongSparseA2B_isSNI n k

/-- Seven A2B candidates have PINI at every order and SNI up to the first order. -/
theorem directA_family (n k : ℕ) :
    Family (DirectA (n := n) (k := k)) Conv.IsA2B (min 1 (n-1))
      (min (cgvA2B n k).size (sparseRecA2B n k).size)
      (min (cgvA2B n k).randCount (sparseRecA2B n k).randCount) := by
  refine ⟨?_, ?_, pini_minima n k⟩
  · rintro c (h | rfl | rfl)
    · exact (strong_family n k).valid h
    · exact ⟨piniRecA2B_wellFormed n k, piniRecA2B_complete n k, piniRecA2B_implements n k,
        piniRecA2B_isPINI n k,rfl,rfl⟩
    exact ⟨(sparseRecA2B_interfaces n k).1, (sparseRecA2B_interfaces n k).2,
      sparseRecA2B_implements n k, sparseRecA2B_isPINI n k,rfl,rfl⟩
  intro c hc
  by_cases hn : 2 ≤ n
  · rw [min_eq_left (by omega : 1 ≤ n-1)]
    rcases hc with h | rfl | rfl
    · exact ((strong_family n k).strong h).mono (by omega)
    · exact piniRecA2B_isSNI_one n k hn
    exact sparseRecA2B_isSNI_one n k hn
  rw [show min 1 (n-1) = 0 by omega]
  exact isSNI_zero _

/-- Six B2A candidates satisfy full SNI and attain the gate and tape prices. -/
theorem directB_family (n k : ℕ) :
    Family (DirectB (n := n) (k := k)) Conv.IsB2A (n-1)
      (min (min (bczGates n) (coronGates n) + 1) (piniRecB2A n k).size)
      (min (bczRand n) (piniRecB2A n k).randCount) := by
  refine ⟨?_, ?_, b2a_minima n k⟩
  · rintro c (h | rfl)
    · exact h.valid
    exact ⟨piniRecB2A_wellFormed n k, piniRecB2A_complete n k, piniRecB2A_implements n k,
      piniRecB2A_isPINI n k,rfl,rfl⟩
  rintro c (((rfl | rfl | rfl) | rfl | rfl) | rfl)
  · exact xorRecB2A_isSNI n k
  · exact recB2A_isSNI n k
  · exact ksB2A_isSNI n k
  · by_cases hn : 1 ≤ n
    · exact bczB2A_isSNI n k hn
    rw [show n-1 = 0 by omega]
    exact isSNI_zero _
  · exact coronB2A_isSNI n k
  exact piniRecB2A_isSNI n k

/-- Include the A2B tree with two random words per pair per round. -/
def WithPair (c : Rec.Circuit n k) : Prop := DirectA c ∨ c = pairRecA2B n k

/-- The eighth circuit changes only the candidate for the tape minimum. -/
theorem withPair_family (n k : ℕ) :
    Family (WithPair (n := n) (k := k)) Conv.IsA2B 0
      (min (cgvA2B n k).size (sparseRecA2B n k).size)
      (min (cgvA2B n k).randCount (pairRecA2B n k).randCount) := by
  refine ⟨?_, fun _ => isSNI_zero _, ?_, ?_⟩
  · rintro c (h | rfl)
    · exact (directA_family n k).valid h
    exact ⟨(pairRecA2B_valid n k).1, (pairRecA2B_valid n k).2, pairRecA2B_implements n k,
      pairRecA2B_isPINI n k,rfl,rfl⟩
  · obtain ⟨⟨u,hu,e⟩,low⟩ := (pini_minima n k).1
    refine ⟨⟨u,.inl hu,e⟩,?_⟩
    rintro _ ⟨c,h | rfl,rfl⟩
    · exact low ⟨c,h,rfl⟩
    have := (pairRecA2B_gates n k).2
    have := (sparseRecA2B_savings n k).1
    by_cases hn : 2 ≤ n
    · omega
    have := (pairRecA2B_gates n k).1
    omega
  have ha : WithPair (cgvA2B n k) := .inl (.inl (.inr (.inl rfl)))
  have hb : WithPair (pairRecA2B n k) := .inr rfl
  constructor
  · rcases le_total (cgvA2B n k).randCount (pairRecA2B n k).randCount with h | h
    · exact ⟨_,ha,(min_eq_left h).symm⟩
    exact ⟨_,hb,(min_eq_right h).symm⟩
  rintro _ ⟨c,h | rfl,rfl⟩
  · have low : min (cgvA2B n k).randCount (sparseRecA2B n k).randCount ≤ c.randCount :=
      (pini_minima n k).2.2 ⟨c,h,rfl⟩
    have := (pairRecA2B_savings n k).2.1
    omega
  exact min_le_right _ _

end Masking.PINIConv.Price
