/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Costs

/-!
# Gate bounds for two-share PINI conversions

Use lower bounds in circuit form with the two gate minima. At width two
a four-gate witness with one word also gives an optimal random word count.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIConv Cslib.Circuits

variable {k b : ℕ}

/-- A bound on the A2B minimum is equivalent to the circuit bound. -/
theorem le_piniA2BGateComplexity_iff :
    (b : ℕ∞) ≤ piniA2BGateComplexity k ↔
    ∀ c : A2BCircuit k, c.WellFormed →
      Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
        (fun s => s) → IsPINI (c.toGadget (wordInterp k)) 1 → b ≤ c.size := by
  rw [piniA2BGateComplexity, le_minCost_iff]
  simp only [IsPINIA2B, and_imp, ENat.natCast_le_natCast]

/-- A bound on the B2A minimum is equivalent to the circuit bound. -/
theorem le_piniB2AGateComplexity_iff :
    (b : ℕ∞) ≤ piniB2AGateComplexity k ↔
    ∀ c : A2BCircuit k, c.WellFormed →
      Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
        (fun s => s) → IsPINI (c.toGadget (wordInterp k)) 1 → b ≤ c.size := by
  rw [piniB2AGateComplexity, le_minCost_iff]
  simp only [IsPINIB2A, and_imp, ENat.natCast_le_natCast]

/-- The better of the one-word linear circuit and the four-word logarithmic
circuit bounds the A2B minimum at every positive width. -/
theorem piniA2BGateComplexity_le_min (hk : 1 ≤ k) :
    piniA2BGateComplexity k ≤ ↑(min (5 * k + 5) (28 * ksRounds k - 1) : ℕ) := by
  have h : IsPINIA2B (goubinA2BOneRand k) :=
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinA2BOneRand_buildOk k),
      goubinA2BOneRand_implements k, goubinA2BOneRand_isPINI k 1⟩
  rcases le_total (5 * k + 5) (28 * ksRounds k - 1) with hle | hle
  · rw [min_eq_left hle, ← goubinA2BOneRand_size k hk]
    exact minCost_le (cost := fun c : A2BCircuit k => c.size) h
  · rw [min_eq_right hle]
    exact piniA2BGateComplexity_le_log k

/-- A pair of circuit lower bounds and the available constructions give
closed intervals for both minima. The lower bounds may differ. -/
theorem gate_intervals {a b : ℕ} (hk : 2 ≤ k)
    (ha : ∀ c : A2BCircuit k, c.WellFormed →
      Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
        (fun s => s) → IsPINI (c.toGadget (wordInterp k)) 1 → a ≤ c.size)
    (hb : ∀ c : A2BCircuit k, c.WellFormed →
      Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
        (fun s => s) → IsPINI (c.toGadget (wordInterp k)) 1 → b ≤ c.size) :
    (a : ℕ∞) ≤ piniA2BGateComplexity k ∧
    piniA2BGateComplexity k ≤ ↑(min (5 * k + 5) (28 * ksRounds k - 1) : ℕ) ∧
    (b : ℕ∞) ≤ piniB2AGateComplexity k ∧ piniB2AGateComplexity k ≤ 7 :=
  ⟨le_piniA2BGateComplexity_iff.mpr ha, piniA2BGateComplexity_le_min (by omega),
    le_piniB2AGateComplexity_iff.mpr hb, piniB2AGateComplexity_le k⟩

/-- The identity circuit has a fixed share index for every wire at every width. -/
theorem wiring_isPINI (k t : ℕ) : IsPINI ((a2bWires k).toGadget (wordInterp k)) t := by
  let idx : Option (Wire (a2bWires k).inputCount (a2bWires k).size) → Fin 2
    | some (.input i) => Sum.elim Prod.snd Fin.elim0 ((a2bWires k).src i)
    | _ => 0
  refine isPINI_of_index_local _ idx ?_ ?_ t
  · rintro (_ | i | j) x y h r
    · rfl
    · cases he : (a2bWires k).src i with
      | inl p =>
        rw [MaskedCircuit.toGadget_wire_input_share _ _ _ _ i p he,
          MaskedCircuit.toGadget_wire_input_share _ _ _ _ i p he]
        specialize h p.1
        simp only [idx, he] at h
        exact h
      | inr q => exact q.elim0
    · exact j.elim0
  · intro i j
    fin_cases i
    fin_cases j <;> rfl

/-- One circuit attains both minima with no gates or random words at widths
zero and one. -/
theorem gate_minima_small (hk : k ≤ 1) :
    piniA2BGateComplexity k = 0 ∧ piniB2AGateComplexity k = 0 ∧
    IsPINIA2B (a2bWires k) ∧ IsPINIB2A (a2bWires k) ∧ (a2bWires k).randCount = 0 := by
  have h : xorEncoding 2 k = addEncoding 2 (BitVec k) := by
    apply congrArg Encoding.mk
    funext s
    rw [xorSum_two, Fin.sum_univ_two, xor_eq_add_of_le_one hk]
  have ha : IsPINIA2B (a2bWires k) :=
    ⟨(isSecureA2B_a2bWires hk).1, (isSecureA2B_a2bWires hk).2.1, wiring_isPINI k 1⟩
  have hb : IsPINIB2A (a2bWires k) := by
    simpa only [IsPINIA2B, IsPINIB2A, h] using ha
  refine ⟨le_antisymm ?_ zero_le, le_antisymm ?_ zero_le, ha, hb, rfl⟩
  · simpa only [piniA2BGateComplexity, a2bWires_size, Nat.cast_zero] using
      minCost_le (cost := fun c : A2BCircuit k => c.size) ha
  · simpa only [piniB2AGateComplexity, a2bWires_size, Nat.cast_zero] using
      minCost_le (cost := fun c : A2BCircuit k => c.size) hb

/-- A pair of two-bit witnesses gives four-gate upper bounds. Both witnesses
attain the word minimum and the A2B minimum is at least three. -/
theorem gate_bounds_two
    (ha : ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2)
        (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 2)) 1 ∧ c.size = 4 ∧ c.randCount = 1)
    (hb : ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
        (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 2)) 1 ∧ c.size = 4 ∧ c.randCount = 1) :
    3 ≤ piniA2BGateComplexity 2 ∧ piniA2BGateComplexity 2 ≤ 4 ∧
    piniB2AGateComplexity 2 ≤ 4 ∧
    IsLeast {r | ∃ c : A2BCircuit 2, IsPINIA2B c ∧ c.size ≤ 4 ∧ c.randCount = r} 1 ∧
    IsLeast {r | ∃ c : A2BCircuit 2, IsPINIB2A c ∧ c.size ≤ 4 ∧ c.randCount = r} 1 := by
  obtain ⟨a,wa,ca,pa,ga,ra⟩ := ha
  obtain ⟨b,wb,cb,pb,gb,rb⟩ := hb
  have ha : IsPINIA2B a := ⟨wa,ca,pa⟩
  have hb : IsPINIB2A b := ⟨wb,cb,pb⟩
  refine ⟨three_le_piniA2BGateComplexity le_rfl, ?_, ?_,
    ⟨⟨a,ha,ga.le,ra⟩,?_⟩,⟨⟨b,hb,gb.le,rb⟩,?_⟩⟩
  · have h := minCost_le (cost := fun c : A2BCircuit 2 => c.size) ha
    rwa [ga] at h
  · have h := minCost_le (cost := fun c : A2BCircuit 2 => c.size) hb
    rwa [gb] at h
  · rintro _ ⟨c,hc,_,rfl⟩
    exact (isLeast_randCount_isPINIA2B le_rfl).2 ⟨c,hc,rfl⟩
  · rintro _ ⟨c,hc,_,rfl⟩
    exact (isLeast_randCount_isPINIB2A le_rfl).2 ⟨c,hc,rfl⟩

/-- Two four-gate lower bounds give intervals for the gate minima.
The A2B upper bound uses both the linear and logarithmic costs. -/
theorem gate_intervals_four (hk : 2 ≤ k)
    (ha : ∀ c : A2BCircuit k, c.WellFormed →
      Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
        (fun s => s) → IsPINI (c.toGadget (wordInterp k)) 1 → 4 ≤ c.size)
    (hb : ∀ c : A2BCircuit k, c.WellFormed →
      Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
        (fun s => s) → IsPINI (c.toGadget (wordInterp k)) 1 → 4 ≤ c.size) :
    4 ≤ piniA2BGateComplexity k ∧
    piniA2BGateComplexity k ≤ ↑(min (5 * k + 5) (28 * ksRounds k - 1) : ℕ) ∧
    4 ≤ piniB2AGateComplexity k ∧ piniB2AGateComplexity k ≤ 7 :=
  gate_intervals hk ha hb

/-- At two bits the two circuit lower bounds and two witnesses fix both
gate minima. The least word count at the optimal gate budget is one. -/
theorem gate_minima_two
    (la : ∀ c : A2BCircuit 2, c.WellFormed →
      Implements (c.toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2)
        (fun s => s) → IsPINI (c.toGadget (wordInterp 2)) 1 → 4 ≤ c.size)
    (lb : ∀ c : A2BCircuit 2, c.WellFormed →
      Implements (c.toGadget (wordInterp 2)) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
        (fun s => s) → IsPINI (c.toGadget (wordInterp 2)) 1 → 4 ≤ c.size)
    (ha : ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2)
        (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 2)) 1 ∧ c.size = 4 ∧ c.randCount = 1)
    (hb : ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
        (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 2)) 1 ∧ c.size = 4 ∧ c.randCount = 1) :
    piniA2BGateComplexity 2 = 4 ∧ piniB2AGateComplexity 2 = 4 ∧
    IsLeast {r | ∃ c : A2BCircuit 2, IsPINIA2B c ∧ c.size ≤ 4 ∧ c.randCount = r} 1 ∧
    IsLeast {r | ∃ c : A2BCircuit 2, IsPINIB2A c ∧ c.size ≤ 4 ∧ c.randCount = r} 1 := by
  obtain ⟨_, ua, ub, words⟩ := gate_bounds_two ha hb
  have h := gate_intervals_four le_rfl la lb
  exact ⟨le_antisymm ua h.1, le_antisymm ub h.2.2.1, words⟩

end Masking.PINIJoined
