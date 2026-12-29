/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.LogA2B

/-!
# The two A2B gate minima differ by at most two

The arithmetic refresh uses two gates. The second circuit can have arbitrary
input layout. Some of its declared random words can lack a program input.
Each extra input of the combined circuit then exposes only a random word.
-/

@[expose] public section

namespace Masking.PINILimits

open Cslib.Circuits PINIConv

variable {k : ℕ}

/-- A uniform arithmetic refresh gives 1-SNI for any first-order secure A2B. -/
theorem refresh_secure_a2b_isSNI {c : A2BCircuit k} (hc : IsSecureA2B c) :
    IsSNI ((seqCircuit c (addRefreshTwo k) (addRefreshTwo_wellFormed k)).toGadget
      (wordInterp k)) 1 := by
  let a := addRefreshTwo k
  let ha := addRefreshTwo_wellFormed k
  let d := seqCircuit c a ha
  let I := wordInterp k
  let G := (c.toGadget I).comp (a.toGadget I)
  have hG : IsSNI G 1 := hc.2.2.isSNI_one_of_uniform_refresh (addRefreshTwo_isSNI k).isNI
    (addEncoding_isSurjective 1 (BitVec k)) (addRefreshTwo_uniform k)
  obtain ⟨hw, ho⟩ := (isSNI_one_iff_wire _).mp hG
  have transfer (w) {S} (hs : Simulatable (G.wire w) S) :
      Simulatable ((d.toGadget I).wire (seqMap c a ha w)) S := by
    have eq (x) : SameDist ((d.toGadget I).wire (seqMap c a ha w) x) (G.wire w x) :=
      sameDist_of_equiv (seqRand c a) fun r => (seqMap_wire I x r w).symm
    exact fun x y h => (eq x).trans ((hs x y h).trans (eq y).symm)
  have mapped (w) : ∃ S : Fin 1 → Finset (Fin 2), (∀ i, (S i).card ≤ 1) ∧
      Simulatable ((d.toGadget I).wire (seqMap c a ha w)) S := by
    obtain ⟨S, hS, hs⟩ := hw w
    exact ⟨S, hS, transfer w hs⟩
  apply (isSNI_one_iff_wire _).mpr
  constructor
  · rintro (_ | w | j)
    · exact mapped (.inl none)
    · change Fin (a.inputCount + c.randCount) at w
      induction w using Fin.addCases with
      | left i => exact mapped (.inl (some (.input i)))
      | right q =>
        refine ⟨fun _ => ∅, by simp, fun x y _ => ?_⟩
        have eq (z) (r : Fin d.randCount → BitVec k) :
            (d.toGadget I).wire (some (.input (Fin.natAdd a.inputCount q))) z r =
              (seqRand c a r).2 q := by
          change d.inputVec z r _ = _
          rw [show d.inputVec z r = seqVec c a z r from seqCircuit_inputVec z r]
          exact seqVec_right z r q
        exact sameDist_of_equiv (Equiv.refl _) fun r => (eq y r).trans (eq x r).symm
    · change Fin (a.size + c.size) at j
      induction j using Fin.addCases with
      | left i => exact mapped (.inl (some (.gate i)))
      | right i => exact mapped (.inr (some (.gate i)))
  · exact fun l j => transfer (G.out l j) (ho l j)

/-- A first-order secure A2B gives a PINI circuit with two additional gates
and one additional random word. -/
theorem exists_pini_of_secure_a2b {c : A2BCircuit k} (hc : IsSecureA2B c) :
    ∃ d : A2BCircuit k, IsPINIA2B d ∧ d.size = c.size + 2 ∧ d.randCount = c.randCount + 1 := by
  refine ⟨seqCircuit c (addRefreshTwo k) (addRefreshTwo_wellFormed k), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact seqCircuit_wellFormed _ _ _ hc.1
  · exact seqCircuit_implements (wordInterp k) hc.2.1 (addRefreshTwo_implements k)
  · exact IsSNI.isPINI_each_order (refresh_secure_a2b_isSNI hc) 1
  · exact Nat.add_comm 2 _
  · exact Nat.add_comm 1 _

/-- The PINI gate minimum exceeds the probing minimum by at most two. -/
theorem piniA2BGateComplexity_le_add_two (k : ℕ) :
    piniA2BGateComplexity k ≤ a2bGateComplexity k + 2 := by
  obtain ⟨c, hc, he⟩ := exists_cost_eq_minCost (cost := fun c : A2BCircuit k => c.size)
    (show ∃ c : A2BCircuit k, IsSecureA2B c from ⟨_, isSecureA2B_goubinA2B k⟩)
  obtain ⟨d, hd, hs, _⟩ := exists_pini_of_secure_a2b hc
  have h := minCost_le (cost := fun c : A2BCircuit k => c.size) hd
  rw [hs, Nat.cast_add, he] at h
  exact h

/-- Constant gate cost at all widths is equivalent for probing security and PINI. -/
theorem a2bConstantCostQuestion_iff_pini :
    A2BConstantCostQuestion ↔ ∃ C : ℕ, ∀ k, piniA2BGateComplexity k ≤ C := by
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C + 2, fun k => (piniA2BGateComplexity_le_add_two k).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact add_le_add_left (h k) _
  · rintro ⟨C, h⟩
    exact ⟨C, fun k => (a2bGateComplexity_le_pini k).trans (h k)⟩

end Masking.PINILimits
