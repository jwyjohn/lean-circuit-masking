/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Pareto
public import Masking.Explore.PINIJoined.JoinedGates

/-!
# A two-bit path attaining the two conversion minima together

The four-gate circuits have complete input layouts. Both lower bounds
apply separately to every operand and to the return conversion.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed PINIConv PINILimits

/-- The two-bit conversion path realizes both least costs at every length
among well-formed correct two-share order-one PINI conversion pairs. -/
theorem twoBitSum_minimum (m t : ℕ) :
    let S := convSum (Conv.ofCircuit (b2aTwoBit.circuit 2)) (Conv.ofCircuit (a2bTwoBit.circuit 2)) m
    S.net.Performs S.out t (6*m + 8) (m + 2) (fun s _ => ∑ i, s i) ∧
    ∀ B A : ConvCircuit 2 2, IsPINIB2A B → IsPINIA2B A →
      let T := convSum (Conv.ofCircuit B) (Conv.ofCircuit A) m
      6*m + 8 ≤ T.net.gates ∧ m + 2 ≤ T.net.rands := by
  have hb : Conv.Valid (b2aTwoBit.circuit 2) Conv.IsB2A 4 1 :=
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ b2aTwoBit_buildOk,
      MaskedCircuit.complete_build _ _ _ _ _ _, b2aTwoBit_implements,
      b2aTwoBit_isPINI.each_order, b2aTwoBit_size, rfl⟩
  have ha : Conv.Valid (a2bTwoBit.circuit 2) Conv.IsA2B 4 1 :=
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ a2bTwoBit_buildOk,
      MaskedCircuit.complete_build _ _ _ _ _ _, a2bTwoBit_implements,
      a2bTwoBit_isPINI.each_order, a2bTwoBit_size, rfl⟩
  constructor
  · have h := convSum_performs (hb.b2a t) (ha.a2b t) m
    dsimp -proj only at h
    rw [hb.gates, ha.gates, hb.rands, ha.rands, Nat.mul_one,
      show (m+1)*4 + m*2 + 4 = 6*m + 8 by omega] at h
    exact h
  intro B A b a
  have bl := four_le_size_of_isPINI_b2a le_rfl B b.1 b.2.1 b.2.2
  have al := four_le_size_of_isPINI_a2b le_rfl A a.1 a.2.1 a.2.2
  refine ⟨?_, convSum_rands_lower le_rfl le_rfl le_rfl B A b.2.1 a.2.1 b.2.2 a.2.2 m⟩
  rw [(convSum_cost _ _ _).1, Conv.ofCircuit_gates, Conv.ofCircuit_gates]
  have := Nat.mul_le_mul_left (m+1) bl
  omega

/-- At width two the optimal conversion adder and direct carry adder
trade two gates for one random word. Both dominate the prefix choices. -/
theorem twoBit_frontier :
    let N := convAdder (Conv.ofCircuit (b2aTwoBit.circuit 2)) (Conv.ofCircuit (a2bTwoBit.circuit 2))
    let S := (N.gates,N.rands) :: directCosts 2 2
    (N.gates,N.rands) = (14,3) ∧ OnFrontier (N.gates,N.rands) S ∧
    OnFrontier (directCost (carryAdd 2 2)) S ∧
    ¬ OnFrontier (directCost (ksPiniAdd 2 2)) S ∧
    ¬ OnFrontier (directCost (compactAdd 2 2)) S := by
  dsimp only
  rw [convAdder_gates, convAdder_rands, Conv.ofCircuit_gates, Conv.ofCircuit_gates,
    Conv.ofCircuit_rands, Conv.ofCircuit_rands, b2aTwoBit_size, a2bTwoBit_size,
    show (b2aTwoBit.circuit 2).randCount = 1 from rfl,
    show (a2bTwoBit.circuit 2).randCount = 1 from rfl]
  simp only [OnFrontier, directCosts, directCost, (carryAdd_two_cost 2 le_rfl).1,
    (carryAdd_two_cost 2 le_rfl).2, (ksPiniAdd_cost 2 2 le_rfl le_rfl).1,
    (ksPiniAdd_cost 2 2 le_rfl le_rfl).2, (compactAdd_two_cost 2 le_rfl).1,
    (compactAdd_two_cost 2 le_rfl).2, List.not_mem_nil,
    List.mem_cons, Dominates]
  norm_num [show ksRounds 2 = 1 by decide]

end Masking.PINIJoined
