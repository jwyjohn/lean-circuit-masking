/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RefreshAdd
public import Masking.Explore.PINIConv.RecB2ACost

/-!
# Balanced conversions with pairwise propagate refreshes

Changing the refresh preserves the random word count at each addition.
The same transfer applies to every split and to the masked sum before
recombination. Sum the gate saving over the internal nodes and count the
extra addition in the Boolean to arithmetic direction.
-/

@[expose] public section

namespace Masking.PINIConv

/-- The complete program with pairwise refreshes meets the conversion contract. -/
theorem xorRefreshAdder_sound (k : ℕ) : (xorRefreshAdder k).Sound := by
  intro n N base s xs ys z _ _ hx hy lx ly hr
  rw [← (RefreshKS.full_cost n k).2] at hr ⊢
  exact RefreshKS.run_add (RefreshKS.full n k) hx hy lx ly hr

/-- The balanced A2B with pairwise refreshes passes all builder checks. -/
theorem xorRecA2B_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (recA2BRand n k) ((xorRefreshAdder k).a2bBody n) = true :=
  (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n).1

/-- The A2B can itself serve as a complete, well-formed, correct and SNI child. -/
theorem xorRecA2B_child (n k : ℕ) : Rec.Child (xorRecA2B n k) :=
  (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n).2.2

/-- The balanced A2B with pairwise refreshes preserves the secret. -/
theorem xorRecA2B_implements (n k : ℕ) :
    Implements ((xorRecA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (xorEncoding n k) (fun x => x) := (xorRecA2B_child n k).correct

/-- Strong noninterference of the A2B with pairwise refreshes. -/
theorem xorRecA2B_isSNI (n k : ℕ) :
    IsSNI ((xorRecA2B n k).toGadget (wordInterp k)) (n - 1) := (xorRecA2B_child n k).secure

/-- Probe isolation of the A2B with pairwise refreshes at each order. -/
theorem xorRecA2B_isPINI (n k t : ℕ) :
    IsPINI ((xorRecA2B n k).toGadget (wordInterp k)) t := (xorRecA2B_isSNI n k).isPINI_each_order t

/-- Probing security of the A2B with pairwise refreshes at one less than the share count. -/
theorem xorRecA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((xorRecA2B (n + 1) k).toGadget (wordInterp k))
      (addEncoding (n + 1) (BitVec k)) n :=
  (xorRecA2B_isSNI (n + 1) k).isProbingSecure (addEncoding_isPrivate n (BitVec k))

/-- The balanced B2A with pairwise refreshes passes all builder checks. -/
theorem xorRecB2A_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (recB2ARand n k) ((xorRefreshAdder k).b2aBody n) = true :=
  (Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n).1

/-- Both directions have valid output wires and complete input ports. -/
theorem xorRec_interfaces (n k : ℕ) :
    (xorRecA2B n k).WellFormed ∧ (xorRecA2B n k).Complete ∧
    (xorRecB2A n k).WellFormed ∧ (xorRecB2A n k).Complete :=
  ⟨(xorRecA2B_child n k).wf, (xorRecA2B_child n k).complete,
    MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (xorRecB2A_buildOk n k),
    MaskedCircuit.complete_build _ _ _ _ _ _⟩

/-- The balanced B2A with pairwise refreshes preserves the secret. -/
theorem xorRecB2A_implements (n k : ℕ) :
    Implements ((xorRecB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun x => x) :=
  (Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n).2.2.1

/-- Strong noninterference of the B2A with pairwise refreshes. -/
theorem xorRecB2A_isSNI (n k : ℕ) :
    IsSNI ((xorRecB2A n k).toGadget (wordInterp k)) (n - 1) :=
  (Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n).2.2.2

/-- Probe isolation of the B2A with pairwise refreshes at each order. -/
theorem xorRecB2A_isPINI (n k t : ℕ) :
    IsPINI ((xorRecB2A n k).toGadget (wordInterp k)) t := (xorRecB2A_isSNI n k).isPINI_each_order t

/-- Probing security of the B2A with pairwise refreshes at one less than the share count. -/
theorem xorRecB2A_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((xorRecB2A (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (xorRecB2A_isSNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k)

namespace RefreshKS

/-- Gates saved by one embedded addition on `n` shares. -/
def saving (k n : ℕ) := 1 + (ksRounds k - 1) * (2 * n ^ 2 - n)

private theorem node (k n : ℕ) :
    (xorRefreshAdder k).nodeGates n + saving k n = Rec.gates k n := by
  have := (full_cost n k).1
  simp only [Rec.Adder.nodeGates, xorRefreshAdder, saving, Rec.gates]
  omega

private theorem tree (n k : ℕ) :
    Rec.treeSum (xorRefreshAdder k).nodeGates n + Rec.treeSum (saving k) n = recA2BGates n k := by
  unfold recA2BGates
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · rw [Rec.treeSum_split _ hn, Rec.treeSum_split (saving k) hn,
        Rec.treeSum_split (Rec.gates k) hn, ← ih (n / 2) (by omega),
        ← ih (n - n / 2) (by omega), ← node]
      omega
    · simp [Rec.treeSum_leaf _ (show n < 2 by omega)]

private theorem node_le (n k : ℕ) (hn : 2 ≤ n) :
    (xorRefreshAdder k).nodeGates n ≤ 8 * ksRounds k * n ^ 2 := by
  have h := node k n
  have r := one_le_ksRounds k
  have hs : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  have he : n * (n - 1) + n = n ^ 2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), pow_two]
  have ht := Nat.mul_le_mul_left (ksRounds k - 1)
    (show 9 * n ^ 2 - 3 * n ≤ (2 * n ^ 2 - n) + 8 * n ^ 2 by omega)
  rw [Nat.mul_add] at ht
  rw [Rec.gates, ksAddGates_eq, saving] at h
  have eq : 8 * ksRounds k * n ^ 2 = 8 * n ^ 2 + (ksRounds k - 1) * (8 * n ^ 2) := by
    rw [Nat.add_comm (8 * n ^ 2), ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel r]
    ring
  rw [eq]
  omega

end RefreshKS

private theorem a2b_tape {k : ℕ} (op : Rec.Adder k) (n : ℕ) :
    (op.a2b n).randCount = recA2BRand n k := rfl

private theorem b2a_tape {k : ℕ} (op : Rec.Adder k) (n : ℕ) :
    (op.b2a n).randCount = recB2ARand n k := rfl

/-- The total gate saving is the sum over splits. The random count is unchanged. -/
theorem xorRecA2B_savings (n k : ℕ) :
    (xorRecA2B n k).size + Rec.treeSum (RefreshKS.saving k) n = (recA2B n k).size ∧
    (xorRecA2B n k).randCount = (recA2B n k).randCount := by
  rw [xorRecA2B, (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n).2.1, recA2B_size]
  exact ⟨RefreshKS.tree n k, (a2b_tape _ n).trans (recA2B_randCount n k).symm⟩

/-- The B2A saves the same gates as the A2B plus one more addition saving for nonleaves. -/
theorem xorRecB2A_savings (n k : ℕ) :
    (xorRecB2A n k).size + Rec.treeSum (RefreshKS.saving k) n +
      (if 2 ≤ n then RefreshKS.saving k n else 0) = (recB2A n k).size ∧
    (xorRecB2A n k).randCount = (recB2A n k).randCount := by
  refine ⟨?_, (b2a_tape (xorRefreshAdder k) n).trans (recB2A_randCount n k).symm⟩
  rw [xorRecB2A, (Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n).2.1,
    Rec.Adder.b2aGates, recB2A_size, recB2AGates]
  split
  · have e : (xorRefreshAdder k).size n + RefreshKS.saving k n = ksAddGates n (ksRounds k) := by
      rw [RefreshKS.saving, ← Nat.add_assoc]
      exact (RefreshKS.full_cost n k).1
    have := RefreshKS.tree n k
    omega
  · simp [Rec.treeSum_leaf _ (show n < 2 by omega)]

/-- The improved constants are 16 and 24 with the actual prefix round count. -/
theorem xorRec_size_le (n k : ℕ) :
    (xorRecA2B n k).size ≤ 16 * ksRounds k * n ^ 2 ∧
    (xorRecB2A n k).size ≤ 24 * ksRounds k * n ^ 2 := by
  rw [xorRecA2B, (Rec.Adder.a2b_spec (xorRefreshAdder_sound k) n).2.1, xorRecB2A,
    (Rec.Adder.b2a_spec (xorRefreshAdder_sound k) n).2.1, Rec.Adder.b2aGates]
  have h := Rec.treeSum_le (fun i hi => RefreshKS.node_le i k hi) n
  rw [← Nat.mul_assoc 2, show 2 * 8 = 16 by decide] at h
  refine ⟨h, ?_⟩
  split
  next hn =>
    have e := RefreshKS.node_le n k hn
    have hl : (ksB2ALayers n + 1) * (n - 1) ≤ n * (n - 1) := by
      apply Nat.mul_le_mul_right
      unfold ksB2ALayers
      split <;> omega
    unfold Rec.Adder.nodeGates at e
    rw [Nat.mul_assoc 8] at e
    rw [Nat.mul_assoc 16] at h
    rw [Nat.mul_assoc 24]
    omega
  exact Nat.zero_le _

end Masking.PINIConv
