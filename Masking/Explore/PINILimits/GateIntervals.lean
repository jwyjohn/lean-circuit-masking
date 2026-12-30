/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.ShareGates
public import Masking.Explore.PINIConv.StrongPair
public import Masking.Explore.PINIConv.DirectBounds

/-!
# Full-order minima in the whole word signature

The upper endpoints use the gate minima of the direct circuit
families. Their witnesses also give the required security and ports.
-/

@[expose] public section

namespace Masking.PINILimits

open PINIConv

variable {n k : ℕ}

/-- Gate counts attained by correct well-formed circuits at full order.
The Boolean flag selects SNI when true and PINI when false. -/
def gateCosts (strong : Bool) (n k : ℕ) (I O : Encoding (n+1) (BitVec k)) : Set ℕ :=
  {g | ∃ c : UnaryCircuit n k, c.WellFormed ∧
    Implements (c.toGadget (wordInterp k)) I O (fun s => s) ∧
    (if strong then IsSNI (c.toGadget (wordInterp k)) n
      else IsPINI (c.toGadget (wordInterp k)) n) ∧ c.size = g}

/-- Gate minimum in the A2B family with the interval tree included. -/
def a2bUpper (m k : ℕ) := min (cgvA2B m k).size (sparseRecA2B m k).size

/-- Gate minimum in the full-order SNI A2B family with the refreshed interval tree. -/
def strongA2BUpper (m k : ℕ) := min (cgvA2B m k).size (strongSparseA2B m k).size

/-- Width-independent endpoint supplied by the BCZ and Coron circuits. -/
def b2aCap (m : ℕ) := min (bczGates m) (coronGates m) + 1

/-- Gate minimum in the B2A family with the direct tree included. -/
def b2aUpper (m k : ℕ) := min (b2aCap m) (piniRecB2A m k).size

private theorem bounds {S : Set ℕ} {u l : ℕ} (hu : u ∈ S)
    (hl : ∀ a ∈ S, l ≤ a) : ∃ a, IsLeast S a ∧ l ≤ a ∧ a ≤ u := by
  classical
  have e : ∃ a, a ∈ S := ⟨_,hu⟩
  exact ⟨Nat.find e,⟨Nat.find_spec e,fun _ h => Nat.find_min' e h⟩,
    hl _ (Nat.find_spec e),Nat.find_min' e hu⟩

private theorem b_upper (b : Bool) (n k : ℕ) : b2aUpper (n+1) k ∈
    gateCosts b n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)) := by
  obtain ⟨c,_,h,hs⟩ := (Price.directB_family (n+1) k).witnesses.1
  refine ⟨c,h.wf,h.correct,?_,h.gates⟩
  cases b
  · exact h.pini n
  · exact hs

/-- The least A2B gate count at full PINI order with n plus one shares. -/
theorem a2b_gate_interval (n : ℕ) (hk : 2 ≤ k) :
    ∃ m, IsLeast (gateCosts false n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k)) m ∧
      n + (n - n/k) ≤ m ∧ m ≤ a2bUpper (n+1) k := by
  obtain ⟨c,_,h,_⟩ := (Price.withPair_family (n+1) k).witnesses.1
  refine bounds ⟨c,h.wf,h.correct,h.pini n,h.gates⟩ ?_
  rintro _ ⟨c,hw,hc,hs,rfl⟩
  exact le_size_of_isPINI_a2b c hk hw hc hs

/-- The least B2A gate count at full PINI order with n plus one shares. -/
theorem b2a_gate_interval (n : ℕ) (hk : 2 ≤ k) :
    ∃ m, IsLeast (gateCosts false n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k))) m ∧
      n + (n - n/k) ≤ m ∧ m ≤ b2aUpper (n+1) k := by
  apply bounds (b_upper false n k)
  rintro _ ⟨c,hw,hc,hs,rfl⟩
  exact le_size_of_isPINI_b2a c hk hw hc hs

/-- The least A2B gate count at full SNI order with n plus one shares. -/
theorem strong_a2b_gate_interval (n : ℕ) (hk : 1 ≤ k) :
    ∃ m, IsLeast (gateCosts true n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k)) m ∧
      2*n ≤ m ∧ m ≤ strongA2BUpper (n+1) k := by
  obtain ⟨c,_,h,hs⟩ := (Price.strongWithPair_family (n+1) k).witnesses.1
  refine bounds ⟨c,h.wf,h.correct,hs,h.gates⟩ ?_
  rintro _ ⟨c,hw,hc,hs,rfl⟩
  exact le_size_of_isSNI_a2b c hk hw hc hs

/-- The least B2A gate count at full SNI order with n plus one shares. -/
theorem strong_b2a_gate_interval (n : ℕ) (hk : 1 ≤ k) :
    ∃ m, IsLeast (gateCosts true n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k))) m ∧
      2*n ≤ m ∧ m ≤ b2aUpper (n+1) k := by
  apply bounds (b_upper true n k)
  rintro _ ⟨c,hw,hc,hs,rfl⟩
  exact le_size_of_isSNI_b2a c hk hw hc hs

end Masking.PINILimits
