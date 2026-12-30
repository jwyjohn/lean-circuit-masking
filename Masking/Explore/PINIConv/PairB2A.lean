/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.WordSaving
public import Masking.Explore.PINIMixed.MaskDirect

/-!
# Ordinary B2A with pair products

Use the registered conversion on the mask vector and the registered
addition. Erasure retains the input ports and both output maps.
-/

@[expose] public section

namespace Masking.PINIConv

open PINIMixed Direct

/-- The A2B circuit is definitionally equal to the erased interval circuit. -/
theorem pairRecA2B_eq (n k : ℕ) :
    pairRecA2B n k = eraseRegisters (robustRecA2B n k) := rfl

/-- The interval B2A with each register replaced by its input wire. -/
def pairRecB2A (n k : ℕ) : Rec.Circuit n k :=
  eraseRegisters (robustRecB2A n k)

/-- Every input port occurs and every output selects a wire. -/
theorem pairRecB2A_valid (n k : ℕ) :
    (pairRecB2A n k).WellFormed ∧ (pairRecB2A n k).Complete :=
  eraseRegisters_valid _ (robustRecB2A_valid n k)

/-- The arithmetic sum agrees with the input XOR on each tape. -/
theorem pairRecB2A_implements (n k : ℕ) :
    Implements ((pairRecB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s) :=
  eraseRegisters_implements (robustRecB2A_implements n k)

/-- The unregistered circuit has PINI at every order. -/
theorem pairRecB2A_isPINI (n k t : ℕ) :
    IsPINI ((pairRecB2A n k).toGadget (wordInterp k)) t :=
  eraseRegisters_isPINI (robustRecB2A_isRobustPINI n k t)

/-- Ordinary probes on the private Boolean input encoding. -/
theorem pairRecB2A_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((pairRecB2A (n+1) k).toGadget (wordInterp k))
      (xorEncoding (n+1) k) n :=
  (pairRecB2A_isPINI _ _ n).isNI.isProbingSecure (xorEncoding_isPrivate n k)

/-- Exact gate and word counts. The last addition contributes a full block of pairs. -/
theorem pairRecB2A_cost (n k : ℕ) :
    let p := n * (n-1) / 2
    let j := ksRounds k
    (pairRecB2A n k).size =
      20*j*(pairCount n + p) + 7*j*(mass n+n) + 2*n + 3*(n-1) + n^2 ∧
    (pairRecB2A n k).randCount = 2*j*(pairCount n + p) + (n-1) + p := by
  obtain ⟨g,r,w⟩ := Pipeline.Interval.countsB n k
  obtain ⟨e,f⟩ := eraseRegisters_cost _ (robustRecB2A_marks n k)
  refine ⟨?_,f.trans w⟩
  rw [g,r] at e
  dsimp only [pairRecB2A,Pipeline.Product.pairs] at e ⊢
  ring_nf at e ⊢
  omega

/-- A uniform quadratic bound with logarithmic width dependence. -/
theorem pairRecB2A_le (n k : ℕ) :
    (pairRecB2A n k).size ≤ 78*n^2*(Nat.clog 2 k+1) ∧
    (pairRecB2A n k).randCount ≤ 5*n^2*(Nat.clog 2 k+1) := by
  obtain ⟨g,_,w⟩ := robustRecB2A_le n k
  obtain ⟨e,f⟩ := eraseRegisters_cost _ (robustRecB2A_marks n k)
  exact ⟨(Nat.le_add_right _ _).trans (e.le.trans g), f.le.trans w⟩

/-- Both strict comparisons in each direction, including the singleton circuit. -/
theorem pairRecB2A_vs_direct (n k : ℕ) :
    let c := pairRecB2A n k
    let b := piniRecB2A n k
    (b.size < c.size ↔ 1 ≤ n) ∧ (c.size < b.size ↔ False) ∧
    (c.randCount < b.randCount ↔ 5 ≤ n ∨ n = 4 ∧ 4 ≤ k) ∧
    (b.randCount < c.randCount ↔ n = 2 ∨ n = 3 ∨ n = 4 ∧ k ≤ 3) := by
  refine ⟨?_,?_,(robustRecB2A_vs_direct n k).2.2⟩
  · have h := (robustRecB2A_direct_overhead n k).1
    have e := (eraseRegisters_cost _ (robustRecB2A_marks n k)).1
    dsimp only [pairRecB2A] at *
    by_cases hn : n = 0
    · subst n
      simp [directMaskExtra] at h ⊢
      omega
    have p : 3*n ≤ directMaskExtra n k := by unfold directMaskExtra; dsimp only; split <;> omega
    omega
  have h := (robustRecB2A_direct_overhead n k).1
  have e := (eraseRegisters_cost _ (robustRecB2A_marks n k)).1
  dsimp only [pairRecB2A] at *
  apply iff_false_intro
  omega

end Masking.PINIConv
