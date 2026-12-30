/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisterLower
public import Masking.Explore.PINIMixed.CarryMaskComparison
public import Masking.Explore.PINILimits.Blocks

/-!
# Random tape intervals in the register model

The stable observation of each wire is determined by its own extension.
Apply the block divisibility theorem to the stable gadget. Both the interval
and carry-save circuits supply endpoints in the explicit register model.
-/

@[expose] public section

namespace Masking.PINIMixed
open RegisterCover
variable {n m k t : ℕ}

/-- A grouped tape bound at every order below the number of shares. -/
theorem blocks_le_randCount_of_isRobustPINI (ht : t < n) (hm : (m+1)*(n-t) ≤ n)
    (hk : 1 ≤ k) (c : RegisteredConversion n k)
    (hi : Implements (gadget c) (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s) ∨
      Implements (gadget c) (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s))
    (hp : IsRobustPINI (gadget c) c.glitchExt t) : m - m / k ≤ c.randCount := by
  have h := hp.isPINI (c.isExtension_glitchExt _)
  have hd : (2 ^ (k-1)) ^ m ∣ Fintype.card (Fin c.randCount → BitVec k) :=
    hi.elim (fun he => PINILimits.blocks_dvd_card_of_isPINI_b2a ht hm he h)
      (fun he => PINILimits.blocks_dvd_card_of_isPINI_a2b ht hm he h)
  rw [Fintype.card_fun,PINILimits.card_word,Fintype.card_fin,← Nat.pow_mul,← Nat.pow_mul] at hd
  exact (PINILimits.word_rounding hk _ _).mp ((Nat.pow_dvd_pow_iff_le_right (by decide)).mp hd)

/-- Attainable word counts with explicit register marks and full PINI order. -/
def registeredWords (n k : ℕ) (a b : Encoding (n+1) (BitVec k)) : Set ℕ :=
  {w | ∃ c : RegisteredConversion (n+1) k, c.WellFormed ∧
    c.isReg = isRegGate c.program ∧ Implements (gadget c) a b (fun s => s) ∧
    IsRobustPINI (gadget c) c.glitchExt n ∧ c.randCount = w}

private theorem interval {S : Set ℕ} {u v l : ℕ} (hu : u ∈ S) (hv : v ∈ S)
    (h : ∀ w ∈ S, l ≤ w) : ∃ w, IsLeast S w ∧ l ≤ w ∧ w ≤ min u v := by
  classical
  have hs : ∃ w, w ∈ S := ⟨u,hu⟩
  exact ⟨Nat.find hs,⟨Nat.find_spec hs,fun _ hx => Nat.find_min' hs hx⟩,
    h _ (Nat.find_spec hs),le_min (Nat.find_min' hs hu) (Nat.find_min' hs hv)⟩

/-- The least registered A2B tape lies between the full-order lower bound and both tree costs.
At width two with n+1 ≥ 2, `pairTwo` also gives the upper bound (n+1)*n/2. -/
theorem a2b_word_interval (n : ℕ) (hk : 1 ≤ k) :
    ∃ w, IsLeast (registeredWords n k (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k)) w ∧
      n - n/k ≤ w ∧ w ≤ min (intervalWords (n+1) k) (csaWords (n+1) k) := by
  refine interval ⟨_,(robustRecA2B_valid _ _).1,robustRecA2B_marks _ _,robustRecA2B_implements _ _,
    robustRecA2B_isRobustPINI _ _ _,(robustRecA2B_cost _ _).2.2.1⟩
    ⟨_,(robustCsaA2B_valid _ _).1,robustCsaA2B_marks _ _,robustCsaA2B_implements _ _,
      robustCsaA2B_isRobustPINI _ _ _,(robustCsaA2B_cost _ _).2.2.1⟩ ?_
  rintro _ ⟨c,_,_,hi,hp,rfl⟩
  exact blocks_le_randCount_of_isRobustPINI (by omega) (by simp) hk c (.inr hi) hp

/-- The least registered B2A tape satisfies the same lower bound and both B2A upper bounds.
At width two with n+1 ≥ 2, `pairTwo` also gives the upper bound (n+1)*n/2. -/
theorem b2a_word_interval (n : ℕ) (hk : 1 ≤ k) :
    ∃ w, IsLeast (registeredWords n k (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k))) w ∧
      n - n/k ≤ w ∧ w ≤ min (intervalMaskWords (n+1) k) (csaMaskWords (n+1) k) := by
  refine interval ⟨_,(robustRecB2A_valid _ _).1,robustRecB2A_marks _ _,robustRecB2A_implements _ _,
    robustRecB2A_isRobustPINI _ _ _,(robustRecB2A_cost _ _).2.2.1⟩
    ⟨_,(robustCsaB2A_valid _ _).1,robustCsaB2A_marks _ _,robustCsaB2A_implements _ _,
      robustCsaB2A_isRobustPINI _ _ _,(robustCsaB2A_cost _ _).2.2.1⟩ ?_
  rintro _ ⟨c,_,_,hi,hp,rfl⟩
  exact blocks_le_randCount_of_isRobustPINI (by omega) (by simp) hk c (.inl hi) hp

end Masking.PINIMixed
