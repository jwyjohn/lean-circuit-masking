/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.OneLayerConversion
public import Masking.Explore.PINIMixed.CarryMaskBounds

/-!
# Gate cost of depth one

One local table per output and term already exceeds the gate bound
of both carry-save conversions in the range of the depth minimum.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline RegisterCover

namespace Pipeline.OneLayer

/-- A local lookup pays at least one gate per input tuple. -/
theorem lookup_lower (k m : ℕ) : (2^k)^m ≤ lookupGates k m := by
  induction m with
  | zero => simp [lookupGates]
  | succ m ih =>
    rw [pow_succ',lookupGates]
    exact le_trans (Nat.mul_le_mul_left _ (ih.trans (Nat.le_add_right _ _)))
      (Nat.le_add_right _ _)

/-- The final rows alone cost more than the larger carry-save gate bound. -/
theorem price {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    144*n^2*(Nat.clog 2 k+1) < gates n k (points n k) := by
  have hn' : 1 ≤ n := by omega
  have ht : n ≤ terms n := by
    exact le_trans (Nat.le_succ n) (by
      simpa only [pow_one, terms, Nat.succ_eq_add_one] using Nat.pow_le_pow_right (Nat.succ_pos n) hn')
  have hu : 256 ≤ lookupGates k (n+2) := by
    calc
      4^4 ≤ (2^k)^4 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hk) _
      _ ≤ (2^k)^(n+2) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ ≤ _ := lookup_lower _ _
  have hc : Nat.clog 2 k ≤ k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hp : Nat.clog 2 k+1 ≤ points n k := by
    have he : k < 2^k := Nat.lt_two_pow_self
    exact le_trans (show Nat.clog 2 k+1 ≤ 2^k by omega) (by
      simpa only [pow_one, points] using Nat.pow_le_pow_right (show 0 < 2^k by positivity) hn')
  have hr : n*256 ≤ rowGates n k :=
    (Nat.mul_le_mul ht hu).trans (Nat.le_add_right _ _)
  calc
    _ < 256*n^2*(Nat.clog 2 k+1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))
        (by positivity)
    _ = (Nat.clog 2 k+1)*(n*(n*256)) := by ring
    _ ≤ points n k*pointGates n k :=
      Nat.mul_le_mul hp ((Nat.mul_le_mul_left n hr).trans (Nat.le_add_left _ _))
    _ ≤ _ := Nat.le_add_right _ _

end Pipeline.OneLayer

/-- Both carry-save circuits have fewer gates than the corresponding tables. -/
theorem oneLayer_price (n k : ℕ) [NeZero n] (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (robustCsaA2B n k).size < (oneLayerA2B n k).size ∧
    (robustCsaB2A n k).size < (oneLayerB2A n k).size := by
  have h := OneLayer.price hn hk
  rw [(oneLayerA2B_spec n k).2.2.2.2.2.1,(oneLayerB2A_spec n k).2.2.2.2.2.1]
  exact ⟨lt_of_le_of_lt (robustCsaA2B_le n k).1 (lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 66 ≤ 144))) h),
    lt_of_le_of_lt (robustCsaB2A_le n k).1 h⟩

/-- Probing security of the single-layer A2B at full order. -/
theorem oneLayerA2B_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure (gadget (oneLayerA2B (n+1) k))
      (oneLayerA2B (n+1) k).glitchExt (addEncoding (n+1) (BitVec k)) n :=
  ((oneLayerA2B_spec (n+1) k).2.2.2.2.1 n).isRobustProbingSecure (addEncoding_isPrivate n _)

/-- Probing security of the single-layer B2A at full order. -/
theorem oneLayerB2A_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure (gadget (oneLayerB2A (n+1) k))
      (oneLayerB2A (n+1) k).glitchExt (xorEncoding (n+1) k) n :=
  ((oneLayerB2A_spec (n+1) k).2.2.2.2.1 n).isRobustProbingSecure (xorEncoding_isPrivate n k)

end Masking.PINIMixed
