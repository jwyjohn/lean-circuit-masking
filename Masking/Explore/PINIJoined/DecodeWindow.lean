/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.LocalResidues

/-!
# Exact width of the interval test on canonical words
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIModQ ResidueFold

/-- Correctness of the final interval on every canonical residue word. -/
def WindowExact (k q : ℕ) :=
  ∀ a : BitVec k, a.toNat < q → (intervalWord q a).toNat = decodeBit q a.toNat

/-- The upper threshold must fit in the lower half of the word alphabet. -/
theorem window_iff {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (fit : q ≤ 2^k) :
    WindowExact k q ↔ 3*q ≤ 2*2^k := by
  have halves : 2^k = 2*2^(k-1) := by
    cases k with
    | zero => omega
    | succ => simp [pow_succ,Nat.mul_comm]
  have hl : lo q ≤ 2^(k-1) := by unfold lo; omega
  have hp : 0 < lo q := by unfold lo; omega
  have lin : IsXorLinear (high (k := k)) := isXorLinear_ushiftRight _
  constructor
  · intro h
    by_contra! bad
    let a := BitVec.ofNat k (2^(k-1))
    have e : a.toNat = 2^(k-1) := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have u : 2^(k-1) < hi q := by unfold hi; omega
    have he : bias k (hi q) = bias k (2^(k-1)) := by
      simp [bias,Nat.sub_eq_zero_of_le u.le]
    have l := (high_bias_iff hk hl a).mpr (by omega)
    have r := (high_bias_iff hk le_rfl a).mpr (by omega)
    have v := h a (by omega)
    rw [intervalWord,lin,BitVec.toNat_xor,he,l,r,decodeBit_eq (by omega),
      e,ite_eq_left hl,ite_eq_left le_rfl,ite_eq_left ⟨hl,u⟩] at v
    contradiction
  intro h a ha
  have hu : hi q ≤ 2^(k-1) := by unfold hi; omega
  have l := (high_bias_iff hk hl a).mpr (by unfold lo; omega)
  have r := (high_bias_iff hk hu a).mpr (by unfold hi; omega)
  have hle : lo q ≤ hi q := by unfold lo hi; omega
  rw [intervalWord,lin,BitVec.toNat_xor,l,r,decodeBit_eq ha]
  split <;> split <;> split <;> first | omega | rfl

/-- Specifications of the active row adders, the balanced residue tree
and the final interval. An empty sharing has no operations. -/
def DecodeCells (n k q m : ℕ) : Prop :=
  n = 0 ∨ ((0 < m → LocalExact k q) ∧
    (∀ x r i, ResidueShares q (x 0) →
      (xorSum (((recA2BQ n k q).toGadget (wordInterp k)).output x r i)).toNat =
        (∑ j, (x 0 j).toNat) % q) ∧ WindowExact k q)

/-- Exact parameter region for the active cells, including a single word. -/
theorem decode_cells_iff (n k q m : ℕ) (hk : 0 < k) (hq : 0 < q) (fit : q ≤ 2^k) :
    DecodeCells n k q m ↔ n = 0 ∨ 2*q ≤ 2^k ∨ n = 1 ∧ m = 0 ∧ 3*q ≤ 2*2^k := by
  unfold DecodeCells
  rw [local_iff k q hq,recA2BQ_width_iff n k q hq,window_iff hk hq fit]
  omega

end Masking.PINIJoined
