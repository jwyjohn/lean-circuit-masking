/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.ResiduePorts
public import Masking.Explore.PINIModQ.Necessity

/-!
# A two-share conversion with one residue port

The semantic gadget uses one uniform residue to choose the second output share.
The first output share is the complementary residue. The construction is useful for the exact
random-residue minimum because gadgets permit arbitrary wire functions.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ

noncomputable def residueSubEquiv (q : ℕ) [NeZero q] (s : ZMod q) : Fin q ≃ Fin q := by
  let e : ZMod q ≃ ZMod q := (Equiv.neg (ZMod q)).trans (Equiv.addLeft s)
  exact (residueFinEquiv q).trans (e.trans (residueFinEquiv q).symm)

theorem residueSubEquiv_spec (q : ℕ) [NeZero q] (s : ZMod q) (r : Fin q) :
    ((residueSubEquiv q s r).val : ZMod q) = s - (r.val : ZMod q) := by
  have hfin (a : Fin q) : (residueFinEquiv q) a = (a.val : ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q =>
      change ((RingEquiv.refl (Fin (q + 1))).toEquiv a : ZMod (q + 1)) =
        (a.val : ZMod (q + 1))
      change (a : ZMod (q + 1)) = (a.val : ZMod (q + 1))
      apply Fin.ext
      change a.val = a.val % (q + 1)
      exact (Nat.mod_eq_of_lt a.isLt).symm
  have hleft : ((residueSubEquiv q s r).val : ZMod q) =
      (residueFinEquiv q) (residueSubEquiv q s r) := by
    exact (hfin _).symm
  rw [hleft]
  simp [residueSubEquiv, Equiv.trans_apply, sub_eq_add_neg]
  exact hfin r

noncomputable def oneResidueB2AQ (k q : ℕ) [NeZero q] :
    Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (Fin 1 → Fin q) (Fin 2) where
  wire w x r := if w = 0 then
    BitVec.ofNat k (residueSubEquiv q ((xorSum (x 0)).toNat : ZMod q) (r 0)).val
    else BitVec.ofNat k (r 0).val
  out := fun _ j => j

theorem oneResidueB2AQ_output (k q : ℕ) [NeZero q]
    (x : Fin 1 → Words 2 k) (r : Fin 1 → Fin q) (j : Fin 2) :
    (oneResidueB2AQ k q).output x r 0 j =
      if j = 0 then
        BitVec.ofNat k (residueSubEquiv q ((xorSum (x 0)).toNat : ZMod q) (r 0)).val
      else BitVec.ofNat k (r 0).val := by
  rfl

theorem oneResidueB2AQ_converts (k q : ℕ) [NeZero q] (hk : q ≤ 2 ^ k) :
    Converts q (oneResidueB2AQ k q) := by
  intro x r
  constructor
  · intro j
    rw [oneResidueB2AQ_output]
    by_cases h : j = 0
    · subst j
      simp only [if_pos, BitVec.toNat_ofNat]
      have hv : (residueSubEquiv q ((xorSum (x 0)).toNat : ZMod q) (r 0)).val < 2 ^ k :=
        (residueSubEquiv q ((xorSum (x 0)).toNat : ZMod q) (r 0)).isLt.trans_le hk
      rw [Nat.mod_eq_of_lt hv]
      exact (residueSubEquiv q ((xorSum (x 0)).toNat : ZMod q) (r 0)).isLt
    · simp only [if_neg h, BitVec.toNat_ofNat]
      have hv : (r 0).val < 2 ^ k := (r 0).isLt.trans_le hk
      rw [Nat.mod_eq_of_lt hv]
      exact (r 0).isLt
  · rw [Fin.sum_univ_two]
    simp [Gadget.output, oneResidueB2AQ]
    have hv : (residueSubEquiv q ((xorSum (x 0)).toNat : ZMod q) (r 0)).val < 2 ^ k :=
      (residueSubEquiv q ((xorSum (x 0)).toNat : ZMod q) (r 0)).isLt.trans_le hk
    have hr : (r 0).val < 2 ^ k := (r 0).isLt.trans_le hk
    simp only [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hr]
    rw [residueSubEquiv_spec q ((xorSum (x 0)).toNat : ZMod q) (r 0)]
    abel

private theorem oneResidueB2AQ_wire_sim (k q : ℕ) [NeZero q]
    (x y : Fin 1 → Words 2 k) (j : Fin 2) :
    SameDist ((oneResidueB2AQ k q).wire j x) ((oneResidueB2AQ k q).wire j y) := by
  by_cases h : j = 0
  · subst j
    change SameDist
      (fun r : Fin 1 → Fin q =>
        BitVec.ofNat k
          (residueSubEquiv q ((xorSum (x 0)).toNat : ZMod q) (r 0)).val)
      (fun r : Fin 1 → Fin q =>
        BitVec.ofNat k
          (residueSubEquiv q ((xorSum (y 0)).toNat : ZMod q) (r 0)).val)
    let s : ZMod q := (xorSum (x 0)).toNat
    let s' : ZMod q := (xorSum (y 0)).toNat
    let e : Fin q ≃ Fin q := (residueSubEquiv q s).trans (residueSubEquiv q s').symm
    apply sameDist_of_equiv (Equiv.piCongrRight (fun _ => e))
    intro r
    change BitVec.ofNat k (residueSubEquiv q s' (e (r 0))).val =
      BitVec.ofNat k (residueSubEquiv q s (r 0)).val
    simp [e, Equiv.trans_apply]
  · have hx : (oneResidueB2AQ k q).wire j x = fun r => BitVec.ofNat k (r 0).val := by
      funext r
      simp [oneResidueB2AQ, h]
    have hy : (oneResidueB2AQ k q).wire j y = fun r => BitVec.ofNat k (r 0).val := by
      funext r
      simp [oneResidueB2AQ, h]
    rw [hx, hy]

theorem oneResidueB2AQ_isPINI (k q : ℕ) [NeZero q] :
    IsPINI (oneResidueB2AQ k q) 1 := by
  apply (isPINI_one_iff_wire (oneResidueB2AQ k q)).mpr
  constructor
  · intro w
    refine ⟨∅, by simp, ?_⟩
    intro x y _
    change SameDist ((oneResidueB2AQ k q).wire w x) ((oneResidueB2AQ k q).wire w y)
    exact oneResidueB2AQ_wire_sim k q x y w
  · intro j
    intro x y _
    exact oneResidueB2AQ_wire_sim k q x y j

theorem oneResidueB2AQ_isPINI_each (k q t : ℕ) [NeZero q] :
    IsPINI (oneResidueB2AQ k q) t :=
  (oneResidueB2AQ_isPINI k q).each_order t

theorem oneResidueB2AQ_isProbingSecure (k q : ℕ) [NeZero q] (hk : q ≤ 2 ^ k) :
    IsProbingSecure (oneResidueB2AQ k q) (xorEncoding 2 k) 1 := by
  apply (oneResidueB2AQ_isPINI k q).isNI.isProbingSecure
  exact xorEncoding_isPrivate 1 k

theorem oneResidueB2AQ_residuePortCount (k q : ℕ) [NeZero q] :
    Fintype.card (Fin 1 → Fin q) = q := by
  simp

theorem oneResidueB2AQ_correct (k q : ℕ) [NeZero q] (hk : q ≤ 2 ^ k)
    (x : Fin 1 → Words 2 k) (r : Fin q) (hx : (xorSum (x 0)).toNat < q) :
    ResidueShares q ((oneResidueB2AQ k q).output x (fun _ => r) 0) ∧
      (residueEncoding 2 k q).decode ((oneResidueB2AQ k q).output x (fun _ => r) 0) = xorSum (x 0) := by
  refine ⟨(oneResidueB2AQ_converts k q hk x (fun _ => r)).1, ?_⟩
  exact (oneResidueB2AQ_converts k q hk).decode x (fun _ => r) 0 hx

theorem oneResidueB2AQ_minimum (k q : ℕ) [NeZero q] (hq : 2 < q) (hk : q ≤ 2 ^ k) :
    IsLeast {r : ℕ | ∃
      (G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (Fin r → Fin q) (Fin 2)),
      CorrectB2AQ q G ∧ IsNI G 1} 1 := by
  constructor
  · let G : Gadget (Fin 1) (Fin 1) 2 2 (BitVec k) (Fin 1 → Fin q) (Fin 2) := oneResidueB2AQ k q
    exact ⟨G, (oneResidueB2AQ_converts k q hk).correct, (oneResidueB2AQ_isPINI k q).isNI⟩
  · rintro r ⟨G, hc, hs⟩
    let R := Fin r → Fin q
    have hkpos : 1 ≤ k := by
      by_contra h
      have hz : k = 0 := by omega
      subst k
      simp at hk
      omega
    have hd := dvd_twice_card_of_isNI_b2aQ (n := 0) (t := 1) (by omega) hkpos hc hs le_rfl
    by_contra h
    have : r = 0 := by omega
    subst r
    have hd' : q ∣ 2 := by simpa [R] using hd
    have hqle : q ≤ 2 := Nat.le_of_dvd (by omega) hd'
    omega

end Masking.PINIModQ
