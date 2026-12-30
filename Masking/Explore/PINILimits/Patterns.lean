/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.ShareGates

/-!
# Counting all attainable low-bit patterns

At full order each low-bit pattern in the output tail contributes a
disjoint set of high-bit tuples. Count them on the live tape. The same
count strengthens both the random word bound and the binary gate bound.
-/

@[expose] public section

namespace Masking.PINILimits.PortCount

open MixedPINI

variable {n k : ℕ} (c : UnaryCircuit n k)

/-- Low bits of the last n outputs attainable on the zero sharing. -/
def patterns : Finset (Fin n → Bool) :=
  Finset.univ.image fun r i => par (y c r i.succ)

/-- Number of live words forced by the observed patterns at full order. -/
def patternLower := n - (n - Nat.clog 2 (patterns c).card) / k

/-- A single pattern recovers the bound that ignores low-bit variation. -/
theorem patternLower_le :
    n - n/k ≤ patternLower c ∧ patternLower c ≤ n := by
  exact ⟨Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.sub_le _ _)) _,Nat.sub_le _ _⟩

/-- More than the remaining bit capacity of the old bound forces another word. -/
theorem patternLower_gt (hk : 1 ≤ k) :
    n - n/k < patternLower c ↔ 2^(n%k) < (patterns c).card := by
  have p : Nat.clog 2 (patterns c).card ≤ n :=
    Nat.clog_le_of_le_pow (by simpa using Finset.card_le_univ (patterns c))
  have h := Nat.mod_add_div n k
  have d : n/k ≤ n := Nat.div_le_self _ _
  rw [← not_le,← not_le (a := (patterns c).card),← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  unfold patternLower
  rw [show n - (n - Nat.clog 2 (patterns c).card) / k ≤ n - n/k ↔
    n/k ≤ (n - Nat.clog 2 (patterns c).card) / k by omega,
    Nat.le_div_iff_mul_le hk,Nat.mul_comm (n/k)]
  omega

/-- Exact count of the attainable tails under the parity law. -/
theorem support_card (hk : 1 ≤ k) (he : EvenInvariant fun r (i : Fin n) => y c r i.succ) :
    (Finset.univ.image fun r (i : Fin n) => y c r i.succ).card =
      (patterns c).card * (2^(k-1))^n := by
  let f (r : Fin c.randCount → BitVec k) (i : Fin n) := y c r i.succ
  let low (u : Fin n → BitVec k) (i : Fin n) := par (u i)
  have e : Finset.univ.image f = Finset.univ.filter fun u => low u ∈ patterns c := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro hu
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨r,hr,rfl⟩
    intro hu
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hu
    have eq : count f (f r) = count f u := he _ _ (congrFun hr)
    have pos : 0 < count f (f r) := Finset.card_pos.mpr
      ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (eq ▸ pos : 0 < count f u)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mp ht⟩
  change (Finset.univ.image f).card = _
  rw [e,← Finset.sum_card_fiberwise_eq_card_filter]
  have a (b : Fin n → Bool) : (Finset.univ.filter fun u => low u = b).card = (2^(k-1))^n := by
    have s : (Finset.univ.filter fun u => low u = b) =
        Fintype.piFinset fun j => Finset.univ.filter fun w : BitVec k => par w = b j := by
      ext u
      simp [Fintype.mem_piFinset,funext_iff,low]
    rw [s,Fintype.card_piFinset]
    simp [card_filter_par hk]
  simp only [a,Finset.sum_const,smul_eq_mul]

/-- For every full-order parity law the pattern count bounds the live tape. -/
theorem patterns_live (hk : 1 ≤ k) (he : EvenInvariant fun r (i : Fin n) => y c r i.succ) :
    patternLower c ≤ (live c).card := by
  let lift (s : ↥(live c) → BitVec k) (i : Fin c.randCount) :=
    if hi : i ∈ live c then s ⟨i,hi⟩ else 0
  let f (r : Fin c.randCount → BitVec k) (i : Fin n) := y c r i.succ
  have sub : Finset.univ.image f ⊆ Finset.univ.image (f ∘ lift) := by
    intro u hu
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu
    let s (i : ↥(live c)) := t i
    have e : y c (lift s) = y c t := agree c _ _ _ (fun i hi => dite_eq_left hi)
    exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,funext fun i => congrFun e i.succ⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_univ,Fintype.card_fun,card_word,Fintype.card_coe] at le
  unfold f at le
  rw [support_card c hk he,← pow_mul,← pow_mul] at le
  have pos : 0 < (patterns c).card := Finset.card_pos.mpr
    ⟨_,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  have e : (k-1)*n ≤ k*(live c).card :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_left _ pos).trans le)
  have b : Nat.clog 2 (patterns c).card ≤ k*(live c).card - (k-1)*n := by
    apply Nat.clog_le_of_le_pow
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^((k-1)*n))
    rwa [← pow_add,Nat.sub_add_cancel e]
  have heq : (k-1)*n+n = k*n := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  unfold patternLower
  rw [tsub_le_iff_tsub_le,Nat.le_div_iff_mul_le hk,Nat.mul_comm (n - _),Nat.mul_sub]
  omega

/-- Both directions obey the refined random word and binary gate bounds. -/
theorem pattern_bounds (hk : 2 ≤ k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (n+1) (BitVec k))
        (xorEncoding (n+1) k) (fun s => s) ∨
      Implements (c.toGadget (wordInterp k)) (xorEncoding (n+1) k)
        (addEncoding (n+1) (BitVec k)) (fun s => s))
    (hp : IsPINI (c.toGadget (wordInterp k)) n) :
    patternLower c ≤ c.randCount ∧ n + patternLower c ≤ c.countOps binary := by
  have he : EvenInvariant fun r (i : Fin n) => y c r i.succ :=
    hc.elim (fun h => evenInvariant_outputs_a2b h hp 0) (fun h => evenInvariant_outputs_b2a h hp 0)
  have le := patterns_live c (by omega) he
  have hv := (parity c hk he).1
  refine ⟨le.trans (by simpa using Finset.card_le_univ (live c)),
    (Nat.add_le_add_left le n).trans ?_⟩
  rcases hc with h | h
  · exact connected c (by omega) (addEncoding_fixesShare _ (BitVec k))
      (xorEncoding_fixesShare _ _) hw h hv
  · exact connected c (by omega) (xorEncoding_fixesShare _ _)
      (addEncoding_fixesShare _ (BitVec k)) hw h hv

end Masking.PINILimits.PortCount
