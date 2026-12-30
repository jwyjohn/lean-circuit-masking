/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.Modulus
import MaskingTest.Review.P5c.Domains

/-! # Exact natural remainder domains of the two modular addition networks -/

namespace MaskingTest.Review.P4d
open Masking Masking.PINIModQ Masking.PINIJoined Masking.PINIMixed Masking.BCZ

variable {k q n : ℕ}

example : conditionalSub 5 (treeValue 5 [0#3,0] + treeValue 5 [0#3,0]) = 1 := by
  have leaf : treeValue 5 [0#3] = 0 := by rw [treeValue]; simp
  rw [treeValue]
  change conditionalSub 5 (conditionalSub 5 (treeValue 5 [0#3] + treeValue 5 [0#3]) +
    conditionalSub 5 (treeValue 5 [0#3] + treeValue 5 [0#3])) = 1
  rw [leaf]
  decide

private theorem endpoints (hk : 0 < k) (hs : q < 2^k) (hl : 2^k < 2*q)
    (z : BitVec k) :
    ((conditionalSub q z).toNat = 0 → z = BitVec.ofNat k q) ∧
    ((conditionalSub q z).toNat = q-1 → z = BitVec.ofNat k (q-1)) := by
  have even : 2^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have v := (BitVec.toNat_ofNat q k).trans (Nat.mod_eq_of_lt hs)
  have u := (BitVec.toNat_ofNat (q-1) k).trans (Nat.mod_eq_of_lt (by omega))
  have hz := z.isLt
  constructor
  · intro h
    by_cases lt : z.toNat < q
    · have := (conditionalSub_gap hs hl z lt).1
      omega
    have s := BitVec.toNat_sub_of_le (show BitVec.ofNat k q ≤ z by
      rw [BitVec.le_def, v]; omega)
    apply BitVec.eq_of_toNat_eq
    simp only [conditionalSub, BitVec.msb_eq_true_iff_two_mul_ge] at h
    split at h <;> omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [conditionalSub, BitVec.msb_eq_true_iff_two_mul_ge] at h
    split at h <;> omega

private theorem sign_width (hk : 0 < k) (hq : 0 < q) (f : ℕ → BitVec k)
    (test : ∀ a b, a < q → b < q → a < 2^k → b < 2^k →
      (conditionalSub q (f a + f b)).toNat = (a+b)%q) :
    2*q ≤ 2^k ∨ q = 2^k := by
  have fit : q ≤ 2^k := by
    by_contra! h
    have pos : 1 < 2^k := Nat.one_lt_two_pow hk.ne'
    have e := test (2^k-1) 1 (by omega) (by omega) (by omega) pos
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt h] at e
    exact (Nat.ne_of_lt (BitVec.isLt _)) e
  by_contra! gap
  have small : q < 2^k := by omega
  have step (i : ℕ) (hi : i < q) :
      f ((i+1)%q) = f i + BitVec.ofNat k 1 := by
    let b := q-1-i
    have hb : b < q := by unfold b; omega
    have hm := Nat.mod_lt (i+1) hq
    have x := test i b hi hb (by omega) (by omega)
    have y := test ((i+1)%q) b hm hb (by omega) (by omega)
    rw [show i+b = q-1 by unfold b; omega, Nat.mod_eq_of_lt (by omega)] at x
    rw [Nat.mod_add_mod, show i+1+b = q by unfold b; omega, Nat.mod_self] at y
    have u := (endpoints hk small gap.1 _).2 x
    have v := (endpoints hk small gap.1 _).1 y
    apply add_right_cancel (b := f b)
    rw [v, add_right_comm, u, ← BitVec.ofNat_add, Nat.sub_add_cancel hq]
  have cycle (i : ℕ) (hi : i ≤ q) :
      f (i%q) = f 0 + BitVec.ofNat k i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := ih (by omega)
      rw [Nat.mod_eq_of_lt (by omega : i < q)] at e
      rw [step i (by omega), e, add_assoc, ← BitVec.ofNat_add]
  have e := cycle q le_rfl
  rw [Nat.mod_self] at e
  have eq : BitVec.ofNat k q = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
  have := (BitVec.toNat_ofNat q k).trans (Nat.mod_eq_of_lt small)
  rw [eq] at this
  change 0 = q at this
  omega

private theorem composite_domain {R S W U : Type*} [Nonempty R] [Nonempty S]
    (A : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W)
    (C : Gadget (Fin 2) (Fin 1) n n (BitVec k) S U)
    (hq : 0 < q) (ha : n ≤ 1 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k → FromResidues q A)
    (hc : 0 < n → Implements C (xorEncoding n k) (xorEncoding n k)
      (fun s _ => conditionalSub q (s 0 + s 1))) :
    AddsResidues q (C.comp ((A.par A).comapOutputs pairIdx)) ↔
      n = 0 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k := by
  constructor
  · intro good
    by_cases hz : n = 0
    · exact .inl hz
    by_cases hw : k = 0
    · exact .inr (.inl hw)
    right
    right
    obtain ⟨r⟩ := ‹Nonempty R›
    obtain ⟨s⟩ := ‹Nonempty S›
    cases n with
    | zero => contradiction
    | succ n =>
      let x (i : ℕ) : Words (n+1) k := Fin.cons (BitVec.ofNat k i) 0
      have valid (i : ℕ) (hi : i < q) (hw : i < 2^k) : ResidueShares q (x i) := by
        intro j
        cases j using Fin.cases <;> simp [x, Nat.mod_eq_of_lt hw, hi, hq]
      have value (i : ℕ) (hi : i < 2^k) : (∑ j, (x i j).toNat) = i := by
        simp [x, Fin.sum_univ_succ, Nat.mod_eq_of_lt hi]
      let f (i : ℕ) := xorSum (A.output (fun _ => x i) r 0)
      refine sign_width (by omega) hq f ?_
      intro a b h₁ h₂ u v
      let z := Sum.elim (fun _ : Fin 1 => x a) (fun _ : Fin 1 => x b)
      have e := good z ((r,r),s) 0 (valid a h₁ u) (valid b h₂ v)
      let y := ((A.par A).comapOutputs pairIdx).output z (r,r)
      change (xorSum (C.output y s 0)).toNat =
        ((∑ j, (x a j).toNat) + ∑ j, (x b j).toNat) % q at e
      rw [value a u, value b v] at e
      have out : xorSum (C.output y s 0) = conditionalSub q (f a + f b) :=
        hc (by omega) y s 0
      exact (congrArg BitVec.toNat out.symm).trans e
  · intro h
    exact addsResidues_of_cells hq (ha (by omega)) ((addition_width_iff hq hc).mpr h)

/-- The two modular networks have exactly the same natural correctness domain as the adder. -/
theorem residue_paths_iff (n k q : ℕ) (hq : 0 < q) :
    let a := (recA2BQ n k q).toGadget (wordInterp k)
    let c := (addQ n k q).toGadget (wordInterp k)
    let u := (robustA2BQ n k q).toGadget (regInterp (wordInterp k))
    let v := (robustAddQ n k q).toGadget (regInterp (wordInterp k))
    let P := n = 0 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k
    (AddsResidues q (c.comp ((a.par a).comapOutputs pairIdx)) ↔ P) ∧
    (AddsResidues q (v.comp ((u.par u).comapOutputs pairIdx)) ↔ P) :=
  ⟨composite_domain _ _ hq (recA2BQ_width_iff n k q hq).mpr (addQ_implements n k q),
   composite_domain _ _ hq (by
     intro h x r i hx
     rw [Subsingleton.elim i 0]
     exact (P5c.natural_domains n k q hq).1.mpr h x r hx) (robustAddQ_implements n k q)⟩

end MaskingTest.Review.P4d
