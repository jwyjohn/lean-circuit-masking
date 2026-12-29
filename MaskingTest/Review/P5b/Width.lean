/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Review.P5b.Tree
import Masking.LowerBounds.AndCount.Words

/-! # Exact width conditions for the two balanced conversion identities -/

namespace MaskingTest.Review.P5b

open Masking Masking.PINIModQ Masking.BCZ

variable {n k q : ℕ}

private theorem pair {w : BitVec k} (hw : w = BitVec.ofNat k q)
    (over : 2 ^ k < 2 * q) (nz : 0 < w.toNat) :
    ∃ a b : BitVec k, a.toNat < q ∧ b.toNat < q ∧ a ≠ b ∧
      conditionalSub q a = conditionalSub q b := by
  have fit := w.isLt
  have le : w.toNat ≤ q := by rw [hw, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  by_cases small : 2 * w.toNat ≤ 2 ^ k
  · have d := BitVec.toNat_sub_of_lt (show (0 : BitVec k) < w from nz)
    rw [show (0 : BitVec k).toNat = 0 from rfl] at d
    have sign := BitVec.msb_eq_true_iff_two_mul_ge.mpr
      (show 2 ^ k ≤ 2 * ((0 : BitVec k) - w).toNat by omega)
    refine ⟨0, w, by change 0 < q; omega, by omega, fun e => ?_, ?_⟩
    · rw [← e] at nz
      exact Nat.lt_irrefl _ nz
    · simp only [conditionalSub, ← hw, sign, ↓reduceIte, sub_self]
      simp
  have even : 2 ^ k = 2 * (2 ^ k / 2) := by
    cases k with
    | zero => simp at fit; omega
    | succ k => rw [pow_succ]; omega
  let a := BitVec.ofNat k (w.toNat - 2 ^ k / 2 - 1)
  let b := BitVec.ofNat k (2 ^ k / 2 - 1)
  have va : a.toNat = w.toNat - 2 ^ k / 2 - 1 :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have vb : b.toNat = 2 ^ k / 2 - 1 :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have da := BitVec.toNat_sub_of_lt (show a < w by rw [BitVec.lt_def]; omega)
  have db := BitVec.toNat_sub_of_lt (show b < w by rw [BitVec.lt_def]; omega)
  have sa : (a - w).msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  have sb : (b - w).msb = true := BitVec.msb_eq_true_iff_two_mul_ge.mpr (by omega)
  have e : a - w = b := BitVec.eq_of_toNat_eq (by omega)
  refine ⟨a, b, by omega, by omega, fun h => ?_, ?_⟩
  · have := congrArg BitVec.toNat h
    omega
  · simp only [conditionalSub, ← hw, sa, sb, Bool.false_eq_true, ↓reduceIte]
    exact e

private def lastList (n : ℕ) (a : BitVec k) := List.replicate (n - 1) 0 ++ [a]

private theorem same_last {a b : BitVec k} (e : conditionalSub q a = conditionalSub q b)
    (hn : 2 ≤ n) : treeValue q (lastList n a) = treeValue q (lastList n b) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have len (v : BitVec k) : (lastList n v).length = n := by simp [lastList]; omega
    conv_lhs => rw [treeValue, len, dite_eq_left hn]
    conv_rhs => rw [treeValue, len, dite_eq_left hn]
    have le : n / 2 ≤ (List.replicate (n - 1) (0 : BitVec k)).length := by
      rw [List.length_replicate]; omega
    simp only [lastList, List.take_append_of_le_length le, List.drop_append_of_le_length le,
      List.drop_replicate, show n - 1 - n / 2 = n - n / 2 - 1 by omega]
    by_cases h : n = 2
    · subst n
      have one (v : BitVec k) : treeValue q [v] = v := by rw [treeValue]; simp
      change conditionalSub q (treeValue q [0] + treeValue q [a]) =
        conditionalSub q (treeValue q [0] + treeValue q [b])
      rw [one, one, one, zero_add, zero_add, e]
    exact congrArg (fun v => conditionalSub q
      (treeValue q ((List.replicate (n - 1) 0).take (n / 2)) + v))
      (ih (n - n / 2) (by omega) (by omega))

private theorem identity (div : 2 ^ k ∣ q) (xs : List (BitVec k)) :
    treeValue q xs = xs.sum := by
  have z : BitVec.ofNat k q = 0 := BitVec.eq_of_toNat_eq
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_zero_of_dvd div))
  induction xs using treeValue.induct with
  | case1 xs h left right =>
    rw [treeValue, dite_eq_left h, left, right]
    simp [conditionalSub, z, ← List.sum_append]
  | case2 xs h => rw [treeValue, dite_eq_right h]

private theorem as_list
    (good : ∀ (x : Fin 1 → Words n k) (ρ : Words (recA2BQ n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (xorEncoding n k).decode (((recA2BQ n k q).toGadget (wordInterp k)).output x ρ i) =
        (residueEncoding n k q).decode (x 0))
    (xs : List (BitVec k)) (len : xs.length = n) (hx : ∀ x ∈ xs, x.toNat < q) :
    treeValue q xs = BitVec.ofNat k ((xs.map BitVec.toNat).sum % q) := by
  subst n
  have h := good (fun _ => xs.get) (fun _ => 0) 0 (fun j => hx _ (List.get_mem xs j))
  unfold xorEncoding residueEncoding at h
  dsimp only at h
  rw [recA2BQ_raw, List.ofFn_get] at h
  refine h.trans ?_
  conv_rhs => rw [← List.ofFn_get xs, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Exact domain of the word decoder identity. The remainder can be wider than a word. -/
theorem recA2BQ_decode_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (ρ : Words (recA2BQ n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (xorEncoding n k).decode (((recA2BQ n k q).toGadget (wordInterp k)).output x ρ i) =
        (residueEncoding n k q).decode (x 0)) ↔
      n ≤ 1 ∨ 2 * q ≤ 2 ^ k ∨ 2 ^ k ∣ q := by
  constructor
  · intro good
    by_contra! bad
    have last (a : BitVec k) (ha : a.toNat < q) : treeValue q (lastList n a) = a := by
      have h := as_list good (lastList n a) (by simp [lastList]; omega) (by
        intro v hv
        rcases List.mem_append.mp hv with h | h
        · rw [List.eq_of_mem_replicate h]
          exact hq
        · rw [List.mem_singleton.mp h]
          exact ha)
      simpa [lastList, Nat.mod_eq_of_lt ha] using h
    have nz : 0 < (BitVec.ofNat k q).toNat := by
      rw [BitVec.toNat_ofNat]
      exact Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero bad.2.2)
    obtain ⟨a, b, ha, hb, ne, e⟩ := pair rfl bad.2.1 nz
    exact ne ((last a ha).symm.trans ((same_last e (by omega : 2 ≤ n)).trans (last b hb)))
  rintro (small | fit | div) x ρ i hx
  · change xorSum _ = BitVec.ofNat k _
    rw [recA2BQ_raw, treeValue, List.length_ofFn, dite_eq_right (by omega), List.sum_ofFn]
    interval_cases n
    · simp
    · simp [Nat.mod_eq_of_lt (hx 0)]
  · exact recA2BQ_correct n k q hq fit x ρ i hx
  · change xorSum _ = BitVec.ofNat k _
    rw [recA2BQ_raw, identity div, List.sum_ofFn]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sum_words, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ div]

private theorem sum_fits (hn : 2 ≤ n) (hk : k ≠ 0)
    (h : ∀ x : Words n k, ResidueShares q x → (∑ j, (x j).toNat) % q < 2 ^ k) :
    q ≤ 2 ^ k := by
  by_contra! over
  let xs := BitVec.ofNat k (2 ^ k - 1) :: BitVec.ofNat k 1 :: List.replicate (n - 2) 0
  have len : xs.length = n := by simp [xs]; omega
  have bound : ∀ ys : List (BitVec k), ys.length = n →
      (ys.map BitVec.toNat).sum % q < 2 ^ k := by
    rintro ys rfl
    have small := h ys.get (fun j => (ys.get j).isLt.trans over)
    conv_lhs => rw [← List.ofFn_get ys, List.map_ofFn, List.sum_ofFn]
    exact small
  have pos := Nat.one_lt_two_pow hk
  have p := bound xs len
  simp [xs, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), Nat.mod_eq_of_lt pos,
    Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ k), Nat.mod_eq_of_lt over] at p

/-- Exact domain of natural remainder correctness for all canonical inputs. -/
theorem recA2BQ_width_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (ρ : Words (recA2BQ n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (xorSum (((recA2BQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
        (∑ j, (x 0 j).toNat) % q) ↔
      n ≤ 1 ∨ k = 0 ∨ 2 * q ≤ 2 ^ k ∨ q = 2 ^ k := by
  constructor
  · intro h
    have word := (recA2BQ_decode_iff n k q hq).mp (by
      intro x ρ i hx
      change xorSum _ = BitVec.ofNat k _
      simp [← h x ρ i hx])
    by_contra! bad
    have fit := sum_fits (by omega : 2 ≤ n) bad.2.1 (q := q) (fun x hx => by
      have e := h (fun _ => x) (fun _ => 0) 0 hx
      exact e.symm.trans_lt (BitVec.isLt _))
    have lower := Nat.le_of_dvd hq (word.resolve_left (by omega) |>.resolve_left (by omega))
    omega
  rintro (small | rfl | fit | rfl) x ρ i hx
  · rw [recA2BQ_raw, treeValue, List.length_ofFn, dite_eq_right (by omega), List.sum_ofFn]
    interval_cases n
    · simp
    · simp [Nat.mod_eq_of_lt (hx 0)]
  · have zero (a : BitVec 0) : a.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)
    simp only [zero, Finset.sum_const_zero, Nat.zero_mod]
  · exact recA2BQ_toNat n k q hq fit x ρ i hx
  · rw [recA2BQ_raw, identity dvd_rfl, List.sum_ofFn, toNat_sum_words]

end MaskingTest.Review.P5b
