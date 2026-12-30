/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.TreeValue
public import Masking.Explore.PINIModQ.Parity
public import Masking.Explore.PINIModQ.Width

/-!
# Exact domains of the two balanced conversions

Outside the word decoder domain a sign test identifies two distinct
canonical last shares. The final two leaves are siblings for every
length at least two. Equality propagates through every ancestor.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ

variable {n k q : ℕ}

private theorem collision (large : 2^k < 2*q) (nd : ¬ 2^k ∣ q) :
    ∃ a b : BitVec k, a.toNat < q ∧ b.toNat < q ∧
      conditionalSub q a = conditionalSub q b ∧ a ≠ b := by
  let w := BitVec.ofNat k q
  have val : w.toNat = q % 2^k := BitVec.toNat_ofNat ..
  have nz : 0 < w.toNat := val.symm ▸ Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero nd)
  have fit := w.isLt
  by_cases lo : 2*w.toNat ≤ 2^k
  · have diff := BitVec.toNat_sub_of_lt (show (0 : BitVec k) < w from nz)
    rw [show (0 : BitVec k).toNat = 0 from rfl] at diff
    have sign : ((0 : BitVec k) - w).msb = true :=
      BitVec.msb_eq_true_iff_two_mul_ge.mpr (by omega)
    refine ⟨0, w, by change 0 < q; omega, by omega, ?_, fun h => ?_⟩
    · change (if ((0 : BitVec k) - w).msb then 0 else 0 - w) =
        (if (w - w).msb then w else w - w)
      rw [sign]
      simp
    rw [← h] at nz
    exact Nat.lt_irrefl _ nz
  have even : 2^k = 2*(2^k/2) := by
    cases k with
    | zero => simp at fit; omega
    | succ k => rw [pow_succ]; omega
  let b := BitVec.ofNat k (2^k/2 - 1)
  have bv : b.toNat = 2^k/2 - 1 := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  let a := b + w
  have av : a.toNat = b.toNat + w.toNat - 2^k := by
    rw [show a = b + w from rfl, BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have neg : (b - w).msb = true := by
    have := BitVec.toNat_sub_of_lt (show b < w by rw [BitVec.lt_def]; omega)
    exact BitVec.msb_eq_true_iff_two_mul_ge.mpr (by omega)
  have pos : b.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  have ne : a.toNat ≠ b.toNat := by omega
  refine ⟨a, b, by omega, by omega, ?_, fun h => ne (congrArg BitVec.toNat h)⟩
  have e : a - w = b := add_sub_cancel_right b w
  unfold conditionalSub
  change (if (a - w).msb then a else a - w) = (if (b - w).msb then b else b - w)
  simp [e, pos, neg]

private def finalShare (n : ℕ) (a : BitVec k) := List.replicate (n-1) 0 ++ [a]

private theorem same_tree {a b : BitVec k}
    (h : conditionalSub q a = conditionalSub q b) (hn : 2 ≤ n) :
    treeValue q (finalShare n a) = treeValue q (finalShare n b) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have len (c : BitVec k) : (finalShare n c).length = n := by simp [finalShare]; omega
    conv_lhs => rw [treeValue, len, dite_eq_left hn]
    conv_rhs => rw [treeValue, len, dite_eq_left hn]
    by_cases two : n = 2
    · subst n
      have leaf (c : BitVec k) : treeValue q [c] = c := by rw [treeValue]; simp
      change conditionalSub q (treeValue q [0] + treeValue q [a]) =
        conditionalSub q (treeValue q [0] + treeValue q [b])
      simpa only [leaf, zero_add] using h
    have le : n/2 ≤ (List.replicate (n-1) (0 : BitVec k)).length := by
      rw [List.length_replicate]; omega
    have sub := ih (n-n/2) (by omega) (by omega)
    simp only [finalShare, List.take_append_of_le_length le, List.drop_append_of_le_length le,
      List.drop_replicate, show n-1-n/2 = n-n/2-1 by omega] at sub ⊢
    rw [sub]

private theorem tree_sum (div : 2^k ∣ q) (xs : List (BitVec k)) : treeValue q xs = xs.sum := by
  have z : BitVec.ofNat k q = 0 :=
    BitVec.eq_of_toNat_eq ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_zero_of_dvd div))
  induction xs using treeValue.induct with
  | case1 xs h l r =>
    rw [treeValue, dite_eq_left h, l, r]
    simp [conditionalSub, z, ← List.sum_append]
  | case2 xs h => rw [treeValue, dite_eq_right h]

variable {R W : Type*} [Nonempty R] {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}

private theorem decode_domain (hq : 0 < q)
    (raw : ∀ x r i, xorSum (G.output x r i) = treeValue q (List.ofFn (x 0))) :
    (∀ x r i, ResidueShares q (x 0) →
      (xorEncoding n k).decode (G.output x r i) = (residueEncoding n k q).decode (x 0)) ↔
      n ≤ 1 ∨ 2*q ≤ 2^k ∨ 2^k ∣ q := by
  constructor
  · intro ok
    by_contra! bad
    obtain ⟨r⟩ := ‹Nonempty R›
    have as_list (ys : List (BitVec k)) (e : ys.length = n) (small : ∀ v ∈ ys, v.toNat < q) :
        treeValue q ys = BitVec.ofNat k ((ys.map BitVec.toNat).sum % q) := by
      subst n
      have v := ok (fun _ => ys.get) r 0 (fun j => small _ (ys.get_mem j))
      change xorSum _ = BitVec.ofNat k _ at v
      rw [raw, List.ofFn_get] at v
      refine v.trans ?_
      conv_rhs => rw [← List.ofFn_get ys, List.map_ofFn, List.sum_ofFn]
      rfl
    have last (a : BitVec k) (ha : a.toNat < q) : treeValue q (finalShare n a) = a := by
      let xs := finalShare n a
      have len : xs.length = n := by simp [xs, finalShare]; omega
      have eq := as_list xs len (by
        intro v hv
        rcases List.mem_append.mp hv with h | h
        · rw [List.eq_of_mem_replicate h]
          exact hq
        · rw [List.mem_singleton.mp h]
          exact ha)
      simpa [xs, finalShare, Nat.mod_eq_of_lt ha] using eq
    obtain ⟨a, b, ha, hb, e, ne⟩ := collision bad.2.1 bad.2.2
    exact ne ((last a ha).symm.trans ((same_tree e (by omega : 2 ≤ n)).trans (last b hb)))
  intro dom x r i hx
  change xorSum _ = BitVec.ofNat k _
  rw [raw]
  rcases dom with small | fit | div
  · rw [treeValue, List.length_ofFn, dite_eq_right (by omega), List.sum_ofFn]
    interval_cases n
    · simp
    · simp [Nat.mod_eq_of_lt (hx 0)]
  · have good := treeValue_represents q (List.ofFn (x 0)) hq fit (by
      intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact hx j)
    rw [List.map_ofFn, List.sum_ofFn] at good
    exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.mod_lt _ hq).trans_le (by omega))]
      exact good)
  · rw [tree_sum div, List.sum_ofFn]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sum_words, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ div]

private theorem natural_domain (hq : 0 < q)
    (raw : ∀ x r i, xorSum (G.output x r i) = treeValue q (List.ofFn (x 0))) :
    (∀ x r i, ResidueShares q (x 0) →
      (xorSum (G.output x r i)).toNat = (∑ j, (x 0 j).toNat) % q) ↔
      n ≤ 1 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k := by
  constructor
  · intro ok
    have word := (decode_domain hq raw).mp (by
      intro x r i hx
      change xorSum _ = BitVec.ofNat k _
      simp [← ok x r i hx])
    by_contra! bad
    have div := word.resolve_left (by omega) |>.resolve_left (by omega)
    have lo := Nat.le_of_dvd hq div
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    have correct : CorrectA2BQ q G := fun x r => ok x r 0
    have := correct.fit (by omega)
    omega
  intro dom x r i hx
  by_cases small : n ≤ 1
  · rw [raw, treeValue, List.length_ofFn, dite_eq_right (by omega), List.sum_ofFn]
    interval_cases n
    · simp
    · simp [Nat.mod_eq_of_lt (hx 0)]
  by_cases zero : k = 0
  · subst k
    have z (a : BitVec 0) : a.toNat = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)
    simp only [z, Finset.sum_const_zero, Nat.zero_mod]
  have eq := (decode_domain hq raw).mpr (by
    rcases dom with h | h | h | h
    · exact Or.inl h
    · contradiction
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (dvd_of_eq h.symm))) x r i hx
  change xorSum _ = BitVec.ofNat k _ at eq
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.mod_lt _ hq).trans_le (by omega))]

/-- The ordinary tree preserves the residue decoder precisely on this domain. -/
theorem recA2BQ_decode_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (ρ : Words (recA2BQ n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (xorEncoding n k).decode (((recA2BQ n k q).toGadget (wordInterp k)).output x ρ i) =
        (residueEncoding n k q).decode (x 0)) ↔
      n ≤ 1 ∨ 2*q ≤ 2^k ∨ 2^k ∣ q :=
  decode_domain hq (recA2BQ_raw n k q)

/-- The exact width condition for the natural remainder in the ordinary tree. -/
theorem recA2BQ_width_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (ρ : Words (recA2BQ n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (xorSum (((recA2BQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
        (∑ j, (x 0 j).toNat) % q) ↔
      n ≤ 1 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k :=
  natural_domain hq (recA2BQ_raw n k q)

/-- The registered interval tree preserves the residue decoder precisely on this domain. -/
theorem robustRecA2BQ_decode_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (ρ : Words (robustRecA2BQ n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (xorEncoding n k).decode
        (((robustRecA2BQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i) =
        (residueEncoding n k q).decode (x 0)) ↔
      n ≤ 1 ∨ 2*q ≤ 2^k ∨ 2^k ∣ q :=
  decode_domain hq (robustRecA2BQ_raw n k q)

/-- The exact width condition for the natural remainder in the registered interval tree. -/
theorem robustRecA2BQ_width_iff (n k q : ℕ) (hq : 0 < q) :
    (∀ (x : Fin 1 → Words n k) (ρ : Words (robustRecA2BQ n k q).randCount k) (i : Fin 1),
      ResidueShares q (x 0) →
      (xorSum (((robustRecA2BQ n k q).toGadget (regInterp (wordInterp k))).output x ρ i)).toNat =
        (∑ j, (x 0 j).toNat) % q) ↔
      n ≤ 1 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k :=
  natural_domain hq (robustRecA2BQ_raw n k q)

end Masking.PINIModQ
