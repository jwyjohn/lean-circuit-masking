/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Comparison
import Masking.Explore.PINIModQ.A2B
import Masking.Gadgets.ModQ.B2A
import Masking.Security.Folklore.XorSum
import Masking.Tools.FastCheck.Circuit

/-! # Exact range of the residue addition and checks of both implementations -/

open Masking Masking.PINIModQ Masking.BCZ

namespace MaskingTest.Review.P5

example : conditionalSub 4 (0 : BitVec 3) = 0 ∧ conditionalSub 8 (7 : BitVec 3) = 7 ∧
    conditionalSub 3 (0 : BitVec 2) = 1 ∧ conditionalSub 5 (0 : BitVec 3) = 3 := by decide

example : (PINIModQ.foldM (k := 2) (N := 2) 2 0 0 2 1 [] (BuildState.empty _ _)).1 = [1] := by
  decide

private theorem at_zero {k q : ℕ} (hq : 0 < q) (fit : q < 2 ^ k) (over : 2 ^ k < 2 * q) :
    (conditionalSub q (0 : BitVec k)).toNat = 2 ^ k - q := by
  have v : (BitVec.ofNat k q).toNat = q := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt fit)
  have d := BitVec.toNat_sub_of_lt (show (0 : BitVec k) < BitVec.ofNat k q by
    rw [BitVec.lt_def, v]; exact hq)
  rw [v, show (0 : BitVec k).toNat = 0 from rfl, Nat.sub_zero] at d
  have sign : ((0 : BitVec k) - BitVec.ofNat k q).msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  simp only [conditionalSub, sign, Bool.false_eq_true, ↓reduceIte, d]

variable {n k q : ℕ} {c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n}

/-- The sum is canonical for all valid Boolean operands and all tapes. -/
def CorrectSum (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n) (q : ℕ) : Prop :=
  ∀ (x : Fin 2 → Words n k) (ρ : Words c.randCount k) (i : Fin 1), ResidueOperands q x →
    (xorSum ((c.toGadget (wordInterp k)).output x ρ i)).toNat =
      ((xorSum (x 0)).toNat + (xorSum (x 1)).toNat) % q

private theorem fits (h : CorrectSum c q) (hn : 0 < n) (hk : 0 < k) : q ≤ 2 ^ k := by
  by_contra! hq
  cases n with
  | zero => omega
  | succ m =>
    have hpow := Nat.one_lt_two_pow hk.ne'
    obtain ⟨a, ha⟩ := xorEncoding_isSurjective m k (BitVec.ofNat k (2 ^ k - 1))
    obtain ⟨b, hb⟩ := xorEncoding_isSurjective m k (BitVec.ofNat k 1)
    change xorSum a = _ at ha
    change xorSum b = _ at hb
    let x : Fin 2 → Words (m + 1) k := ![a,b]
    have hx : ResidueOperands q x := fun i => (xorSum (x i)).isLt.trans hq
    have e := h x (fun _ => 0) 0 hx
    have bound := (xorSum ((c.toGadget (wordInterp k)).output x (fun _ => 0) 0)).isLt
    rw [e, show x 0 = a from rfl, show x 1 = b from rfl, ha, hb,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k),
      Nat.mod_eq_of_lt hpow, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hq] at bound
    exact lt_irrefl _ bound

/-- Exact correctness range for the word sum followed by the sign test. -/
theorem addition_width_iff (hq : 0 < q)
    (impl : 0 < n → Implements (c.toGadget (wordInterp k)) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => conditionalSub q (s 0 + s 1))) :
    CorrectSum c q ↔ n = 0 ∨ k = 0 ∨ 2 * q ≤ 2 ^ k ∨ q = 2 ^ k := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    by_cases hk : k = 0
    · exact Or.inr (Or.inl hk)
    have le := fits h (by omega) (by omega)
    by_contra! bad
    let x : Fin 2 → Words n k := fun _ _ => 0
    have hx : ResidueOperands q x := fun _ => by
      simp only [x, xorSum_const_zero]
      exact hq
    have e := h x (fun _ => 0) 0 hx
    have val : xorSum ((c.toGadget (wordInterp k)).output x (fun _ => 0) 0) =
        conditionalSub q (xorSum (x 0) + xorSum (x 1)) := impl (by omega) x _ 0
    rw [val] at e
    simp only [x, xorSum_const_zero, add_zero, show (0 : BitVec k).toNat = 0 from rfl, Nat.zero_mod,
      at_zero hq (by omega : q < 2 ^ k) (by omega)] at e
    omega
  · rintro (rfl | rfl | fit | rfl) x ρ i hx
    · simp
    · have z : ∀ a : BitVec 0, a.toNat = 0 := fun a => Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ a.isLt)
      simp only [z, add_zero, Nat.zero_mod]
    · exact sum_correct (c := c) hq fit impl x ρ i hx
    · by_cases hn : n = 0
      · subst n
        simp
      have zero : BitVec.ofNat k (2 ^ k) = 0 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_self]
        rfl
      have val : xorSum ((c.toGadget (wordInterp k)).output x ρ i) =
          conditionalSub (2 ^ k) (xorSum (x 0) + xorSum (x 1)) := impl (by omega) x ρ i
      rw [val]
      simp [conditionalSub, zero, BitVec.toNat_add]

example (hq : 0 < q) :
    CorrectSum (addQ n k q) q ↔ n = 0 ∨ k = 0 ∨ 2 * q ≤ 2 ^ k ∨ q = 2 ^ k :=
  addition_width_iff hq (addQ_implements n k q)

example (hq : 0 < q) :
    CorrectSum (carryAddQ n k q) q ↔ n = 0 ∨ k = 0 ∨ 2 * q ≤ 2 ^ k ∨ q = 2 ^ k :=
  addition_width_iff hq (carryAddQ_implements n k q)

private def zeros {a : ℕ} (c : MaskedCircuit (wordSignature k) (Fin a) (Fin 1) n n)
    (seed : ℕ) : ℕ :=
  let row := FastCheck.execute c (wordInterp k) (fun _ _ => 0)
    (fun j => BitVec.ofNat k (seed * (j.val + 1)))
  (xorSum fun i => row.read (c.out 0 i)).toNat

#guard (List.range 4).all fun i =>
  [reduceQ 2 3 5, carryReduceQ 2 3 5, a2bQ 2 3 5].all (fun c => zeros c i == 3) &&
  [addQ 2 3 5, carryAddQ 2 3 5].all (fun c => zeros c i == 3) &&
  [0, 1, 3, 4, 8].all (fun q => zeros (addQ 2 3 q) i == 0 && zeros (a2bQ 2 3 q) i == 0) &&
  zeros (a2bQ 1 3 5) i == 0 && zeros (a2bQ 0 3 5) i == 0

#guard (carryReduceQ 2 1 1).randCount == 3

private def comparisons (n k q : ℕ) : Bool :=
  let a := addQ n k q
  let b := carryAddQ n k q
  let small := n ≤ 1 || k ≤ 1
  let gates := if small then .eq else if 8 ≤ k then .lt
    else if [2,4,6].contains k || (3 ≤ n && [5,7].contains k) then .gt else .eq
  let words := if small then .eq else if 13 ≤ k then .lt
    else if [2,4,5,6,7,8,10,11].contains k then .gt else .eq
  compare a.size b.size == gates && compare a.randCount b.randCount == words

#guard (List.range 7).all fun n =>
  (List.range 26 ++ [32, 33, 34, 64]).all fun k => [0, 2 ^ k / 2].all (comparisons n k)

#eval [(13,3329), (24,8380417)].map fun (w,p) => (p, [2,3,4,5].map fun m =>
  let a := addQ m w p
  let c := carryAddQ m w p
  let r := reduceQ m w p
  let s := carryReduceQ m w p
  let t := a2bQ m w p
  (m, (a.size, a.randCount), (c.size, c.randCount), (r.size, r.randCount),
    (s.size, s.randCount), (t.size, t.randCount)))

#eval [(12,3329), (23,8380417)].map fun (w,p) => (p, [2,3,4,5].map fun m =>
  let b := secB2A m w p
  (m, b.size, b.randCount, b.size + b.randCount + 2 * w * m))

end MaskingTest.Review.P5
