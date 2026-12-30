/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredWord
import Masking.Explore.PINIModQ.ToWord

/-! # Exact domains for the full registered tree and the ordinary word conversion -/

namespace MaskingTest.Review.P5c
open Masking Masking.PINIModQ Masking.BCZ Masking.PINIConv

private theorem cast_val {n k q h : ℕ} {as bs : List (Fin n)} (e : as = bs)
    (v : RegTree.Node k q as h) :
    (e ▸ v : RegTree.Node k q bs h).val = v.val := by subst bs; rfl

private theorem subtree {n k q : ℕ} (x : Words n k) (h : ℕ) (ls : List (Fin n))
    (lo : 2^h ≤ 2*ls.length) (hi : ls.length ≤ 2^h) :
    (RegTree.build k q h ls lo hi).val x = treeValue q (ls.map x) := by
  induction h generalizing ls with
  | zero =>
    cases ls with
    | nil => simp at lo
    | cons j js =>
      obtain rfl : js = [] := by simpa using hi
      rw [treeValue]
      simp [RegTree.build, RegTree.leaf]
  | succ h ih =>
    dsimp only [RegTree.build, Nat.recAux]
    split
    · rename_i one
      cases ls with
      | nil => simp at one
      | cons j js =>
        obtain rfl : js = [] := by simpa using one
        rw [treeValue]
        simp [RegTree.leaf]
    · have hl : 2 ≤ ls.length := by have := Nat.two_pow_pos (h+1); omega
      have hn : n ≠ 0 := by have := (ls[0]).isLt; omega
      rw [cast_val]
      simp only [RegTree.join, RegSum.combine, ite_eq_right hn]
      conv_rhs => rw [treeValue, List.length_map, dite_eq_left hl, ← List.map_take, ← List.map_drop]
      exact congrArg (conditionalSub q) (congrArg₂ (· + ·) (ih _ _ _) (ih _ _ _))

/-- The full registered tree computes the same word as the interval tree on all tapes. -/
theorem robustA2BQ_raw (n k q : ℕ) (x : Fin 1 → Words n k)
    (r : Words (robustA2BQ n k q).randCount k) (i : Fin 1) :
    xorSum (((robustA2BQ n k q).toGadget (regInterp (wordInterp k))).output x r i) =
      treeValue q (List.ofFn (x 0)) := by
  let a := RegTree.root n k q
  refine (congrArg xorSum (a.box.stage.output x r i)).trans ((a.box.correct x r i).trans ?_)
  dsimp only [a]
  rw [RegTree.root]
  split
  · subst n
    rw [treeValue]
    simp
  · rw [subtree, List.ofFn_eq_map]

/-- The ordinary conversion to word addition retains the exact decoded tree value. -/
theorem toWord_raw (n k q : ℕ) (x : Fin 1 → Words n k)
    (r : Words (toWord n k q).randCount k) (i : Fin 1) :
    (∑ j, ((toWord n k q).toGadget (wordInterp k)).output x r i j) =
      treeValue q (List.ofFn (x 0)) := by
  unfold PINIModQ.toWord at r ⊢
  rw [seq_output]
  let z := seqRand (recB2A n k) (recA2BQ n k q) r
  let y := ((recA2BQ n k q).toGadget (wordInterp k)).output x z.1
  exact (recB2A_implements n k y z.2 i).trans (recA2BQ_raw n k q x z.1 i)

/-- The full registered tree and the ordinary word conversion share the natural domain. -/
theorem natural_domains (n k q : ℕ) (hq : 0 < q) :
    let P := n ≤ 1 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k
    (CorrectA2BQ q ((robustA2BQ n k q).toGadget (regInterp (wordInterp k))) ↔ P) ∧
    ((∀ x r i, ResidueShares q (x 0) →
      (∑ j, ((toWord n k q).toGadget (wordInterp k)).output x r i j).toNat =
        (∑ j, (x 0 j).toNat) % q) ↔ P) := by
  constructor
  · simpa only [CorrectA2BQ, robustA2BQ_raw, recA2BQ_raw, forall_const] using
      recA2BQ_width_iff n k q hq
  · simpa only [toWord_raw, robustToWord_raw, forall_const] using robustToWord_width_iff n k q hq

/-- Both word decoders may agree even when the natural remainder does not fit. -/
theorem word_domains (n k q : ℕ) (hq : 0 < q) :
    let P := n ≤ 1 ∨ 2*q ≤ 2^k ∨ 2^k ∣ q
    ((∀ x r i, ResidueShares q (x 0) →
      xorSum (((robustA2BQ n k q).toGadget (regInterp (wordInterp k))).output x r i) =
        (residueEncoding n k q).decode (x 0)) ↔ P) ∧
    ((∀ x r i, ResidueShares q (x 0) →
      (∑ j, ((toWord n k q).toGadget (wordInterp k)).output x r i j) =
        (residueEncoding n k q).decode (x 0)) ↔ P) := by
  constructor
  · simpa only [xorEncoding, robustA2BQ_raw, recA2BQ_raw, forall_const] using
      recA2BQ_decode_iff n k q hq
  · simpa only [addEncoding, toWord_raw, robustToWord_raw, forall_const] using
      robustToWord_decode_iff n k q hq

end MaskingTest.Review.P5c
