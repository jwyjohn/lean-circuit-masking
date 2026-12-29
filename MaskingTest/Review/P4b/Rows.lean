/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.RowRefresh

/-! # Exact endpoints of each pair mask and reads in two consecutive refreshes -/

open Masking Masking.PINIJoined Cslib.Circuits

namespace MaskingTest.Review.P4b

example : pairOffset 2 0 2 = 1 := by decide

private def checkRows (n : ℕ) : Bool :=
  let p := n * (n - 1) / 2
  let base := randId 1 n 0
  let body : BuildM (wordSignature 4) (1 * n + 2 * p) (List (List WireId)) := do
    let xs ← rowRefreshM base (shareIds n 0)
    let ys ← rowRefreshM base xs
    pure [ys]
  let c := MaskedCircuit.build 1 n n 1 (2 * p) body
  let actual := c.program.foldl (fun acc ln =>
    let ports := (List.ofFn ln.wires).filterMap fun w => match w with
      | .input i => if base ≤ i.val then some (i.val - base) else none
      | .gate _ => none
    ports :: acc) []
  let expected := (List.range 2).flatMap fun layer =>
    (List.range n).flatMap fun i =>
      (iswPairs n).zipIdx.filterMap fun (e, q) =>
        if i == e.1 || i == e.2 then some [layer * p + q] else none
  MaskedCircuit.buildOk 1 n n 1 (2 * p) body && actual.reverse == expected &&
    (List.range (2 * p)).all (fun q => actual.flatten.count q == 2)

#guard (List.range 10).all checkRows

/-- Exactly the distinct endpoints below n give an offset in the allocated block. -/
theorem pairOffset_lt_iff (n i j : ℕ) :
    pairOffset n i j < n * (n - 1) / 2 ↔ i < n ∧ j < n ∧ i ≠ j := by
  rw [← CGV.pairs_length, pairOffset, List.idxOf_lt_length_iff, ISW.mem_pairs]
  omega

/-- Each allocated offset occurs at exactly the two orientations of a single pair. -/
theorem pairOffset_fibre (n q : ℕ) (hq : q < n * (n - 1) / 2) :
    ∃ a b : ℕ, a < b ∧ b < n ∧ ∀ i j : ℕ,
      pairOffset n i j = q ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  rw [← CGV.pairs_length] at hq
  rcases e : (iswPairs n)[q] with ⟨a, b⟩
  have mem := List.getElem_mem (l := iswPairs n) hq
  have idx := (CGV.pairs_nodup n).idxOf_getElem q hq
  rw [e] at mem idx
  obtain ⟨hab, hbn⟩ := ISW.mem_pairs.mp mem
  refine ⟨a, b, hab, hbn, fun i j => ?_⟩
  rw [pairOffset]
  constructor
  · intro h
    have he := List.getElem_idxOf (h.trans_lt hq)
    simp only [h, e, Prod.mk.injEq] at he
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rwa [min_eq_left hab.le, max_eq_right hab.le]
    · rwa [min_eq_right hab.le, max_eq_left hab.le]

end MaskingTest.Review.P4b
