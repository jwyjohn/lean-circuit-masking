/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.CompactComparison
import Masking.Explore.PINIConv.B2ACost
import Masking.Explore.PINIConv.B2ASecurity
import Masking.Explore.PINIMixed.Flat

/-! # Both prefix adders against the carry circuit and a realized conversion circuit -/

open Masking Masking.PINIConv Masking.PINIJoined Masking.PINIMixed

namespace MaskingTest.Review.P4b

private def boundaries (n k : ℕ) : Bool :=
  let a := ksPiniAdd n k
  let b := compactAdd n k
  let c := carryAdd n k
  let core := compactCore n k
  let r := ksRounds k
  let p := n * (n - 1) / 2
  core.size == 6 * n ^ 2 + n + (r - 1) * (7 * n ^ 2 - 2 * n) &&
    core.randCount == (3 * r - 1) * p &&
    decide (a.size < c.size ↔ 2 ≤ n ∧ (k = 9 ∨ k = 11 ∧ n = 2 ∨ 12 ≤ k)) &&
    decide (b.size < c.size ↔ 2 ≤ n ∧ 8 ≤ k) &&
    decide (a.randCount < c.randCount ↔ 2 ≤ n ∧ 13 ≤ k) &&
    decide (b.randCount < c.randCount ↔ 2 ≤ n ∧ 13 ≤ k) &&
    [a, b].all fun d =>
      let rev := ksCgvA2B n k
      [0, 1, (ksB2A n k).randCount].all fun words =>
        decide (d.randCount < 2 * words + rev.randCount ↔ 2 ≤ n ∨ 0 < words)

#guard (List.range 7).all fun n =>
  ((List.range 19) ++ [32, 33, 34, 64]).all (boundaries n)

example : (ksPiniAdd 1 2).randCount = 0 ∧ (compactAdd 1 2).randCount = 0 ∧
    2 * 1 + (ksCgvA2B 1 2).randCount = 2 := by decide

example : (ksPiniAdd 2 1).size = 2 ∧ (compactAdd 2 1).size = 2 ∧
    (ksPiniAdd 2 1).randCount = 0 ∧ (compactAdd 3 1).randCount = 0 := by decide

/-- One circuit realizes the comparison for any complete PINI B2A and the fixed prefix A2B. -/
theorem prefix_path {n k : ℕ} (B : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hw : B.WellFormed) (hc : B.Complete) (hi : (Conv.ofCircuit B).IsB2A)
    (hp : IsPINI (B.toGadget (wordInterp k)) (n - 1)) :
    ∃ c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n,
      c.WellFormed ∧ c.size = 2 * B.size + n + (ksCgvA2B n k).size ∧
      c.randCount = 2 * B.randCount + (ksCgvA2B n k).randCount ∧
      (∀ t, IsPINI (c.toGadget (wordInterp k)) t) ∧
      Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
        (fun s _ => s 0 + s 1) ∧
      ∀ d ∈ [ksPiniAdd n k, compactAdd n k], d.size < c.size ∧ d.randCount ≤ c.randCount ∧
        (d.randCount < c.randCount ↔ 2 ≤ n ∨ 0 < B.randCount) := by
  obtain ⟨c, w, g, r, p, i⟩ := exists_convAdder_circuit hw hc (ksCgvA2B_wellFormed n k)
    (ksCgvA2B_complete n k) hi (ksCgvA2B_implements n k) hp (ksCgvA2B_isPINI n k (n - 1))
  refine ⟨c, w, g, r, p.each_order, i, fun d hd => ?_⟩
  rw [g, r]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ksPiniAdd_vs_conversion n k _ _
  · exact compactAdd_vs_conversion n k _ _

example (n k : ℕ) :
    ∃ c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n,
      (∀ t, IsPINI (c.toGadget (wordInterp k)) t) ∧
      (compactAdd n k).size < c.size ∧
      ((compactAdd n k).randCount < c.randCount ↔ 2 ≤ n) := by
  obtain ⟨c, _, _, _, p, _, h⟩ := prefix_path (ksB2A n k) (ksB2A_wellFormed n k)
    (ksB2A_complete n k) (ksB2A_implements n k) (ksB2A_isPINI n k _)
  obtain ⟨g, _, r⟩ := h (compactAdd n k) (by simp)
  refine ⟨c, p, g, r.trans (or_iff_left_of_imp fun hr => ?_)⟩
  by_contra hn
  rw [ksB2A_randCount_eq, show n - 1 = 0 by omega, zero_mul] at hr
  exact (lt_irrefl 0) hr

end MaskingTest.Review.P4b
