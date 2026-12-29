/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RecA2B

/-! # Decoding the balanced tree on arbitrary words -/

namespace MaskingTest.Review.P5b

open Masking Masking.PINIModQ Masking.Word Masking.BCZ Masking.Coron Masking.CGV Masking.PINIConv

variable {n k q a b N base z r : ℕ}

/-- Each internal node adds the two word results and applies the sign test. -/
def treeValue (q : ℕ) (xs : List (BitVec k)) : BitVec k :=
  if _h : 2 ≤ xs.length then
    conditionalSub q (treeValue q (xs.take (xs.length / 2)) +
      treeValue q (xs.drop (xs.length / 2)))
  else xs.sum
termination_by xs.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

private theorem merge_value {s : Word.State k N} {xs : List WireId}
    {c : Rec.Circuit a k} {d : Rec.Circuit b k}
    (hc : Block (fun l v => v = treeValue q l) c) (hd : Block (fun l v => v = treeValue q l) d)
    (hn : 2 ≤ n) (ha : a = n / 2) (hb : b = n - n / 2)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n)
    (cost : r = c.randCount + d.randCount + treeWords k n) (hr : base + s.nextRand + r ≤ N) :
    ∃ ds t, (treeAdder k q).merge base z n c d xs s = (ds, t) ∧ ds.length = n ∧
      ∀ x, total t ds x = treeValue q (xs.map (valAt s x)) := by
  unfold treeWords at cost
  have left : Known base s (xs.take a) := fun j hj => hx j (List.mem_of_mem_take hj)
  have right : Known base s (xs.drop a) := fun j hj => hx j (List.mem_of_mem_drop hj)
  obtain ⟨us, u, _, eu, hu, ku, lu, vu, _⟩ :=
    hc.expand (show a ≤ n by omega) hz vz left (by rw [List.length_take]; omega) (by omega)
  obtain ⟨vs, v, _, ev, hv, kv, lv, vv, _⟩ := hd.expand (show b ≤ n by omega)
    (hu.valid hz) (fun x => (hu.old _ _ hz).trans (vz x))
    (right.keep hu) (by rw [List.length_drop]; omega) (by rw [hu.rand]; omega)
  have h := hu.trans hv
  obtain ⟨ds, t, _, et, _, _, lt, vt, _⟩ := combine_transfer q v us vs (h.valid hz)
    (fun x => (h.old _ _ hz).trans (vz x)) (ku.keep hv) kv lu lv (by rw [h.rand]; omega)
  refine ⟨ds, t, (bind_run eu).trans ((bind_run ev).trans et), lt, fun x => ?_⟩
  rw [treeValue, List.length_map, lx, dite_eq_left hn, vt x (by omega), total_keep hv ku.valid,
    vu x, vv x, hu.map right.valid, List.map_take, List.map_drop, ha]

private theorem node_value {c : Rec.Circuit (n / 2) k} {d : Rec.Circuit (n - n / 2) k}
    (hc : Block (fun l v => v = treeValue q l) c) (hd : Block (fun l v => v = treeValue q l) d)
    (hn : 2 ≤ n) (cost : r = c.randCount + d.randCount + treeWords k n)
    (x : Fin 1 → Words n k) (ρ : Words r k) (i : Fin 1) :
    xorSum (((MaskedCircuit.build 1 n n 1 r ((treeAdder k q).node n c d)).toGadget
      (wordInterp k)).output x ρ i) = treeValue q (List.ofFn (x 0)) := by
  let s := BuildState.empty (wordSignature k) (1 * n + r)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  obtain ⟨ys, t, et, ly, v⟩ := merge_value hc hd hn rfl rfl hu.last vu
    (known_shares u 0 (by decide)) (by simp [shareIds]) cost (by rw [hu.rand]; exact le_rfl)
  have body : ((treeAdder k q).node (N := 1 * n + r) n c d).run' = ([ys], t) :=
    (bind_run eu).trans (bind_run et)
  unfold xorSum
  rw [output_list body ly x ρ i, ← map_shares u x ρ 0]
  exact v _

private theorem raw_block (n k q : ℕ) :
    Block (fun l v => v = treeValue q l) (recA2BQ n k q) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨recA2BQ_wellFormed n k q, recA2BQ_complete n k q, ?_, recA2BQ_isSNI n k q⟩
    rw [recA2BQ, recA2BQBody]
    by_cases hn : 2 ≤ n
    · rw [dite_eq_left hn]
      exact node_value (ih (n / 2) (by omega)) (ih (n - n / 2) (by omega)) hn
        (Rec.treeSum_split (treeWords k) hn)
    rw [dite_eq_right hn]
    intro x ρ i
    change Words (recA2BQRand n k) k at ρ
    let s := BuildState.empty (wordSignature k) (1 * n + recA2BQRand n k)
    let body : BuildM (wordSignature k) (1 * n + recA2BQRand n k) (List (List WireId)) :=
      pure [shareIds n 0]
    have run : body.run' = ([shareIds n 0], s) := rfl
    have len : (shareIds n 0).length = n := by simp [shareIds]
    unfold xorSum
    refine (congrArg (List.foldr (· ^^^ ·) 0)
      ((output_list run len x ρ i).trans (map_shares s x ρ 0))).trans ?_
    rw [treeValue, List.length_ofFn, dite_eq_right hn]
    interval_cases n <;> simp [List.ofFn_succ]

/-- The real circuit decodes to the word tree for all inputs, tapes and moduli. -/
theorem recA2BQ_raw (n k q : ℕ) (x : Fin 1 → Words n k)
    (ρ : Words (recA2BQ n k q).randCount k) (i : Fin 1) :
    xorSum (((recA2BQ n k q).toGadget (wordInterp k)).output x ρ i) =
      treeValue q (List.ofFn (x 0)) :=
  (raw_block n k q).value x ρ i

end MaskingTest.Review.P5b
