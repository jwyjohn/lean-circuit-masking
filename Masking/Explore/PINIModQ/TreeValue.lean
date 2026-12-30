/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RecA2B
public import Masking.Explore.PINIModQ.RobustRecA2B

/-!
# A common word function for the two balanced circuits

The refreshes in the ordinary tree leave the XOR of each child unchanged.
The two implementations therefore agree for arbitrary words and independent tapes.
-/

@[expose] public section

namespace Masking.PINIModQ
open Word BCZ CGV Coron PINIConv

variable {n k q r : ℕ}

private def ExactTree (q : ℕ) (xs : List (BitVec k)) (v : BitVec k) := v = treeValue q xs

private theorem exact_node {c : Rec.Circuit (n/2) k} {d : Rec.Circuit (n-n/2) k}
    (hn : 2 ≤ n) (left : Block (ExactTree q) c) (right : Block (ExactTree q) d)
    (budget : r = c.randCount + d.randCount + treeWords k n)
    (x : Fin 1 → Words n k) (ρ : Words r k) (i : Fin 1) :
    ExactTree q (List.ofFn (x 0)) (xorSum (((MaskedCircuit.build 1 n n 1 r
      ((treeAdder k q).node n c d)).toGadget (wordInterp k)).output x ρ i)) := by
  unfold treeWords at budget
  let s := BuildState.empty (wordSignature k) (1*n+r)
  obtain ⟨u, eu, hu, zero⟩ := run_const s 0
  have hu0 : u.nextRand = 0 := hu.rand
  have inputs := known_shares (n := n) (m := 1) (r := r) u 0 (by decide)
  have len : (shareIds n 0).length = n := by simp [shareIds]
  have l : Known (1*n) u ((shareIds n 0).take (n/2)) :=
    fun j hj => inputs j (List.mem_of_mem_take hj)
  have h : Known (1*n) u ((shareIds n 0).drop (n/2)) :=
    fun j hj => inputs j (List.mem_of_mem_drop hj)
  obtain ⟨a, v, _, ev, hv, ka, la, va, _⟩ := left.expand (show n/2 ≤ n by omega)
    hu.last zero l (by rw [List.length_take, len]; omega) (by omega)
  obtain ⟨b, w, _, ew, hw, kb, lb, vb, _⟩ := right.expand (Nat.sub_le n (n/2))
    (hv.valid hu.last) (fun y => (hv.old y _ hu.last).trans (zero y))
    (h.keep hv) (by rw [List.length_drop, len]) (by rw [hv.rand]; omega)
  have step := hv.trans hw
  obtain ⟨ys, t, _, et, _, _, ly, vy, _⟩ := combine_transfer q w a b (step.valid hu.last)
    (fun y => (step.old y _ hu.last).trans (zero y)) (ka.keep hw) kb la lb (by
      rw [step.rand]; omega)
  have run : ((treeAdder k q).node (N := 1*n+r) n c d).run' = ([ys], t) :=
    (bind_run eu).trans (bind_run ((bind_run ev).trans ((bind_run ew).trans et)))
  unfold ExactTree at va vb ⊢
  unfold xorSum
  rw [output_list run ly x ρ i, treeValue, List.length_ofFn, dite_eq_left hn,
    ← map_shares u x ρ 0]
  exact (vy _ (by omega)).trans (by
    rw [total_keep hw ka.valid, va, vb, hv.map h.valid, List.map_drop, List.map_take]
    rfl)

/-- On every input and tape the ordinary circuit computes the balanced word function. -/
theorem recA2BQ_raw (n k q : ℕ) (x : Fin 1 → Words n k)
    (ρ : Words (recA2BQ n k q).randCount k) (i : Fin 1) :
    xorSum (((recA2BQ n k q).toGadget (wordInterp k)).output x ρ i) =
      treeValue q (List.ofFn (x 0)) := by
  revert x ρ i
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have child (m : ℕ) (hm : m < n) : Block (ExactTree q) (recA2BQ m k q) :=
      ⟨recA2BQ_wellFormed m k q, recA2BQ_complete m k q, ih m hm, recA2BQ_isSNI m k q⟩
    rw [recA2BQ, recA2BQBody]
    by_cases hn : 2 ≤ n
    · rw [dite_eq_left hn]
      exact exact_node hn (child (n/2) (by omega)) (child (n-n/2) (by omega))
        (Rec.treeSum_split (treeWords k) hn)
    · rw [dite_eq_right hn]
      intro x ρ i
      change Words (recA2BQRand n k) k at ρ
      let s := BuildState.empty (wordSignature k) (1*n+recA2BQRand n k)
      let body : BuildM (wordSignature k) (1*n+recA2BQRand n k) (List (List WireId)) :=
        pure [shareIds n 0]
      have run : body.run' = ([shareIds n 0], s) := rfl
      have len : (shareIds n 0).length = n := by simp [shareIds]
      unfold xorSum
      refine (congrArg (List.foldr (· ^^^ ·) 0)
        ((output_list run len x ρ i).trans (map_shares s x ρ 0))).trans ?_
      rw [treeValue, List.length_ofFn, dite_eq_right (by assumption)]
      interval_cases n <;> simp [List.ofFn_succ]

/-- Registration and the use of adjacent intervals preserve the decoded word
for every modulus, including inputs outside the canonical range. -/
theorem balanced_agree (n k q : ℕ) (x : Fin 1 → Words n k)
    (r : Words (recA2BQ n k q).randCount k) (s : Words (robustRecA2BQ n k q).randCount k)
    (i : Fin 1) :
    xorSum (((recA2BQ n k q).toGadget (wordInterp k)).output x r i) =
      xorSum (((robustRecA2BQ n k q).toGadget (regInterp (wordInterp k))).output x s i) := by
  rw [recA2BQ_raw, robustRecA2BQ_raw]

end Masking.PINIModQ
