/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectMasks

/-!
# Boolean to arithmetic conversion through a PINI mask conversion

The first operand refresh of the compact addition absorbs the output
requests to the mask conversion. The complete circuit satisfies SNI even
though its proof uses only PINI of the conversion on the masks.
-/

@[expose] public section

namespace Masking.PINIConv

open Word BCZ Coron CGV

namespace Direct

variable {n k N base z : ℕ} {s : Word.State k N} {xs : List WireId}

private theorem run_convert (hn : 2 ≤ n + 1) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n + 1)
    (hr : base + s.nextRand + piniRecB2ARand (n + 1) k ≤ N) :
    ∃ ds t l, convert base z n xs s = (ds, t) ∧
      Step s t (piniRecB2AGates (n + 1) k - 1) (piniRecB2ARand (n + 1) k) l ∧
      Valid t ds ∧ ds.length = n + 1 ∧ (∀ x, (ds.map (valAt t x)).sum = total s xs x) ∧
      Rec.Strong base (n + 1) (piniRecB2ARand (n + 1) k) s t xs ds := by
  rw [piniRecB2ARand, ite_eq_left hn, Nat.add_sub_cancel] at hr ⊢
  obtain ⟨rs, ns, v, u, ev, eu, hu, kr, lr, hv, ln, tr⟩ :=
    B2A.run_masks (base := base) (n := n) s hz vz (by omega)
  obtain ⟨ys, w, _, ew, hw, sum⟩ := run_addMasks (hu.valid hz)
    (fun x => (hu.old _ _ hz).trans (vz x)) (hx.keep hu) lx kr lr (by rw [hu.rand]; omega)
  have room : base + w.nextRand + foldWords n ≤ N := by rw [hw.rand, hu.rand]; omega
  obtain ⟨a, t, et, ht, ha, va, sim⟩ := run_fold w ys sum.known.valid sum.len room
  refine ⟨a :: ns, t, _, (bind_run ev).trans ((bind_run eu).trans ((bind_run ew).trans
    (bind_run et))), ((hu.trans hw).trans ht).cast ?_ rfl rfl, ?_, by simp [ln], fun x => ?_,
    finish sum hx lx hu tr hv ln hw room ht ha va sim⟩
  · rw [piniRecB2AGates, ite_eq_left hn, Nat.add_sub_cancel, Core.gates, Nat.add_sub_cancel]
    simp only [dense, Nat.sub_zero]
    omega
  · intro j hj
    exact (List.mem_cons.mp hj).elim (fun e => e.symm ▸ ha) ((hw.trans ht).keep hv j)
  · rw [List.map_cons, List.sum_cons, va, sum.val, total_keep hu hx.valid, (hw.trans ht).map hv,
      tr.raw, tr.neg, List.sum_ofFn, List.sum_ofFn, Finset.sum_neg_distrib, add_neg_cancel_right]

private theorem spec (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (piniRecB2ARand n k) (piniRecB2ABody n k) = true ∧
    (piniRecB2A n k).size = piniRecB2AGates n k ∧
    Implements ((piniRecB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s) ∧
    IsSNI ((piniRecB2A n k).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    let s := BuildState.empty (wordSignature k) (1 * (d + 1) + piniRecB2ARand (d + 1) k)
    obtain ⟨u, eu, hu, vu⟩ := run_const s 0
    have ur : u.nextRand = 0 := hu.rand
    obtain ⟨ds, t, _, et, ht, hv, ld, vt, sim⟩ := run_convert hn hu.last vu
      (known_shares u 0 (by decide)) (by simp [shareIds]) (by rw [ur]; exact le_rfl)
    have e : (piniRecB2ABody (d + 1) k).run' = ([ds], t) := by
      rw [piniRecB2ABody, ite_eq_left hn, Nat.add_sub_cancel]
      exact (bind_run eu).trans (bind_run et)
    refine ⟨Word.buildOk_single e (ht.ok.trans hu.ok) (by rw [ht.rand, ur, Nat.zero_add]) hv ld,
      ?_, fun x ρ i => ?_, Rec.strong_top (by omega) _ e ld hu vu ht sim⟩
    · change (piniRecB2ABody (d + 1) k).run'.2.size = _
      rw [e, ht.size, hu.size]
      have h : 1 ≤ piniRecB2AGates (d + 1) k := by
        rw [piniRecB2AGates, ite_eq_left hn, Core.gates]
        omega
      have : s.size = 0 := rfl
      omega
    · rw [Subsingleton.elim i 0]
      exact List.sum_ofFn.symm.trans ((congrArg List.sum (Word.output_list e ld x ρ 0)).trans
        ((vt _).trans (total_shares u x ρ 0)))
  · let s := BuildState.empty (wordSignature k) (1 * n + piniRecB2ARand n k)
    have e : (piniRecB2ABody n k).run' = ([shareIds n 0], s) := by
      rw [piniRecB2ABody, ite_eq_right hn]
      rfl
    have ld : (shareIds n 0).length = n := by simp [shareIds]
    have hr : s.nextRand = piniRecB2ARand n k := by
      change 0 = piniRecB2ARand n k
      rw [piniRecB2ARand, ite_eq_right hn]
    refine ⟨Word.buildOk_single e rfl hr (valid_shares s 0 (by decide)) ld,
      ?_, fun x ρ i => ?_, ?_⟩
    · change (piniRecB2ABody n k).run'.2.size = _
      rw [e, piniRecB2AGates, ite_eq_right hn]
      rfl
    · rw [Subsingleton.elim i 0]
      refine List.sum_ofFn.symm.trans ((congrArg List.sum (Word.output_list e ld x ρ 0)).trans ?_)
      refine (congrArg List.sum (map_shares s x ρ 0)).trans (List.sum_ofFn.trans ?_)
      change ∑ j, x 0 j = xorSum (x 0)
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [xorSum, List.ofFn_succ]
    · rw [show n - 1 = 0 by omega]
      exact isSNI_zero _

end Direct

/-- The builder accepts the flag, tape counter and output lists. -/
theorem piniRecB2A_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (piniRecB2ARand n k) (piniRecB2ABody n k) = true :=
  (Direct.spec n k).1

/-- Each arithmetic output selects a valid wire. -/
theorem piniRecB2A_wellFormed (n k : ℕ) : (piniRecB2A n k).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (piniRecB2A_buildOk n k)

/-- Every input share and declared random word has a port. -/
theorem piniRecB2A_complete (n k : ℕ) : (piniRecB2A n k).Complete :=
  MaskedCircuit.complete_build _ _ _ _ _ _

/-- The output sum equals the input XOR on every tape. -/
theorem piniRecB2A_implements (n k : ℕ) :
    Implements ((piniRecB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s) := (Direct.spec n k).2.2.1

/-- Only internal probes consume the Boolean input budget. -/
theorem piniRecB2A_isSNI (n k : ℕ) :
    IsSNI ((piniRecB2A n k).toGadget (wordInterp k)) (n - 1) := (Direct.spec n k).2.2.2

/-- PINI holds at each order for the entire masked sum and fold. -/
theorem piniRecB2A_isPINI (n k t : ℕ) :
    IsPINI ((piniRecB2A n k).toGadget (wordInterp k)) t :=
  (piniRecB2A_isSNI n k).isPINI_each_order t

/-- The conversion protects Boolean inputs with one more share than probes. -/
theorem piniRecB2A_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((piniRecB2A (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (piniRecB2A_isSNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k)

/-- Gate count of the complete B2A. -/
theorem piniRecB2A_size (n k : ℕ) : (piniRecB2A n k).size = piniRecB2AGates n k :=
  (Direct.spec n k).2.1

/-- Random word count of the complete B2A. -/
theorem piniRecB2A_randCount (n k : ℕ) : (piniRecB2A n k).randCount = piniRecB2ARand n k := rfl

end Masking.PINIConv
