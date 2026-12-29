/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecRecombine

/-!
# Correctness and strong noninterference of the recursive B2A

The computation of the masked total uses a balanced conversion on
the fresh masks and one prefix addition. The tail outputs cancel the
mask sum. The builder returns empty and singleton inputs unchanged.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV

namespace Rec

variable {n k N base : ℕ} {s : Word.State k N} {xs : List WireId} {z : WireId}

/-- Run the program after its zero gate. The simulation covers internal
gates, random ports and output positions for at most `n` probes and
output requests combined. -/
theorem Adder.run_convert {op : Adder k} (sound : op.Sound)
    (hn : 2 ≤ n + 1) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n + 1)
    (hr : base + s.nextRand + recB2ARand (n + 1) k ≤ N) :
    ∃ ds t l, op.convert base z n xs s = (ds, t) ∧
      Step s t (op.b2aGates (n + 1) - 1) (recB2ARand (n + 1) k) l ∧
      Valid t ds ∧ ds.length = n + 1 ∧ (∀ x, (ds.map (valAt t x)).sum = total s xs x) ∧
      Strong base (n + 1) (recB2ARand (n + 1) k) s t xs ds := by
  rw [recB2ARand, ite_eq_left hn, Nat.add_sub_cancel] at hr ⊢
  obtain ⟨rs, ns, v, u, ev, eu, hu, kr, lr, hv, ln, tr⟩ :=
    B2A.run_masks (base := base) (n := n) s hz vz (by omega)
  obtain ⟨ys, w, l, ew, hw, sum⟩ := run_addMasks sound (hu.valid hz)
    (fun x => (hu.old _ _ hz).trans (vz x)) (hx.keep hu) lx kr (by rw [lr])
    (by rw [hu.rand]; omega)
  have room : base + w.nextRand + ksB2ALayers (n + 1) * n ≤ N := by
    rw [hw.rand, hu.rand]
    omega
  obtain ⟨a, t, et, ht, ha, va⟩ :=
    B2A.run_recombine (ksB2ALayers (n + 1)) w ys sum.known.valid sum.len room
  refine ⟨a :: ns, t, _, (bind_run ev).trans ((bind_run eu).trans ((bind_run ew).trans
    (bind_run et))), ((hu.trans hw).trans ht).cast ?_ rfl rfl, ?_, by simp [ln], fun x => ?_,
    sum.recombine hx lx hu tr hv ln hw room et ht ha va⟩
  · rw [b2aGates, ite_eq_left hn, Nat.add_sub_cancel, Nat.add_mul, one_mul,
      Nat.mul_left_comm (ksB2ALayers (n + 1)) 2]
    omega
  · intro j hj
    exact (List.mem_cons.mp hj).elim (fun e => e.symm ▸ ha) ((hw.trans ht).keep hv j)
  · rw [List.map_cons, List.sum_cons, va, sum.val, total_keep hu hx.valid, (hw.trans ht).map hv,
      tr.raw, tr.neg, List.sum_ofFn, List.sum_ofFn, Finset.sum_neg_distrib, add_neg_cancel_right]

/-- The addition contract suffices for the conversion of the masks and the final sum. -/
theorem Adder.b2a_spec {op : Adder k} (sound : op.Sound) (n : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (recB2ARand n k) (op.b2aBody n) = true ∧
    (op.b2a n).size = op.b2aGates n ∧
    Implements ((op.b2a n).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun x => x) ∧
    IsSNI ((op.b2a n).toGadget (wordInterp k)) (n - 1) := by
  let s := BuildState.empty (wordSignature k) (1 * n + recB2ARand n k)
  by_cases hn : 2 ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    obtain ⟨u, eu, hu, vu⟩ := run_const s 0
    have ur : u.nextRand = 0 := hu.rand
    obtain ⟨ds, t, _, et, ht, hv, ld, vt, sim⟩ := run_convert sound hn hu.last vu
      (known_shares u 0 (by decide)) (by simp [shareIds]) (by rw [ur]; exact le_rfl)
    have e : (op.b2aBody (d + 1)).run' = ([ds], t) := by
      rw [b2aBody, ite_eq_left hn, Nat.add_sub_cancel]
      exact (bind_run eu).trans (bind_run et)
    refine ⟨Word.buildOk_single e (ht.ok.trans hu.ok) (by rw [ht.rand, ur, Nat.zero_add]) hv ld,
      ?_, fun x ρ i => ?_, strong_top (by omega) _ e ld hu vu ht sim⟩
    · change (op.b2aBody (d + 1)).run'.2.size = _
      rw [e, ht.size, hu.size]
      have h : 1 ≤ op.b2aGates (d + 1) := by rw [b2aGates, ite_eq_left hn]; omega
      have : s.size = 0 := rfl
      omega
    · rw [Subsingleton.elim i 0]
      exact List.sum_ofFn.symm.trans ((congrArg List.sum (Word.output_list e ld x ρ 0)).trans
        ((vt _).trans (total_shares u x ρ 0)))
  · have e : (op.b2aBody n).run' = ([shareIds n 0], s) := by rw [b2aBody, ite_eq_right hn]; rfl
    have ld : (shareIds n 0).length = n := by simp [shareIds]
    have hr : s.nextRand = recB2ARand n k := by
      change 0 = recB2ARand n k
      rw [recB2ARand, ite_eq_right hn]
    refine ⟨Word.buildOk_single e rfl hr
      (valid_shares s 0 (by decide)) ld, ?_, fun x ρ i => ?_, ?_⟩
    · change (op.b2aBody n).run'.2.size = _
      rw [e, b2aGates, ite_eq_right hn]
      rfl
    · rw [Subsingleton.elim i 0]
      refine List.sum_ofFn.symm.trans ((congrArg List.sum (Word.output_list e ld x ρ 0)).trans ?_)
      refine (congrArg List.sum (map_shares s x ρ 0)).trans (List.sum_ofFn.trans ?_)
      change ∑ j, x 0 j = xorSum (x 0)
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [xorSum, List.ofFn_succ]
    · rw [show n - 1 = 0 by omega]
      exact isSNI_zero _

private theorem b2a (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (recB2ARand n k) (recB2ABody n k) = true ∧
    (recB2A n k).size = recB2AGates n k ∧
    Implements ((recB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun x => x) ∧
    IsSNI ((recB2A n k).toGadget (wordInterp k)) (n - 1) :=
  Adder.b2a_spec (prefix_sound k) n

end Rec

/-- The builder checks the flag, final tape counter, output dimensions and resolution. -/
theorem recB2A_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (recB2ARand n k) (recB2ABody n k) = true := (Rec.b2a n k).1

/-- Each arithmetic output selects a program wire. -/
theorem recB2A_wellFormed (n k : ℕ) : (recB2A n k).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (recB2A_buildOk n k)

/-- Each input share and random coordinate has a port. -/
theorem recB2A_complete (n k : ℕ) : (recB2A n k).Complete := MaskedCircuit.complete_build _ _ _ _ _ _

/-- The output sum equals the input XOR for every tape. -/
theorem recB2A_implements (n k : ℕ) :
    Implements ((recB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun x => x) := (Rec.b2a n k).2.2.1

/-- The conversion has strong noninterference at order `n - 1`. -/
theorem recB2A_isSNI (n k : ℕ) :
    IsSNI ((recB2A n k).toGadget (wordInterp k)) (n - 1) := (Rec.b2a n k).2.2.2

/-- The conversion has noninterference at order `n - 1`. -/
theorem recB2A_isNI (n k : ℕ) :
    IsNI ((recB2A n k).toGadget (wordInterp k)) (n - 1) := (recB2A_isSNI n k).isNI

/-- The conversion has PINI at each order. -/
theorem recB2A_isPINI (n k t : ℕ) :
    IsPINI ((recB2A n k).toGadget (wordInterp k)) t := (recB2A_isSNI n k).isPINI_each_order t

/-- The conversion protects Boolean sharings with one more share than probes. -/
theorem recB2A_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((recB2A (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (recB2A_isSNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k)

/-- The output is uniform among the arithmetic sharings of the input XOR. -/
theorem recB2A_isUniform_output (n k : ℕ) (hn : 0 < n) (x : Fin 1 → Fin n → BitVec k) :
    IsUniform fun ρ : Fin (recB2A n k).randCount → BitVec k =>
      (⟨((recB2A n k).toGadget (wordInterp k)).output x ρ 0, recB2A_implements n k x ρ 0⟩ :
        (addEncoding n (BitVec k)).Sharing (xorSum (x 0))) :=
  (recB2A_isSNI n k).isUniform_output (recB2A_implements n k)
    (addEncoding_isCancellative n (BitVec k)) 0 hn (fun s => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨y, hy⟩ := xorEncoding_isSurjective m k s
      exact ⟨fun _ => y, hy⟩) x

/-- Exact gate count for the full recursive B2A. -/
theorem recB2A_size (n k : ℕ) : (recB2A n k).size = recB2AGates n k := (Rec.b2a n k).2.1

/-- Exact number of declared random words. -/
theorem recB2A_randCount (n k : ℕ) : (recB2A n k).randCount = recB2ARand n k := rfl

end Masking.PINIConv
