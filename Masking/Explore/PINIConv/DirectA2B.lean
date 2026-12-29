/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectMerge

/-!
# Correctness and probe isolation of the balanced conversion

The induction uses a PINI child at each split. At the top level direct
probes on input wires each consume one additional index.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV Rec

namespace Direct

variable {n k r g : ℕ}

private theorem top {d : ℕ} {ds : List WireId} (hn : 0 < n)
    (body : BuildM (wordSignature k) (1 * n + r) (List (List WireId)))
    {u t : Word.State k (1 * n + r)} (et : body.run' = ([ds], t)) (ld : ds.length = n)
    (hu : Step (BuildState.empty _ _) u 1 0 0) (vu : ∀ x, valAt u x (1 * n + r) = 0)
    (ht : Step u t g r d) (sim : Isolated (randId 1 n 0) n r u t (shareIds n 0) ds) :
    IsPINI ((MaskedCircuit.build 1 n n 1 r body).toGadget (wordInterp k)) (n - 1) := by
  intro P O hP
  obtain ⟨raw, Q, hc, hQ, obs⟩ := secure_top body u t ds et ld hu.size hu.rand vu ht P
  replace hc : raw.card + Q.card ≤ P.card := hc
  obtain ⟨D, cD, hD, h⟩ := sim Q O hQ (by omega)
  refine ⟨CGV.sharesIn n 0 (raw ∪ D), (card_sharesIn n 0 _).trans
    ((Finset.card_union_le _ _).trans (by omega)), fun x y hxy => ?_⟩
  have share (j : Fin n) (hj : shareId n 0 j ∈ raw ∪ D) : x 0 j = y 0 j :=
    hxy 0 j (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  have e : ((Finset.univ : Finset (Fin 1)) ×ˢ O).image Prod.snd = O := by ext; simp
  refine obs (Finset.univ ×ˢ O) _ (by rw [e]; exact h) x y (fun i j hj => ?_) fun j hj => ?_
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact share j (Finset.mem_union_left _ hj)
  rcases Finset.mem_union.mp hj with hi | hi
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (hD j hi)
    have e' := share ⟨l, List.mem_range.mp hl⟩ (Finset.mem_union_right _ hi)
    exact (Word.valAt_share u x _ 0 ⟨l, List.mem_range.mp hl⟩).trans
      (e'.trans (Word.valAt_share u y _ 0 ⟨l, List.mem_range.mp hl⟩).symm)
  · obtain ⟨i, hio, rfl⟩ := Finset.mem_image.mp hi
    exact (read_shares u x _ 0 i).trans ((hxy 0 i (Finset.mem_union_left _ hio)).trans
      (read_shares u y _ 0 i).symm)

private def Spec (n k r g : ℕ) (body : BuildM (wordSignature k) (1 * n + r) (List (List WireId))) :
    Prop :=
  MaskedCircuit.buildOk 1 n n 1 r body = true ∧
  (MaskedCircuit.build 1 n n 1 r body).size = g ∧ Child (MaskedCircuit.build 1 n n 1 r body)

private theorem internal {op : Core k} (sound : op.Sound)
    {c : Circuit (n / 2) k} {d : Circuit (n - n / 2) k} (hc : Child c) (hd : Child d)
    (hn : 2 ≤ n) (hr : r = c.randCount + d.randCount + words k n)
    (hg : g = c.size + d.size + op.gates n) : Spec n k r g (op.node n c d) := by
  let s := BuildState.empty (wordSignature k) (1 * n + r)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds, t, _, et, ht, kt, lt, vt, sim⟩ := run_merge sound hc hd
    (show n / 2 + (n - n / 2) = n by omega) hu.last vu
    (known_shares u 0 (by decide)) (by simp [shareIds]) hr (by rw [ur]; exact le_rfl)
  have e : (op.node (N := 1 * n + r) n c d).run' = ([ds], t) := (bind_run eu).trans (bind_run et)
  have ok := Word.buildOk_single e (ht.ok.trans hu.ok) (by rw [ht.rand, ur, Nat.zero_add])
    kt.valid lt
  refine ⟨ok, ?_, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ ok,
    readsRands_build _ _ _ _ _ _, fun x ρ i => ?_, top (by omega) _ e lt hu vu ht sim⟩
  · change (op.node (N := 1 * n + r) n c d).run'.2.size = g
    rw [e, ht.size, hu.size, hg, Core.gates]
    have : s.size = 0 := rfl
    omega
  · rw [Subsingleton.elim i 0]
    refine (congrArg (List.foldr (· ^^^ ·) 0) (Word.output_list e lt x ρ 0)).trans
      ((vt _).trans ?_)
    exact (congrArg List.sum (map_shares u x ρ 0)).trans List.sum_ofFn

private theorem tree {op : Core k} (sound : op.Sound) (n : ℕ) :
    Spec n k (piniRecA2BRand n k) (treeSum op.gates n) (op.body n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨_, left, hc⟩ := ih (n / 2) (by omega)
      obtain ⟨_, right, hd⟩ := ih (n - n / 2) (by omega)
      rw [Core.body, dite_eq_left hn]
      refine internal sound hc hd hn (treeSum_split _ hn) ?_
      rw [left, right]
      exact treeSum_split _ hn
    · rw [Core.body, dite_eq_right hn]
      have e : piniRecA2BRand n k = recA2BRand n k :=
        (treeSum_leaf _ (by omega)).trans (treeSum_leaf _ (by omega)).symm
      obtain ⟨ok, sz, child⟩ := Rec.Adder.a2b_spec (prefix_sound k) n
      rw [Rec.Adder.a2b, Rec.Adder.a2bBody, dite_eq_right hn, treeSum_leaf _ (by omega)] at *
      rw [e]
      exact ⟨ok, sz, child.wf, readsRands_of_complete child.complete, child.correct,
        child.secure.isPINI_each_order _⟩

/-- Any core satisfying the two index budgets gives one complete PINI tree. -/
theorem Core.spec {op : Core k} (sound : op.Sound) (n : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (piniRecA2BRand n k) (op.body n) = true ∧
    (op.circuit n).size = treeSum op.gates n ∧ Child (op.circuit n) :=
  tree sound n

end Direct

/-- The builder accepts the flag, final tape counter, output dimensions and resolution. -/
theorem piniRecA2B_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (piniRecA2BRand n k) ((Direct.dense k).body n) = true :=
  (Direct.Core.spec (Direct.dense_sound k) n).1

/-- Each position of the Boolean result selects a wire. -/
theorem piniRecA2B_wellFormed (n k : ℕ) : (piniRecA2B n k).WellFormed :=
  (Direct.Core.spec (Direct.dense_sound k) n).2.2.wf

/-- All input shares and random words have ports. -/
theorem piniRecA2B_complete (n k : ℕ) : (piniRecA2B n k).Complete :=
  MaskedCircuit.complete_build _ _ _ _ _ _

/-- The output XOR equals the input sum on every tape. -/
theorem piniRecA2B_implements (n k : ℕ) :
    Implements ((piniRecA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (xorEncoding n k) (fun s => s) :=
  (Direct.Core.spec (Direct.dense_sound k) n).2.2.correct

/-- Each order follows from index preservation through all splits. -/
theorem piniRecA2B_isPINI (n k t : ℕ) :
    IsPINI ((piniRecA2B n k).toGadget (wordInterp k)) t :=
  (Direct.Core.spec (Direct.dense_sound k) n).2.2.secure.each_order t

/-- The conversion protects additive sharings against one fewer probe than shares. -/
theorem piniRecA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((piniRecA2B (n + 1) k).toGadget (wordInterp k))
      (addEncoding (n + 1) (BitVec k)) n :=
  (piniRecA2B_isPINI _ _ n).isNI.isProbingSecure (addEncoding_isPrivate n (BitVec k))

/-- The gate count is the sum of the node costs. -/
theorem piniRecA2B_size (n k : ℕ) : (piniRecA2B n k).size = piniRecA2BGates n k :=
  (Direct.Core.spec (Direct.dense_sound k) n).2.1

/-- Each merge reserves its own tape. -/
theorem piniRecA2B_randCount (n k : ℕ) : (piniRecA2B n k).randCount = piniRecA2BRand n k := rfl

end Masking.PINIConv
