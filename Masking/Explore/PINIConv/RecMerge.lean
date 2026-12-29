/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecExpand
public import Masking.Explore.PINIConv.KSConversion

/-!
# Simulation at a split

The two blocks use independent random tapes. Assume fewer than `n`
regional probes and output requests combined. The addition can request
shares from both expanded blocks. The expansion of each block absorbs
those requests and passes back only charges for its internal probes.
-/

@[expose] public section

namespace Masking.PINIConv.Rec

open Cslib.Circuits Word BCZ Coron CGV

variable {n k N base a b r g : ℕ} {s t : Word.State k N} {xs ds : List WireId} {z : WireId}

/-- For regional probes `P` and output requests `O` with `P.card + O.card < n`,
the transfer needs at most `P.card` input wires. -/
def Strong (base n r : ℕ) (s t : Word.State k N) (xs ds : List WireId) : Prop :=
  ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
    P.card + O.card < n → ∃ A : Finset WireId, A.card ≤ P.card ∧ (∀ j ∈ A, j ∈ xs) ∧
      Transfer base s t r A (P ∪ pick ds O)

/-- Include direct input probes and the initial constant in the SNI proof. -/
theorem strong_top {d : ℕ} (hn : 0 < n)
    (body : BuildM (wordSignature k) (1 * n + r) (List (List WireId)))
    {u t : Word.State k (1 * n + r)} (et : body.run' = ([ds], t)) (ld : ds.length = n)
    (hu : Step (BuildState.empty _ _) u 1 0 0) (vu : ∀ x, valAt u x (1 * n + r) = 0)
    (ht : Step u t g r d) (sim : Strong (randId 1 n 0) n r u t (shareIds n 0) ds) :
    IsSNI ((MaskedCircuit.build 1 n n 1 r body).toGadget (wordInterp k)) (n - 1) := by
  intro P O hP
  obtain ⟨raw, Q, hc, hQ, obs⟩ := secure_top body u t ds et ld hu.size hu.rand vu ht P
  replace hc : raw.card + Q.card ≤ P.card := hc
  have cO : (O.image Prod.snd).card ≤ O.card := Finset.card_image_le
  obtain ⟨D, cD, hD, h⟩ := sim Q (O.image Prod.snd) hQ (by omega)
  refine ⟨fun i => CGV.sharesIn n i (raw ∪ D), fun i => ?_, fun x y hxy => ?_⟩
  · have := Finset.card_union_le raw D
    exact (card_sharesIn n i (raw ∪ D)).trans (by omega)
  have share (i : Fin 1) (j : Fin n) (hj : shareId n i j ∈ raw ∪ D) :
      x i j = y i j := hxy i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine obs O D h x y (fun i j hj => share i j (Finset.mem_union_left _ hj)) fun j hj => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (hD j hj)
  have e := share 0 ⟨l, List.mem_range.mp hl⟩ (Finset.mem_union_right _ hj)
  exact (Word.valAt_share u x _ 0 ⟨l, List.mem_range.mp hl⟩).trans
    (e.trans (Word.valAt_share u y _ 0 ⟨l, List.mem_range.mp hl⟩).symm)

/-- The assumptions on either child of a split. -/
structure Child (c : Circuit n k) : Prop where
  /-- All output positions resolve. -/
  wf : c.WellFormed
  /-- Every declared source has a port. The call proof uses the random ports. -/
  complete : c.Complete
  /-- The output XOR is the input sum. -/
  correct : Implements (c.toGadget (wordInterp k)) (addEncoding n (BitVec k))
    (xorEncoding n k) (fun x => x)
  /-- Only the child's own order is required. -/
  secure : IsSNI (c.toGadget (wordInterp k)) (n - 1)

/-- For regional probes `P` and output requests `O` with `P.card + O.card < n`,
the adder can request at most this total on each operand separately. -/
def Adder.Sound (op : Adder k) : Prop :=
  ∀ {n N base : ℕ} {s : Word.State k N} {xs ys : List WireId} {z : WireId},
    z < N + s.size → (∀ x, valAt s x z = 0) → Known base s xs → Known base s ys →
    xs.length = n → ys.length = n → base + s.nextRand + ksAddRand n (ksRounds k) ≤ N →
    ∃ ds t l, op.add n base z xs ys s = (ds, t) ∧
      Step s t (op.size n) (ksAddRand n (ksRounds k)) l ∧ Known base t ds ∧ ds.length = n ∧
      (∀ x, total t ds x = total s xs x + total s ys x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n),
          X.card ≤ P.card + O.card ∧ Y.card ≤ P.card + O.card ∧
          Transfer base s t (ksAddRand n (ksRounds k)) (pick xs X ∪ pick ys Y) (P ∪ pick ds O)

/-- The original prefix program meets the addition contract. -/
theorem prefix_sound (k : ℕ) : (prefixAdder k).Sound := by
  intro n N base s xs ys z hz vz hx hy lx ly hr
  obtain ⟨ds, t, et, ht, kt, lt, st⟩ := KS.sim_add (ksRounds k) s xs ys hz vz hx hy lx ly hr
  obtain ⟨ds', t', et', _, _, _, vt⟩ := KS.run_add _ (one_le_ksRounds k)
    (le_two_pow_ksRounds k) s xs ys hz vz hx.valid hy.valid lx ly hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et.symm.trans et')
  exact ⟨_, _, _, et, ht, kt, lt, vt, st⟩

/-- Combine two conversions with any addition that meets the contract. -/
theorem Adder.run_merge {op : Adder k} (sound : op.Sound)
    {c : Circuit a k} {d : Circuit b k} (hc : Child c) (hd : Child d)
    (hn : a + b = n) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n)
    (cost : r = c.randCount + d.randCount + words k n) (hr : base + s.nextRand + r ≤ N) :
    ∃ ds t l, op.merge base z n c d xs s = (ds, t) ∧
      Step s t (c.size + d.size + op.nodeGates n - 1) r l ∧
      Known base t ds ∧ ds.length = n ∧ (∀ x, total t ds x = (xs.map (valAt s x)).sum) ∧
      Strong base n r s t xs ds := by
  unfold words at cost
  have left : Known base s (xs.take a) := fun j hj => hx j (List.mem_of_mem_take hj)
  have right : Known base s (xs.drop a) := fun j hj => hx j (List.mem_of_mem_drop hj)
  obtain ⟨us, u, _, eu, hu, ku, lu, vu, su⟩ := run_expand c hc.wf hc.complete hc.correct
    hc.secure (show a ≤ n by omega) hz vz left (by rw [List.length_take]; omega) (by omega)
  obtain ⟨vs, v, _, ev, hv, kv, lv, vv, sv⟩ := run_expand d hd.wf hd.complete hd.correct
    hd.secure (show b ≤ n by omega) (hu.valid hz) (fun x => (hu.old _ _ hz).trans (vz x))
    (right.keep hu) (by rw [List.length_drop]; omega) (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  have room : base + v.nextRand + ksAddRand n (ksRounds k) ≤ N := by rw [huv.rand]; omega
  have zv (x) := (huv.old x _ hz).trans (vz x)
  obtain ⟨ds, t, _, et, ht, kt, lt, val, st⟩ := sound (huv.valid hz) zv (ku.keep hv) kv lu lv room
  refine ⟨ds, t, _, (bind_run eu).trans ((bind_run ev).trans et),
    (huv.trans ht).cast (by unfold nodeGates; omega) (by omega) rfl,
    kt, lt, ?_, fun P O hp h => ?_⟩
  · intro x
    rw [val, total_keep hv ku.valid, vu, vv, hu.map right.valid, ← List.sum_append,
      ← List.map_append, List.take_append_drop]
  obtain ⟨L, Q, cl, pl, pq, ml⟩ := split_region s u t P hp
  obtain ⟨R, T, cr, pr, pt, mr⟩ := split_region u v t Q pq
  obtain ⟨X, Y, cx, cy, tt⟩ := st T O pt (by omega)
  obtain ⟨B, cb, mb, tb⟩ := sv R Y pr (by omega)
  obtain ⟨A, ca, ma, ta⟩ := su L X pl (by omega)
  have tv := KS.join_pick tb tt mr ku lu X (by rw [Finset.union_comm])
  refine ⟨A ∪ B, (Finset.card_union_le _ _).trans (by omega), fun j hj => ?_,
    (KS.join_keep ta tv ml B right mb (by rw [Finset.union_comm])).cast (by omega)⟩
  exact (Finset.mem_union.mp hj).elim (fun h => List.mem_of_mem_take (ma j h))
    (fun h => List.mem_of_mem_drop (mb j h))

/-- Combine two conversions. The parent can use any split with the given total. -/
theorem run_merge {c : Circuit a k} {d : Circuit b k} (hc : Child c) (hd : Child d)
    (hn : a + b = n) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n)
    (cost : r = c.randCount + d.randCount + words k n) (hr : base + s.nextRand + r ≤ N) :
    ∃ ds t l, merge base z n c d xs s = (ds, t) ∧
      Step s t (c.size + d.size + gates k n - 1) r l ∧
      Known base t ds ∧ ds.length = n ∧ (∀ x, total t ds x = (xs.map (valAt s x)).sum) ∧
      Strong base n r s t xs ds :=
  Adder.run_merge (prefix_sound k) hc hd hn hz vz hx lx cost hr

end Masking.PINIConv.Rec
