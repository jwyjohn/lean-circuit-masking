/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.B2AProgram
public import Masking.Explore.PINIConv.KSConversion

/-!
# Execution of the Boolean to arithmetic fold

The accumulator decodes to the input XOR plus the sum of the fresh words.
The other outputs cancel that sum. The execution proof also identifies the
word that determines each wire in the initial mask generation.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV

namespace B2A

variable {k N base n : ℕ} {z : WireId}

/-- The values and dependence of the masks and their additive inverses. -/
structure Masks (base n : ℕ) (s u : Word.State k N) (rs ns : List WireId) : Prop where
  /-- The fresh inputs form the block starting at `base + s.nextRand`. -/
  raw : ∀ x, rs.map (valAt u x) = List.ofFn (masks n base s x)
  /-- The tail outputs are the negatives of the fresh inputs. -/
  neg : ∀ x, ns.map (valAt u x) = List.ofFn (fun i => -masks n base s x i)
  /-- A probe in this block depends on one fresh word. -/
  localWire : ∀ j, Region base s u j → ∃ i : Fin n, ∀ x y,
    masks n base s x i = masks n base s y i → valAt u x j = valAt u y j

/-- Allocate the fresh words and compute their additive inverses. -/
theorem run_masks (s : Word.State k N) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hr : base + s.nextRand + n ≤ N) :
    ∃ rs ns v u, freshRands base n s = (rs, v) ∧ rs.mapM (Word.sub z) v = (ns, u) ∧
      Step s u n n n ∧ Known base u rs ∧ rs.length = n ∧ Valid u ns ∧ ns.length = n ∧
      Masks base n s u rs ns := by
  let rs := (List.range n).map (base + s.nextRand + ·)
  let v : Word.State k N := { s with nextRand := s.nextRand + n }
  have hv : Step s v 0 n 0 := ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  have lr : rs.length = n := by simp [rs]
  have bound (j) (hj : j ∈ rs) : base + s.nextRand ≤ j ∧ j < base + s.nextRand + n := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.mem_range.mp hi) _⟩
  have kr : Known base v rs := by
    intro j hj
    have h := bound j hj
    have hj' : j < N := h.2.trans_le hr
    refine ⟨hj'.trans_le (Nat.le_add_right _ _), fun x y hxy => ?_⟩
    rw [valAt_input _ _ _ hj', valAt_input _ _ _ hj']
    exact hxy _ (by rw [hv.rand, ← Nat.add_assoc]; exact h.2)
  obtain ⟨ns, u, eu, hu, hn, ln, vn, wn⟩ := run_mapGates v rs (Word.sub z) 1 1
    (fun x j => -valAt v x j) (fun j x y => valAt v x j = valAt v y j) (by
      intro j hj w i d hw
      have h := kr.valid j hj
      obtain ⟨t, et, ht, vt⟩ := run_sub w (hw.valid (hv.valid hz)) (hw.valid h)
      have val (x) : valAt t x (N + w.size) = -valAt v x j := by
        rw [vt, (hv.trans hw).old _ _ hz, vz, hw.old _ _ h, zero_sub]
      refine ⟨_, t, et, ht, ht.last, val, fun b hb hb' x y hxy => ?_⟩
      rw [ht.size] at hb'
      rw [show b = N + w.size by omega, val, val, hxy])
  have st : Step s u n n n := (hv.trans hu).cast (by simp [lr]) rfl (by simp [lr])
  have raw (x) : rs.map (valAt v x) = List.ofFn (masks n base s x) := by
    apply List.ext_getElem (by simp [lr])
    intro i _ _
    simp only [rs, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rfl
  refine ⟨rs, ns, v, u, rfl, eu, st, kr.keep hu, lr, hn, ln.trans lr, fun x => ?_,
    fun x => ?_, fun j hj => ?_⟩
  · rw [hu.map kr.valid, raw]
  · rw [vn]
    simpa only [List.map_map, Function.comp_def, List.map_ofFn] using
      congrArg (List.map Neg.neg) (raw x)
  · rcases region_cases st hj with ⟨lo, hi⟩ | ⟨i, rfl⟩
    · obtain ⟨a, ha, he⟩ := wn j lo hi
      obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ha
      exact ⟨⟨i, List.mem_range.mp hi'⟩, he⟩
    · have hi : base + s.nextRand + i.val < N + s.size := by omega
      exact ⟨i, fun x y h => (st.old _ _ hi).trans (h.trans (st.old _ _ hi).symm)⟩

/-- The refreshes preserve the XOR. The last fold uses one gate per remaining share. -/
theorem run_recombine (m : ℕ) (s : Word.State k N) (xs : List WireId)
    (hx : Valid s xs) (lx : xs.length = n + 1) (hr : base + s.nextRand + m * n ≤ N) :
    ∃ a t, recombineM base m xs s = (a, t) ∧ Step s t (m * (2 * n) + n) (m * n) 0 ∧
      a < N + t.size ∧ ∀ x, valAt t x a = total s xs x := by
  induction m generalizing s xs with
  | zero =>
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil
      (show xs ≠ [] by intro h; simp [h] at lx)
    have lb : bs.length = n := Nat.succ.inj lx
    obtain ⟨a, t, et, ht, ha, va, _⟩ := run_foldGates s b bs (hx b (by simp))
      (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    refine ⟨a, t, ?_, ht.cast (by simp [lb]) (by simp) rfl, ha, va⟩
    rw [recombineM]
    exact (bind_run (BuildM.getWire_eq s (b :: bs) 0 (by simp))).trans et
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨ys, u, eu, hu, hy, ly, vy, _⟩ := run_refreshLast (base := base) s xs hx lx (by omega)
    obtain ⟨a, t, et, ht, ha, va⟩ := ih u ys hy ly (by rw [hu.rand]; omega)
    refine ⟨a, t, ?_, (hu.trans ht).cast (by rw [Nat.succ_mul m]; omega)
      (by rw [Nat.succ_mul m]; omega) rfl, ha, fun x => (va x).trans (vy x)⟩
    rw [recombineM]
    exact (bind_run eu).trans et

/-- Execute the conversion after the initial constant. -/
theorem run (s : Word.State k N) (xs : List WireId)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = n + 1)
    (hr : base + s.nextRand + ksB2ARand (n + 1) k ≤ N) :
    ∃ ds t, ksB2AM base z n (ksB2ALayers (n + 1)) xs s = (ds, t) ∧
      Step s t (ksB2AGates (n + 1) k) (ksB2ARand (n + 1) k)
        (n + n * ksAddAnds (n + 1) (ksRounds k)) ∧
      Valid t ds ∧ ds.length = n + 1 ∧ ∀ x, (ds.map (valAt t x)).sum = total s xs x := by
  rw [ksB2ARand, ksCgvRand, Nat.add_sub_cancel] at hr
  obtain ⟨rs, ns, v, u, ev, eu, hu, kr, lr, hn, ln, tr⟩ :=
    run_masks (base := base) (n := n) s hz vz (by omega)
  obtain ⟨ys, w, ew, hw, ky, ly, vy, _⟩ :=
    KS.add_masks u rs xs (hu.valid hz) (fun x => (hu.old _ _ hz).trans (vz x))
      kr (hx.keep hu) lr lx (by rw [hu.rand]; omega)
  obtain ⟨a, t, et, ht, ha, va⟩ := run_recombine (base := base) (ksB2ALayers (n + 1)) w ys
    ky.valid ly (by rw [hw.rand, hu.rand]; omega)
  refine ⟨a :: ns, t, ?_, ((hu.trans hw).trans ht).cast ?_ ?_ rfl, ?_, by simp [ln], fun x => ?_⟩
  · unfold ksB2AM
    exact (bind_run ev).trans ((bind_run eu).trans ((bind_run ew).trans (bind_run et)))
  · rw [ksB2AGates, Nat.add_sub_cancel]
  · rw [ksB2ARand, ksCgvRand, Nat.add_sub_cancel]
  · intro j hj
    exact (List.mem_cons.mp hj).elim (fun h => h.symm ▸ ha) ((hw.trans ht).keep hn j)
  · rw [List.map_cons, List.sum_cons, va, vy, total_keep hu hx.valid, (hw.trans ht).map hn,
      tr.raw, tr.neg, List.sum_ofFn, List.sum_ofFn, Finset.sum_neg_distrib, add_neg_cancel_right]

/-- Execute the complete builder, including the empty sharing. -/
theorem run_body (n k : ℕ) :
    ∃ ds t, (ksB2ABody n k).run' = ([ds], t) ∧
      Step (BuildState.empty _ _) t (ksB2AGates n k + 1) (ksB2ARand n k)
        ((n - 1) + (n - 1) * ksAddAnds n (ksRounds k)) ∧ Valid t ds ∧ ds.length = n ∧
      ∀ (x : Fin 1 → Words n k) (ρ : Words (ksB2ARand n k) k),
        (ds.map (valAt t (inputs x ρ))).sum = xorSum (x 0) := by
  let s := BuildState.empty (wordSignature k) (1 * n + ksB2ARand n k)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  cases n with
  | zero =>
    refine ⟨[], u, bind_run eu, hu.cast ?_ ?_ ?_, by simp [Valid], rfl, fun _ _ => rfl⟩ <;>
      simp [ksB2AGates, ksB2ARand, ksCgvRand]
  | succ n =>
    obtain ⟨ds, t, et, ht, hd, ld, vd⟩ := run (n := n) u _ hu.last vu
      (known_shares u 0 (by decide)) (by simp [shareIds]) (by rw [ur]; exact le_rfl)
    exact ⟨ds, t, (bind_run eu).trans (bind_run et), (hu.trans ht).cast (Nat.add_comm _ _)
      (Nat.zero_add _) (Nat.zero_add _), hd, ld, fun x ρ => (vd _).trans (total_shares u x ρ 0)⟩

end B2A

/-- The sum of the output shares is the XOR of the input shares. -/
theorem ksB2A_implements (n k : ℕ) :
    Implements ((ksB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s) := by
  obtain ⟨ds, t, et, _, _, ld, vt⟩ := B2A.run_body n k
  intro x ρ i
  rw [Subsingleton.elim i 0]
  exact List.sum_ofFn.symm.trans ((congrArg List.sum (Word.output_list et ld x ρ 0)).trans (vt x ρ))

/-- Gate checks, output resolution and the final random counter all pass. -/
theorem ksB2A_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (ksB2ARand n k) (ksB2ABody n k) = true := by
  obtain ⟨_, _, et, ht, hd, ld, _⟩ := B2A.run_body n k
  exact Word.buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hd ld

/-- All arithmetic output positions select program wires. -/
theorem ksB2A_wellFormed (n k : ℕ) : (ksB2A n k).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (ksB2A_buildOk n k)

/-- Every share and random word has an input port. -/
theorem ksB2A_complete (n k : ℕ) : (ksB2A n k).Complete :=
  MaskedCircuit.complete_build _ _ _ _ _ _

end Masking.PINIConv
