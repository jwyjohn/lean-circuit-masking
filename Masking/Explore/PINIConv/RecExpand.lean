/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RecCall
public import Masking.Explore.PINIConv.KSRound
public import Masking.Explore.PINIConv.Table

/-!
# Expanding a smaller Boolean sharing

A child can receive more probes than its SNI order allows. In that case
all its inputs fit in the combined budget of probes and output requests.
For fewer than `n` regional probes and output requests combined, the
following refresh pays for those requests with its own internal probes.
-/

@[expose] public section

namespace Masking.PINIConv.Rec

open Cslib.Circuits Word BCZ Coron CGV

variable {n m k N base : ℕ} {s t : Word.State k N} {xs ys : List WireId}
  {c : Circuit m k} {z : WireId}

private theorem requests {W R : Type} [DecidableEq W] [Fintype R]
    {G : Gadget (Fin 1) (Fin 1) m m (BitVec k) R W}
    (hc : IsSNI G (m - 1)) (P : Finset W) (O : Finset (Fin m)) :
    ∃ A : Finset (Fin m), A.card ≤ P.card + O.card ∧
      (P.card + O.card < m → A.card ≤ P.card) ∧
      Simulatable (G.obs (P ∪ G.outWires (O.image fun j => (0, j)))) (fun _ => A) := by
  by_cases h : P.card + O.card < m
  · have le : (O.image fun j => ((0 : Fin 1), j)).card ≤ O.card := Finset.card_image_le
    obtain ⟨S, hS, sim⟩ := hc P (O.image fun j => (0, j)) (by omega)
    have e : (fun _ : Fin 1 => S 0) = S := funext fun i => congrArg S (Subsingleton.elim _ _)
    exact ⟨S 0, (hS 0).trans (Nat.le_add_right _ _), fun _ => hS 0, by rw [e]; exact sim⟩
  exact ⟨Finset.univ, by simpa using Nat.le_of_not_gt h, fun he => (h he).elim, simulatable_univ _⟩

/-- Simulate an embedded SNI circuit. At or above the share count the
combined budget suffices. Below it only internal probes cost inputs. -/
theorem Trace.sim (h : Trace base c s t xs ys) (hc : IsSNI (c.toGadget (wordInterp k)) (m - 1))
    (hx : Known base s xs) (lx : xs.length = m) (room : base + s.nextRand + c.randCount ≤ N)
    (P : Finset WireId) (O : Finset (Fin m)) (hp : ∀ j ∈ P, Region base s t j) :
    ∃ A : Finset (Fin m), A.card ≤ P.card + O.card ∧
      (P.card + O.card < m → A.card ≤ P.card) ∧
      Transfer base s t c.randCount (pick xs A) (P ∪ pick ys O) := by
  have cover (j) : ∃ w, j ∈ P → ∀ x, valAt t x j = value base c s xs w x := by
    by_cases hj : j ∈ P
    · obtain ⟨w, hw⟩ := h.probe j (hp j hj)
      exact ⟨w, fun _ => hw⟩
    exact ⟨none, fun he => (hj he).elim⟩
  choose f hf using cover
  have cf : (P.image f).card ≤ P.card := Finset.card_image_le
  obtain ⟨A, le, lt, sim⟩ := requests hc (P.image f) O
  have bound : base + t.nextRand ≤ N := by rw [h.step.rand, ← Nat.add_assoc]; exact room
  refine ⟨A, by omega, fun hc' => (lt (by omega)).trans cf, ⟨_, _, h.step⟩, bound,
    fun j hj => ?_, fun a b hab => ?_⟩
  · exact (Finset.mem_union.mp hj).elim (fun hj => region_bound (hp j hj) bound)
      (fun hj => h.valid j (pick_mem h.len hj))
  obtain ⟨d, hd⟩ := (sim (fun _ => ports m s xs a) (fun _ => ports m s xs b)
    (fun _ _ hi => hab _ (mem_pick hi))).exists_equiv
  let G := c.toGadget (wordInterp k)
  refine ⟨d, fun x y hxa hyb hm j hj => ?_⟩
  have eq (w) (hw : w ∈ P.image f ∪ G.outWires (O.image fun i => (0, i))) :
      value base c s xs w x = value base c s xs w y := by
    have ex : ports m s xs x = ports m s xs a := funext (hx.read lx hxa)
    have ey : ports m s xs y = ports m s xs b := funext (hx.read lx hyb)
    rw [value, value, ex, ey, hm]
    exact (congrFun (hd _) ⟨w, hw⟩).symm
  rcases Finset.mem_union.mp hj with hi | hi
  · rw [hf j hi, hf j hi]
    exact eq _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  · obtain ⟨i, hio, rfl⟩ := Finset.mem_image.mp hi
    change ports m t ys x i = ports m t ys y i
    rw [h.out, h.out]
    exact eq _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin 1 × Fin m => c.out p.1 p.2)
      (Finset.mem_image_of_mem (fun j => ((0 : Fin 1), j)) hio)))

private theorem unpad (ly : ys.length = m) (A : Finset (Fin n)) :
    ∃ B : Finset (Fin m), B.card ≤ A.card ∧
      ∀ j ∈ pick (ys ++ List.replicate (n - m) z) A, j ∈ pick ys B ∨ j = z := by
  let I := A.filter (fun i => i.val < m)
  let f (i : I) : Fin m := ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
  refine ⟨I.attach.image f, Finset.card_image_le.trans ?_, fun j hj => ?_⟩
  · rw [Finset.card_attach]
    exact Finset.card_filter_le _ _
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have il : i.val < (ys ++ List.replicate (n - m) z).length := by
    rw [List.length_append, ly, List.length_replicate]
    omega
  rw [← List.getElem_eq_getD (h := il)]
  by_cases h : i.val < m
  · rw [List.getElem_append_left (by omega), List.getElem_eq_getD]
    let a : I := ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
    exact Or.inl (mem_pick (Finset.mem_image_of_mem f (Finset.mem_attach I a)))
  · right
    rw [List.getElem_append_right (by omega), List.getElem_replicate]

/-- The expansion assumes a complete child. The call proof uses its random ports.
For regional probes `P` and output requests `O` with `P.card + O.card < n`,
only internal probes of the two calls charge the original input. -/
theorem run_expand (c : Circuit m k) (hw : c.WellFormed) (hc : c.Complete)
    (hi : Implements (c.toGadget (wordInterp k)) (addEncoding m (BitVec k))
      (xorEncoding m k) (fun x => x)) (hs : IsSNI (c.toGadget (wordInterp k)) (m - 1))
    (hm : m ≤ n) (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0)
    (hx : Known base s xs) (lx : xs.length = m)
    (hr : base + s.nextRand + (c.randCount + n * (n - 1) / 2) ≤ N) :
    ∃ ds t d, expand base z n c xs s = (ds, t) ∧
      Step s t (c.size + n * (n - 1)) (c.randCount + n * (n - 1) / 2) d ∧
      Known base t ds ∧ ds.length = n ∧ (∀ x, total t ds x = (xs.map (valAt s x)).sum) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ A : Finset WireId, A.card ≤ P.card ∧ (∀ j ∈ A, j ∈ xs) ∧
          Transfer base s t (c.randCount + n * (n - 1) / 2) A (P ∪ pick ds O) := by
  have room : base + s.nextRand + c.randCount ≤ N := by omega
  obtain ⟨ys, u, eu, hu⟩ := run_call c hw (readsRands_of_complete hc) hx lx room
  have vu (x) := (hu.step.old x _ hz).trans (vz x)
  let pad := ys ++ List.replicate (n - m) z
  have lp : pad.length = n := by simp [pad, hu.len, Nat.add_sub_of_le hm]
  have kp : Known base u pad := (hu.known hx lx room).append (known_const (v := 0) (by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨hu.step.valid hz, vu⟩))
  have room' : base + u.nextRand + (fullRefresh n k).randCount ≤ N := by
    change base + u.nextRand + n * (n - 1) / 2 ≤ N
    rw [hu.step.rand]
    omega
  obtain ⟨ds, t, et, ht⟩ := run_call _ (fullRefresh_wellFormed n k)
    (fullRefresh_readsRands n k) kp lp room'
  refine ⟨ds, t, _, (bind_run eu).trans et,
    (hu.step.trans ht.step).cast (by rw [fullRefresh_size]) rfl rfl,
    ht.known kp lp room', ht.len, fun x => ?_, fun P O hp h => ?_⟩
  · have e : xorSum (ports n t ds x) = xorSum (ports n u pad x) :=
      ht.decode (fullRefresh_implements n k) x
    have e' : xorSum (ports m u ys x) = ∑ j, ports m s xs x j := hu.decode hi x
    rw [total_eq _ _ ht.len, e, ← total_eq _ _ lp, total_append, total_replicate x (vu x),
      total_eq _ _ hu.len, e', ← ports_list _ _ lx, List.sum_ofFn]
    simp
  obtain ⟨Q, R, cr, hq, hr', split⟩ := split_region s u t P hp
  obtain ⟨A, _, ca, ta⟩ := ht.sim (fullRefresh_isSNI n k) kp lp room' R O hr'
  obtain ⟨B, cb, sub⟩ := unpad (z := z) hu.len A
  have tb : Transfer base u t _ (pick ys B) _ := ta.remove (by
    intro j hj
    exact (sub j hj).imp_right fun e => ⟨0, by rw [e]; exact vu⟩)
  obtain ⟨C, cc, _, tc⟩ := hu.sim hs hx lx room Q B hq
  have := ca (by omega)
  exact ⟨pick xs C, Finset.card_image_le.trans (by omega), fun _ hj => pick_mem lx hj,
    KS.join tc tb split Finset.Subset.rfl⟩

end Masking.PINIConv.Rec
