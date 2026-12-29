/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.RefreshLoop
public import Masking.Explore.PINIConv.KSCost

/-!
# Complete prefix addition with an inlined refresh

The simulation covers the two initial operations, the full prefix loop,
the shift of the carry and the final XOR. Each output request can charge
one share of each input. The pairwise instance keeps the tape length of
the prefix adder with constant multiplication.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV

namespace RefreshKS

variable {n k N base : ℕ} {c : Rec.Circuit n k}
  {s : Word.State k N} {xs ys : List WireId}

/-- Correctness and transfer through the entire addition in a surrounding program. -/
theorem run_add (hc : Refresh c) (hx : Known base s xs) (hy : Known base s ys)
    (lx : xs.length = n) (ly : ys.length = n) (hr : base + s.nextRand + words c ≤ N) :
    ∃ zs t l, add c base xs ys s = (zs, t) ∧ Step s t (gates c) (words c) l ∧
      Known base t zs ∧ zs.length = n ∧ (∀ x, total t zs x = total s xs x + total s ys x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n),
          X.card ≤ P.card + O.card ∧ Y.card ≤ P.card + O.card ∧
          Transfer base s t (words c) (pick xs X ∪ pick ys Y) (P ∪ pick zs O) := by
  unfold words at hr
  obtain ⟨ps, p, ep, hp, kp, lp, sp⟩ := sim_xorShares s xs ys hx hy lx ly (by omega)
  have room : base + p.nextRand + n * (n - 1) / 2 ≤ N := by rw [hp.rand]; omega
  obtain ⟨gs, g, eg, hg, kg, lg, sg⟩ :=
    sim_isw p xs ys (hx.keep hp) (hy.keep hp) lx ly room
  have hpg := hp.trans hg
  obtain ⟨ds, u, _, eu, hu, ku, lu, vu, su⟩ :=
    run_loop hc (ksRounds k - 1) 0 (kp.keep hg) kg lp lg (by rw [hpg.rand]; omega)
  obtain ⟨cs, v, ev, hv, kv, lv, sv⟩ :=
    sim_unary (unary_shl 1) u ds ku lu (by rw [(hpg.trans hu).rand]; omega)
  have hgv := (hg.trans hu).trans hv
  obtain ⟨zs, t, et, ht, kt, lt, st⟩ :=
    sim_xorShares v ps cs (kp.keep hgv) kv lp lv (by rw [(hp.trans hgv).rand]; omega)
  refine ⟨zs, t, _, ?_, (((hpg.trans hu).trans hv).trans ht).cast rfl
    (by unfold words; omega) rfl, kt, lt, fun x => ?_, fun P O hP h => ?_⟩
  · unfold add
    exact (bind_run ep).trans ((bind_run eg).trans ((bind_run eu).trans ((bind_run ev).trans et)))
  · have vp := xor_value hx.valid hy.valid lx ly ep x
    have vg := mul_value (hp.keep hx.valid) (hp.keep hy.valid) lx ly room eg x
    rw [total_keep hp hx.valid, total_keep hp hy.valid] at vg
    have carry := vu x (total s xs x) (total s ys x) ((total_keep hg kp.valid x).trans vp) vg
    rw [Nat.zero_add, Nat.sub_add_cancel (one_le_ksRounds k)] at carry
    rw [xor_value (hgv.keep kp.valid) kv.valid lp lv et, total_keep hgv kp.valid, vp,
      shift_value 1 ku.valid lu ev, carry]
    exact (add_eq_xor_ksG _ _ _ (le_two_pow_ksRounds k)).symm
  obtain ⟨A, Q, ca, ha, hq, ma⟩ := split_region s p t P hP
  obtain ⟨B, R, cb, hb, hr', mb⟩ := split_region p g t Q hq
  obtain ⟨C, S, cc, hC, hS, mc⟩ := split_region g u t R hr'
  obtain ⟨D, E, cd, hd, he, md⟩ := split_region u v t S hS
  obtain ⟨L, cl, tt⟩ := st E O he
  obtain ⟨H, ch, tv⟩ := sv D (O ∪ L) hd
  have col := Finset.card_union_le O L
  have colh := Finset.card_union_le (O ∪ L) H
  obtain ⟨U, V, cu, cv, tu⟩ := su C (O ∪ L ∪ H) hC (by omega)
  obtain ⟨X, Y, cx, cy, tg⟩ := sg B V hb (by omega)
  obtain ⟨J, cj, tp⟩ := sp A (U ∪ (O ∪ L)) ha
  have t₄ := KS.join_pick tv tt md (kp.keep (hg.trans hu)) lp (O ∪ L) (by rw [Finset.union_comm])
  have t₃ := KS.join_pick tu t₄ mc (kp.keep hg) lp (O ∪ L) Finset.Subset.rfl
  have t₂ := KS.join_pick tg t₃ mb kp lp (U ∪ (O ∪ L)) (by
    rw [pick_union ps U, Finset.union_right_comm, Finset.union_comm (pick ps U ∪ _)])
  have t₁ := KS.join_keep tp t₂ ma (pick xs X ∪ pick ys Y) (hx.append hy)
    (fun j hj => (Finset.mem_union.mp hj).elim
      (fun e => List.mem_append_left _ (pick_mem lx e))
      (fun e => List.mem_append_right _ (pick_mem ly e))) (by rw [Finset.union_comm])
  have := Finset.card_union_le U (O ∪ L)
  have := Finset.card_union_le (U ∪ (O ∪ L)) J
  refine ⟨U ∪ (O ∪ L) ∪ J ∪ X, U ∪ (O ∪ L) ∪ J ∪ Y, (Finset.card_union_le _ _).trans (by omega),
    (Finset.card_union_le _ _).trans (by omega), (t₁.mono ?_ Finset.Subset.rfl).cast
      (by unfold words; omega)⟩
  rw [pick_union xs (_ ∪ J), pick_union ys (_ ∪ J)]
  intro j hj
  simp only [Finset.mem_union] at hj ⊢
  grind

/-- Builder checks, exact size, decoding and noninterference for the two-input circuit. -/
theorem circuit_spec (hc : Refresh c) :
    MaskedCircuit.buildOk 2 n n 1 (words c) (body c) = true ∧
    (circuit c).size = gates c + 1 ∧
    Implements ((circuit c).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun x _ => x 0 + x 1) ∧ IsNI ((circuit c).toGadget (wordInterp k)) (n - 1) := by
  let s := BuildState.empty (wordSignature k) (2 * n + words c)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  obtain ⟨ds, t, _, et, ht, kt, lt, vt, sim⟩ := run_add hc
    (known_shares u 0 (by decide)) (known_shares u 1 (by decide))
    (by simp [shareIds]) (by simp [shareIds]) (by rw [ur]; exact le_rfl)
  have e : (body c).run' = ([ds], t) := (bind_run eu).trans (bind_run et)
  refine ⟨Word.buildOk_single e (ht.ok.trans hu.ok) (by rw [ht.rand, ur, Nat.zero_add])
    kt.valid lt, ?_, fun x ρ i => ?_, ?_⟩
  · change (body c).run'.2.size = _
    rw [e, ht.size, hu.size]
    exact Nat.add_comm _ _
  · refine (congrArg (List.foldr (· ^^^ ·) 0) (Word.output_list e lt x ρ i)).trans
      ((vt _).trans ?_)
    exact congrArg₂ (· + ·) (total_shares u x ρ 0) (total_shares u x ρ 1)
  · by_cases hn : 0 < n
    · refine isNI_of_transfer hn (body c) u t ds e lt hu.size ur vu ht fun P hp h => ?_
      obtain ⟨X, Y, cx, cy, tx⟩ := sim P ∅ hp (by simp [h])
      exact ⟨X, Y, cx, cy, tx.mono Finset.Subset.rfl Finset.subset_union_left⟩
    rw [show n - 1 = 0 by omega]
    exact isNI_zero _

/-- Pairwise masks replace the third product in each nonfinal round. -/
theorem full_cost (n k : ℕ) :
    gates (fullRefresh n k) + 1 + (ksRounds k - 1) * (2 * n ^ 2 - n) =
      ksAddGates n (ksRounds k) ∧
    words (fullRefresh n k) = ksAddRand n (ksRounds k) := by
  constructor
  · have h := iswGates_add n
    have hn : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    have np : n * (n - 1) + n = n ^ 2 := by
      cases n with
      | zero => rfl
      | succ n => rw [Nat.add_sub_cancel]; ring
    have e : roundGates (fullRefresh n k) + (2 * n ^ 2 - n) = 3 * iswGates n + 3 * n := by
      rw [roundGates, fullRefresh_size]
      omega
    rw [gates, ksAddGates, ← e, Nat.mul_add (ksRounds k - 1)]
    omega
  · have e : roundRand (fullRefresh n k) = 3 * (n * (n - 1) / 2) := by
      change 2 * (n * (n - 1) / 2) + n * (n - 1) / 2 = _
      omega
    rw [words, ksAddRand, e, Nat.add_assoc]

end RefreshKS

/-- All builder checks succeed for the pairwise instance. -/
theorem xorRefreshAdd_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (RefreshKS.words (fullRefresh n k))
      (RefreshKS.body (fullRefresh n k)) = true :=
  (RefreshKS.circuit_spec (RefreshKS.full n k)).1

/-- The pairwise instance computes the sum of the two Boolean secrets. -/
theorem xorRefreshAdd_implements (n k : ℕ) :
    Implements ((xorRefreshAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun x _ => x 0 + x 1) := (RefreshKS.circuit_spec (RefreshKS.full n k)).2.2.1

/-- The pairwise instance has noninterference at the full order. -/
theorem xorRefreshAdd_isNI (n k : ℕ) :
    IsNI ((xorRefreshAdd n k).toGadget (wordInterp k)) (n - 1) :=
  (RefreshKS.circuit_spec (RefreshKS.full n k)).2.2.2

/-- The pairwise instance protects against one fewer probe than shares. -/
theorem xorRefreshAdd_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((xorRefreshAdd (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (xorRefreshAdd_isNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k)

/-- The pairwise instance saves the all-ones gate and the cost difference of each refresh. -/
theorem xorRefreshAdd_savings (n k : ℕ) :
    (xorRefreshAdd n k).size + 1 + (ksRounds k - 1) * (2 * n ^ 2 - n) = (ksSecAdd n k).size ∧
    (xorRefreshAdd n k).randCount = (ksSecAdd n k).randCount := by
  obtain ⟨hg, hw⟩ := RefreshKS.full_cost n k
  rw [xorRefreshAdd, (RefreshKS.circuit_spec (RefreshKS.full n k)).2.1, ksSecAdd_size,
    ksSecAdd_randCount]
  exact ⟨by omega, hw⟩

end Masking.PINIConv
