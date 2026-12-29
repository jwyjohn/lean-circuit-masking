/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.KSExecution
public import Masking.Explore.PINIConv.KSSecurity
public import Masking.Security.MixedPINI.Conversions

/-!
# Arithmetic to Boolean conversion with prefix addition

Each arithmetic input share gets a fresh Boolean sharing. For probes `P` in
the region and output requests `O` with `P.card + O.card < n`, the adder
simulator requests at most `P.card + O.card` shares of each operand. Under
the same budget a resharing needs its arithmetic input only if its region
contains a probe. This gives SNI at order `n - 1` for the chain.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits Word BCZ Coron CGV

namespace KS

variable {k N base n : ℕ} {z : WireId}

private theorem reshare (s : Word.State k N) (a : WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (ha : Known base s [a]) (hr : base + s.nextRand + n ≤ N) :
    ∃ ys t, reshareM base z (n + 1) a s = (ys, t) ∧ Step s t (2 * n) n 0 ∧
      Known base t ys ∧ ys.length = n + 1 ∧ (∀ x, total t ys x = valAt s x a) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n + 1 → ∃ D : Finset WireId, D.card ≤ P.card ∧
          (∀ j ∈ D, j = a) ∧ Transfer base s t n D (P ∪ pick ys O) := by
  obtain ⟨ys, t, et, ht, ky, ly, st⟩ := sim_reshare s a hz vz ha hr
  obtain ⟨ys', t', et', _, _, _, vy, _⟩ := run_reshare s a hz vz (ha.valid a (by simp)) hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et.symm.trans et')
  refine ⟨ys, t, et, ht, ky, ly, vy, fun P O hP hc => ⟨_, ?_, ?_, st P O hP hc⟩⟩
  · split
    · simp
    · rename_i h
      exact Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
  · split <;> simp

private theorem add_all (s : Word.State k N) (rest acc : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hx : Known base s rest) (hc : Known base s acc)
    (lc : acc.length = n + 1)
    (hr : base + s.nextRand + rest.length * (n + ksAddRand (n + 1) (ksRounds k)) ≤ N) :
    ∃ zs t, ksAddAllM base z (n + 1) rest acc s = (zs, t) ∧
      Step s t (rest.length * (2 * n + ksAddGates (n + 1) (ksRounds k)))
        (rest.length * (n + ksAddRand (n + 1) (ksRounds k)))
        (rest.length * ksAddAnds (n + 1) (ksRounds k)) ∧
      Known base t zs ∧ zs.length = n + 1 ∧
      (∀ x, total t zs x = total s acc x + (rest.map (valAt s x)).sum) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n + 1 → ∃ (C : Finset (Fin (n + 1))) (D : Finset WireId),
          C.card ≤ P.card + O.card ∧ D.card ≤ P.card ∧ (∀ j ∈ D, j ∈ rest) ∧
          Transfer base s t (rest.length * (n + ksAddRand (n + 1) (ksRounds k)))
            (pick acc C ∪ D) (P ∪ pick zs O) := by
  induction rest generalizing s acc with
  | nil =>
    refine ⟨acc, s, rfl, by simpa using Step.refl s, hc, lc, fun x => by simp,
      fun P O hP _ => ⟨O, ∅, by simp, by simp, by simp, ?_⟩⟩
    rw [region_empty hP, Finset.union_empty, Finset.empty_union, List.length_nil, Nat.zero_mul]
    exact Transfer.refl hc (by omega) fun _ hj => pick_mem lc hj
  | cons a rest ih =>
    rw [List.length_cons, Nat.succ_mul] at hr
    have ha : Known base s [a] := fun j hj => hx j (by simp [List.mem_singleton.mp hj])
    have hk : Known base s rest := fun j hj => hx j (List.mem_cons_of_mem _ hj)
    obtain ⟨ys, u, eu, hu, ky, ly, vy, su⟩ := reshare (n := n) s a hz vz ha (by omega)
    have vu (x) := (hu.old x _ hz).trans (vz x)
    have room : base + u.nextRand + ksAddRand (n + 1) (ksRounds k) ≤ N := by
      rw [hu.rand]
      omega
    obtain ⟨bs, v, ev, hv, kb, lb, sv⟩ :=
      sim_add (ksRounds k) u acc ys (hu.valid hz) vu (hc.keep hu) ky lc ly room
    have huv := hu.trans hv
    obtain ⟨zs, t, et, ht, kz, lz, vt, st⟩ := ih v bs (huv.valid hz)
      (fun x => (huv.old _ _ hz).trans (vz x)) (hk.keep huv) kb lb (by rw [huv.rand]; omega)
    refine ⟨zs, t, ?_, (huv.trans ht).cast ?_ ?_ ?_, kz, lz,
      fun x => ?_, fun P O hP hcard => ?_⟩
    · rw [ksAddAllM]
      exact (bind_run eu).trans ((bind_run ev).trans et)
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega
    · obtain ⟨bs', v', ev', _, _, _, vb⟩ := run_add _ (one_le_ksRounds k)
        (le_two_pow_ksRounds k) u acc ys (hu.valid hz) vu (hu.keep hc.valid) ky.valid lc ly room
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ev.symm.trans ev')
      rw [vt, vb, total_keep hu hc.valid, vy, huv.map hk.valid, List.map_cons, List.sum_cons,
        add_assoc]
    obtain ⟨P₁, R, c₁, h₁, hR, m₁⟩ := split_region s u t P hP
    obtain ⟨P₂, P₃, c₂, h₂, h₃, m₂⟩ := split_region u v t R hR
    obtain ⟨C, D, cC, cD, hD, t₃⟩ := st P₃ O h₃ (by omega)
    obtain ⟨X, Y, cX, cY, t₂⟩ := sv P₂ C h₂ (by omega)
    obtain ⟨A, cA, hA, t₁⟩ := su P₁ Y h₁ (by omega)
    have t₂₃ := join_keep t₂ t₃ m₂ D (hk.keep hu) hD Finset.Subset.rfl
    have h := join_keep t₁ t₂₃ m₁ (pick acc X ∪ D) (hc.append hk)
      (fun j hj => (Finset.mem_union.mp hj).elim
        (fun e => List.mem_append_left _ (pick_mem lc e))
        (fun e => List.mem_append_right _ (hD j e))) (by
          rw [Finset.union_assoc, Finset.union_left_comm])
    refine ⟨X, A ∪ D, by omega, (Finset.card_union_le _ _).trans (by omega), ?_,
      (h.mono ?_ Finset.Subset.rfl).cast ?_⟩
    · intro j hj
      exact List.mem_cons.mpr ((Finset.mem_union.mp hj).imp (hA j) (hD j))
    · rw [Finset.union_left_comm]
    · rw [List.length_cons, Nat.succ_mul rest.length]
      omega

/-- Add `n` mask words to a Boolean accumulator. Below the share count,
only probes in the fold can require mask words. -/
theorem add_masks (s : Word.State k N) (rs xs : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hr : Known base s rs) (hx : Known base s xs)
    (lr : rs.length = n) (lx : xs.length = n + 1)
    (room : base + s.nextRand + n * (n + ksAddRand (n + 1) (ksRounds k)) ≤ N) :
    ∃ ys t, ksAddAllM base z (n + 1) rs xs s = (ys, t) ∧
      Step s t (n * (2 * n + ksAddGates (n + 1) (ksRounds k)))
        (n * (n + ksAddRand (n + 1) (ksRounds k))) (n * ksAddAnds (n + 1) (ksRounds k)) ∧
      Known base t ys ∧ ys.length = n + 1 ∧
      (∀ x, total t ys x = total s xs x + (rs.map (valAt s x)).sum) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n + 1 → ∃ (C : Finset (Fin (n + 1))) (D : Finset WireId),
          C.card ≤ P.card + O.card ∧ D.card ≤ P.card ∧ (∀ j ∈ D, j ∈ rs) ∧
          Transfer base s t (n * (n + ksAddRand (n + 1) (ksRounds k)))
            (pick xs C ∪ D) (P ∪ pick ys O) := by
  subst n
  exact add_all s rs xs hz vz hr hx lx room

private theorem convert (s : Word.State k N) (a : WireId) (rest : List WireId) (hl : rest.length = n)
    (hz : z < N + s.size) (vz : ∀ x, valAt s x z = 0) (hx : Known base s (a :: rest))
    (hr : base + s.nextRand + ksCgvRand (n + 1) k ≤ N) :
    ∃ zs t, ksA2BM base z (a :: rest) s = (zs, t) ∧
      Step s t (ksCgvGates (n + 1) k) (ksCgvRand (n + 1) k)
        (n * ksAddAnds (n + 1) (ksRounds k)) ∧
      Known base t zs ∧ zs.length = n + 1 ∧
      (∀ x, total t zs x = ((a :: rest).map (valAt s x)).sum) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n + 1 → ∃ D : Finset WireId, D.card ≤ P.card ∧
          (∀ j ∈ D, j ∈ a :: rest) ∧
          Transfer base s t (ksCgvRand (n + 1) k) D (P ∪ pick zs O) := by
  subst n
  rw [ksCgvRand, Nat.add_sub_cancel] at hr
  have ha : Known base s [a] := fun j hj => hx j (by simp [List.mem_singleton.mp hj])
  have hk : Known base s rest := fun j hj => hx j (List.mem_cons_of_mem _ hj)
  obtain ⟨ys, u, eu, hu, ky, ly, vy, su⟩ := reshare (n := rest.length) s a hz vz ha (by omega)
  obtain ⟨zs, t, et, ht, kz, lz, vt, st⟩ := add_all u rest ys (hu.valid hz)
    (fun x => (hu.old _ _ hz).trans (vz x)) (hk.keep hu) ky ly (by rw [hu.rand]; omega)
  refine ⟨zs, t, ?_, (hu.trans ht).cast ?_ ?_ (Nat.zero_add _), kz, lz, fun x => ?_,
    fun P O hP hc => ?_⟩
  · rw [ksA2BM]
    exact (bind_run eu).trans et
  · rw [ksCgvGates, Nat.add_sub_cancel]
  · rw [ksCgvRand, Nat.add_sub_cancel]
  · rw [vt, vy, hu.map hk.valid, List.map_cons, List.sum_cons]
  obtain ⟨P₁, P₂, c₁, h₁, h₂, m₁⟩ := split_region s u t P hP
  obtain ⟨C, D, cC, cD, hD, t₂⟩ := st P₂ O h₂ (by omega)
  obtain ⟨A, cA, hA, t₁⟩ := su P₁ C h₁ (by omega)
  refine ⟨A ∪ D, (Finset.card_union_le _ _).trans (by omega), fun j hj => ?_,
    (join_keep t₁ t₂ m₁ D hk hD Finset.Subset.rfl).cast ?_⟩
  · exact List.mem_cons.mpr ((Finset.mem_union.mp hj).imp (hA j) (hD j))
  · rw [ksCgvRand, Nat.add_sub_cancel]

private theorem top (n k : ℕ) :
    ∃ (u t : Word.State k (1 * (n + 1) + ksCgvRand (n + 1) k)) (ds : List WireId),
      u.size = 1 ∧ u.nextRand = 0 ∧ (∀ x, valAt u x (1 * (n + 1) + ksCgvRand (n + 1) k) = 0) ∧
      (ksCgvA2BBody (n + 1) k).run' = ([ds], t) ∧
      Step (BuildState.empty _ _) t (ksCgvGates (n + 1) k + 1) (ksCgvRand (n + 1) k)
        (n * ksAddAnds (n + 1) (ksRounds k)) ∧
      Step u t (ksCgvGates (n + 1) k) (ksCgvRand (n + 1) k)
        (n * ksAddAnds (n + 1) (ksRounds k)) ∧
      Valid t ds ∧ ds.length = n + 1 ∧
      (∀ x, total t ds x = ((shareIds (n + 1) 0).map (valAt u x)).sum) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))),
        (∀ j ∈ P, Region (randId 1 (n + 1) 0) u t j) → P.card + O.card < n + 1 →
          ∃ D : Finset WireId, D.card ≤ P.card ∧ (∀ j ∈ D, j ∈ shareIds (n + 1) 0) ∧
            Transfer (randId 1 (n + 1) 0) u t (ksCgvRand (n + 1) k) D (P ∪ pick ds O) := by
  let s := BuildState.empty (wordSignature k) (1 * (n + 1) + ksCgvRand (n + 1) k)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have hx := known_shares u 0 (by decide)
  have hr : randId 1 (n + 1) 0 + u.nextRand + ksCgvRand (n + 1) k ≤
      1 * (n + 1) + ksCgvRand (n + 1) k := by rw [ur]; exact le_rfl
  obtain ⟨a, rest, hs⟩ : ∃ a rest, shareIds (n + 1) 0 = a :: rest := by
    simp [shareIds, List.range_succ_eq_map]
  have hl : rest.length = n := by simpa [shareIds] using (congrArg List.length hs).symm
  have e : ksCgvA2BBody (n + 1) k s = (do
      let cs ← ksA2BM (randId 1 (n + 1) 0) (1 * (n + 1) + ksCgvRand (n + 1) k)
        (shareIds (n + 1) 0)
      pure [cs]) u := bind_run eu
  rw [hs] at hx e ⊢
  obtain ⟨ds, t, et, ht, kd, ld, vt, sim⟩ := convert u a rest hl hu.last vu hx hr
  exact ⟨u, t, ds, hu.size, ur, vu, e.trans (bind_run et),
    (hu.trans ht).cast (Nat.add_comm _ _) (Nat.zero_add _) (Nat.zero_add _), ht, kd.valid, ld,
    vt, sim⟩

private theorem run_conversion (n k : ℕ) :
    ∃ (ds : List WireId) (t : Word.State k (1 * n + ksCgvRand n k)),
      (ksCgvA2BBody n k).run' = ([ds], t) ∧
      Step (BuildState.empty _ _) t (ksCgvGates n k + 1) (ksCgvRand n k)
        ((n - 1) * ksAddAnds n (ksRounds k)) ∧ Valid t ds ∧ ds.length = n ∧
      ∀ (x : Fin 1 → Words n k) (ρ : Words (ksCgvRand n k) k),
        total t ds (inputs x ρ) = ∑ j, x 0 j := by
  cases n with
  | zero =>
    let s := BuildState.empty (wordSignature k) (1 * 0 + ksCgvRand 0 k)
    obtain ⟨u, eu, hu, _⟩ := run_const s 0
    have r₀ : ksCgvRand 0 k = 0 := by simp [ksCgvRand]
    exact ⟨[], u, bind_run eu, hu.cast (by simp [ksCgvGates]) r₀.symm (by simp),
      by simp [Valid], rfl, fun _ _ => rfl⟩
  | succ n =>
    obtain ⟨u, t, ds, _, _, _, et, ht, _, hd, ld, vt, _⟩ := top n k
    refine ⟨ds, t, et, ht, hd, ld, fun x ρ => ?_⟩
    rw [vt]
    exact (congrArg List.sum (map_shares u x ρ 0)).trans List.sum_ofFn

end KS

/-- The converted Boolean shares decode to the arithmetic input secret. -/
theorem ksCgvA2B_implements (n k : ℕ) :
    Implements ((ksCgvA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (xorEncoding n k) (fun s => s) := by
  obtain ⟨ds, t, et, _, _, ld, vt⟩ := KS.run_conversion n k
  intro x ρ i
  have h := Word.output_list et ld x ρ i
  rw [Subsingleton.elim i 0] at h ⊢
  exact (congrArg (List.foldr (· ^^^ ·) 0) h).trans (vt x ρ)

/-- The prefix conversion passes all builder checks. -/
theorem ksCgvA2B_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (ksCgvRand n k) (ksCgvA2BBody n k) = true := by
  obtain ⟨_, _, et, ht, hd, ld, _⟩ := KS.run_conversion n k
  exact Word.buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hd ld

/-- Each output position selects a program wire. -/
theorem ksCgvA2B_wellFormed (n k : ℕ) : (ksCgvA2B n k).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (ksCgvA2B_buildOk n k)

/-- The input layout contains each share and each random word. -/
theorem ksCgvA2B_complete (n k : ℕ) : (ksCgvA2B n k).Complete :=
  MaskedCircuit.complete_build _ _ _ _ _ _

/-- At order `n - 1` the simulator requests at most `P.card` arithmetic shares
for the internal probes `P` and the allowed output requests. -/
theorem ksCgvA2B_isSNI (n k : ℕ) :
    IsSNI ((ksCgvA2B n k).toGadget (wordInterp k)) (n - 1) := by
  cases n with
  | zero => exact isSNI_zero _
  | succ n =>
    obtain ⟨u, t, ds, us, ur, vu, et, _, ht, _, ld, _, sim⟩ := KS.top n k
    intro P O hP
    obtain ⟨raw, Q, hc, hQ, obs⟩ :=
      secure_top (ksCgvA2BBody (n + 1) k) u t ds et ld us ur vu ht P
    replace hc : raw.card + Q.card ≤ P.card := hc
    have cO : (O.image Prod.snd).card ≤ O.card := Finset.card_image_le
    obtain ⟨D, cD, hD, h⟩ := sim Q (O.image Prod.snd) hQ (by omega)
    refine ⟨fun i => CGV.sharesIn (n + 1) i (raw ∪ D), fun i => ?_, fun x y hxy => ?_⟩
    · have := Finset.card_union_le raw D
      exact (card_sharesIn (n + 1) i (raw ∪ D)).trans (by omega)
    have share (i : Fin 1) (j : Fin (n + 1)) (hj : shareId (n + 1) i j ∈ raw ∪ D) :
        x i j = y i j := hxy i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    refine obs O D h x y (fun i j hj => share i j (Finset.mem_union_left _ hj)) fun j hj => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (hD j hj)
    have e := share 0 ⟨l, List.mem_range.mp hl⟩ (Finset.mem_union_right _ hj)
    exact (Word.valAt_share u x _ 0 ⟨l, List.mem_range.mp hl⟩).trans
      (e.trans (Word.valAt_share u y _ 0 ⟨l, List.mem_range.mp hl⟩).symm)

/-- The prefix conversion has PINI at every order. -/
theorem ksCgvA2B_isPINI (n k t : ℕ) :
    IsPINI ((ksCgvA2B n k).toGadget (wordInterp k)) t :=
  (ksCgvA2B_isSNI n k).isPINI_each_order t

/-- The prefix conversion protects arithmetic inputs with `n + 1` shares against `n` probes. -/
theorem ksCgvA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((ksCgvA2B (n + 1) k).toGadget (wordInterp k))
      (addEncoding (n + 1) (BitVec k)) n :=
  (ksCgvA2B_isSNI (n + 1) k).isProbingSecure (addEncoding_isPrivate n (BitVec k))

/-- Exact gate count including the initial zero gate. -/
theorem ksCgvA2B_size (n k : ℕ) : (ksCgvA2B n k).size = ksCgvGates n k + 1 := by
  obtain ⟨_, _, et, ht, _⟩ := KS.run_conversion n k
  simp [ksCgvA2B, MaskedCircuit.build, et, ht.size, BuildState.empty]

/-- Exact number of random words. -/
theorem ksCgvA2B_randCount (n k : ℕ) : (ksCgvA2B n k).randCount = ksCgvRand n k := rfl

/-- Only the additions contribute operations outside the XOR-affine basis. -/
theorem ksCgvA2B_xorNonlinearCount (n k : ℕ) :
    (ksCgvA2B n k).xorNonlinearCount = (n - 1) * ksAddAnds n (ksRounds k) := by
  obtain ⟨_, _, et, ht, _⟩ := KS.run_conversion n k
  have h := congrArg (fun s : Word.State k (1 * n + ksCgvRand n k) =>
    countOps s.program (fun op => !op.IsXorAffine)) (congrArg Prod.snd et)
  exact h.trans (ht.cost.trans (Nat.zero_add _))

end Masking.PINIConv
