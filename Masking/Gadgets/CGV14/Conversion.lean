/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Circuit

/-!
# The secure addition and the conversion of Coron, Großschädl and Vadnala (CHES 2014)

This file has the statements about the circuits `Masking.secAdd n k` and `Masking.cgvA2B n k`.

## Main statements

* `Masking.secAdd_buildOk`, `Masking.cgvA2B_buildOk`: the programs give correct circuits.
* `Masking.secAdd_size`, `Masking.secAddGates_eq`: the secure addition has `3 * n ^ 2 * k + 1`
  gates for `1 ≤ k`.
* `Masking.cgvA2B_size`, `Masking.cgvA2BGates_le`: the conversion has at most
  `5 * n ^ 3 * k + 1` gates for `1 ≤ k`.
* `Masking.secAdd_implements`: the secure addition adds the secrets modulo `2 ^ k`.
* `Masking.cgvA2B_implements`: the conversion keeps the secret.
* `Masking.secAdd_isNI`: the secure addition is `(n - 1)`-NI.
* `Masking.cgvA2B_isSNI`: the conversion is `(n - 1)`-SNI.

## Implementation notes

The paper uses the model of Ishai, Sahai and Wagner with `n ≥ 2 t + 1` shares for `t` probes.
The statements of this file are for `n - 1` probes. The proofs are derivations of this project.

## References

* J.-S. Coron, J. Großschädl, P. K. Vadnala, *Secure Conversion between Boolean and Arithmetic
  Masking of Any Order*, CHES 2014. The source for this file is the slides of the authors.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Formulas for the costs -/

/-- The gate count of the ISW multiplication and two linear layers. -/
theorem iswGates_add (n : ℕ) : iswGates n + 2 * n = 3 * n ^ 2 := by
  have h := ISW.pairs_square n
  have h' := CGV.pairs_length n
  rw [iswGates, pow_two]
  omega

/-- The gate count of the secure addition is of the order `n ^ 2 * k`. -/
theorem secAddGates_eq (n k : ℕ) (hk : 1 ≤ k) : secAddGates n k = 3 * n ^ 2 * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := iswGates_add n
  rw [secAddGates, Nat.add_sub_cancel, h, Nat.mul_succ, Nat.mul_comm m]
  omega

/-- The number of random values of the secure addition. -/
theorem secAddRand_eq (n k : ℕ) (hk : 1 ≤ k) : secAddRand n k = k * (n * (n - 1) / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [secAddRand, Nat.add_sub_cancel, Nat.succ_mul, Nat.add_comm]

/-- The number of AND gates of the secure addition. -/
theorem secAddAnds_eq (n k : ℕ) (hk : 1 ≤ k) : CGV.secAddAnds n k = n ^ 2 * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [CGV.secAddAnds, Nat.add_sub_cancel, Nat.mul_succ, Nat.mul_comm m, pow_two, Nat.add_comm]

/-- The gate count of the conversion. -/
theorem cgvA2BGates_eq (n k : ℕ) (hk : 1 ≤ k) :
    cgvA2BGates n k = (n - 1) * (2 * n + 3 * n ^ 2 * k) := by
  rw [cgvA2BGates, secAddGates_eq n k hk]
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    ring

/-- The number of random values of the conversion. -/
theorem cgvA2BRand_eq (n k : ℕ) (hk : 1 ≤ k) :
    cgvA2BRand n k = (n - 1) * (n + k * (n * (n - 1) / 2)) := by
  rw [cgvA2BRand, secAddRand_eq n k hk]
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    ring

/-- The gate count of the conversion is at most of the order `n ^ 3 * k`. -/
theorem cgvA2BGates_le (n k : ℕ) (hk : 1 ≤ k) : cgvA2BGates n k ≤ 5 * n ^ 3 * k := by
  rw [cgvA2BGates_eq n k hk]
  have h₁ : n ≤ n ^ 2 * k := by
    calc
      n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
      _ ≤ n ^ 2 * k := Nat.le_mul_of_pos_right _ hk
  calc
    _ ≤ n * (5 * (n ^ 2 * k)) := Nat.mul_le_mul (Nat.sub_le _ _) (by rw [Nat.mul_assoc 3]; omega)
    _ = 5 * n ^ 3 * k := by ring

namespace CGV

open Word BCZ Coron

/-! ### Execution of the secure addition -/

/-- The run of the program `secAddBody` with its simulator. -/
private theorem top_add (n k : ℕ) :
    ∃ (u t : Word.State k (2 * n + secAddRand n k)) (ds : List WireId),
      u.size = 1 ∧ u.nextRand = 0 ∧ (∀ x, valAt u x (2 * n + secAddRand n k) = 0) ∧
      (secAddBody n k).run' = ([ds], t) ∧
      Step (BuildState.empty _ _) t (secAddGates n k + 1) (secAddRand n k) (secAddAnds n k) ∧
      Step u t (secAddGates n k) (secAddRand n k) (secAddAnds n k) ∧
      Valid t ds ∧ ds.length = n ∧
      (∀ x, total t ds x = total u (shareIds n 0) x + total u (shareIds n 1) x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region (randId 2 n 0) u t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n), X.card ≤ P.card + O.card ∧
          Y.card ≤ P.card + O.card ∧ Transfer (randId 2 n 0) u t (secAddRand n k)
            (pick (shareIds n 0) X ∪ pick (shareIds n 1) Y) (P ∪ pick ds O) := by
  let s := BuildState.empty (wordSignature k) (2 * n + secAddRand n k)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have hl (i : ℕ) : (shareIds n i).length = n := by simp [shareIds]
  have hx := known_shares u 0 (by decide)
  have hy := known_shares u 1 (by decide)
  have hr : randId 2 n 0 + u.nextRand + secAddRand n k ≤ 2 * n + secAddRand n k := by
    rw [ur]
    exact le_rfl
  obtain ⟨ds, t, et, ht, kd, ld, sim⟩ :=
    sim_secAdd u (shareIds n 0) (shareIds n 1) hu.last vu hx hy (hl 0) (hl 1) hr
  obtain ⟨ds', t', et', _, _, _, vt⟩ := run_secAdd u (shareIds n 0) (shareIds n 1) hu.last vu
    hx.valid hy.valid (hl 0) (hl 1) hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et.symm.trans et')
  exact ⟨u, t, ds, hu.size, ur, vu, (bind_run eu).trans (bind_run et),
    (hu.trans ht).cast (Nat.add_comm _ _) (Nat.zero_add _) (Nat.zero_add _), ht, kd.valid, ld,
    vt, sim⟩

/-! ### Execution of the conversion -/

/-- The run of the program `cgvA2BBody` with its simulator. -/
private theorem top_a2b (n k : ℕ) :
    ∃ (u t : Word.State k (1 * (n + 1) + cgvA2BRand (n + 1) k)) (ds : List WireId),
      u.size = 1 ∧ u.nextRand = 0 ∧ (∀ x, valAt u x (1 * (n + 1) + cgvA2BRand (n + 1) k) = 0) ∧
      (cgvA2BBody (n + 1) k).run' = ([ds], t) ∧
      Step (BuildState.empty _ _) t (cgvA2BGates (n + 1) k + 1) (cgvA2BRand (n + 1) k)
        (n * secAddAnds (n + 1) k) ∧
      Step u t (cgvA2BGates (n + 1) k) (cgvA2BRand (n + 1) k) (n * secAddAnds (n + 1) k) ∧
      Valid t ds ∧ ds.length = n + 1 ∧
      (∀ x, total t ds x = ((shareIds (n + 1) 0).map (valAt u x)).sum) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin (n + 1))),
        (∀ j ∈ P, Region (randId 1 (n + 1) 0) u t j) → P.card + O.card < n + 1 →
          ∃ D : Finset WireId, D.card ≤ P.card ∧ (∀ j ∈ D, j ∈ shareIds (n + 1) 0) ∧
            Transfer (randId 1 (n + 1) 0) u t (cgvA2BRand (n + 1) k) D (P ∪ pick ds O) := by
  let s := BuildState.empty (wordSignature k) (1 * (n + 1) + cgvA2BRand (n + 1) k)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have hx := known_shares u 0 (by decide)
  have hr : randId 1 (n + 1) 0 + u.nextRand + cgvA2BRand (n + 1) k ≤
      1 * (n + 1) + cgvA2BRand (n + 1) k := by
    rw [ur]
    exact le_rfl
  obtain ⟨a, rest, hs⟩ : ∃ a rest, shareIds (n + 1) 0 = a :: rest := by
    simp [shareIds, List.range_succ_eq_map]
  have hl : rest.length = n := by
    have h := congrArg List.length hs
    simpa [shareIds] using h.symm
  have et₀ : cgvA2BBody (n + 1) k s = (do
      let cs ← cgvA2BM (randId 1 (n + 1) 0) (1 * (n + 1) + cgvA2BRand (n + 1) k)
        (shareIds (n + 1) 0)
      pure [cs]) u := bind_run eu
  rw [hs] at hx et₀ ⊢
  obtain ⟨ds, t, et, ht, kd, ld, vt, sim⟩ := sim_a2b u a rest hl hu.last vu hx hr
  exact ⟨u, t, ds, hu.size, ur, vu, et₀.trans (bind_run et),
    (hu.trans ht).cast (Nat.add_comm _ _) (Nat.zero_add _) (Nat.zero_add _), ht, kd.valid, ld,
    vt, sim⟩

/-- The run of the program `cgvA2BBody` for each number of shares. -/
private theorem run_a2b (n k : ℕ) :
    ∃ (ds : List WireId) (t : Word.State k (1 * n + cgvA2BRand n k)),
      (cgvA2BBody n k).run' = ([ds], t) ∧
      Step (BuildState.empty _ _) t (cgvA2BGates n k + 1) (cgvA2BRand n k)
        ((n - 1) * secAddAnds n k) ∧ Valid t ds ∧ ds.length = n ∧
      ∀ (x : Fin 1 → Words n k) (ρ : Words (cgvA2BRand n k) k),
        total t ds (inputs x ρ) = ∑ j, x 0 j := by
  cases n with
  | zero =>
    let s := BuildState.empty (wordSignature k) (1 * 0 + cgvA2BRand 0 k)
    obtain ⟨u, eu, hu, vu⟩ := run_const s 0
    have r₀ : cgvA2BRand 0 k = 0 := by simp [cgvA2BRand]
    refine ⟨[], u, bind_run eu, hu.cast (by simp [cgvA2BGates]) r₀.symm (by simp),
      by simp [Valid], rfl, fun x ρ => rfl⟩
  | succ n =>
    obtain ⟨u, t, ds, _, _, _, et, ht, _, hd, ld, vt, _⟩ := top_a2b n k
    refine ⟨ds, t, et, ht, hd, ld, fun x ρ => ?_⟩
    rw [vt]
    exact (congrArg List.sum (map_shares u x ρ 0)).trans (List.sum_ofFn)

end CGV

/-! ### Build flags and costs -/

/-- The program of the secure addition gives a correct circuit description. -/
theorem secAdd_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (secAddRand n k) (secAddBody n k) = true := by
  obtain ⟨_, t, ds, _, _, _, et, ht, _, hd, ld, _⟩ := CGV.top_add n k
  exact Word.buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hd ld

/-- The gate count of the secure addition. One gate is the constant zero. -/
theorem secAdd_size (n k : ℕ) : (secAdd n k).size = secAddGates n k + 1 := by
  obtain ⟨_, t, ds, _, _, _, et, ht, _⟩ := CGV.top_add n k
  simp [secAdd, MaskedCircuit.build, et, ht.size, BuildState.empty]

/-- The number of random values of the secure addition circuit. -/
theorem secAdd_randCount (n k : ℕ) : (secAdd n k).randCount = secAddRand n k := rfl

/-- The gates of the secure addition that are not XOR-affine are its AND gates. -/
theorem secAdd_xorNonlinearCount (n k : ℕ) :
    (secAdd n k).xorNonlinearCount = CGV.secAddAnds n k := by
  obtain ⟨_, t, ds, _, _, _, et, ht, _⟩ := CGV.top_add n k
  have h := congrArg (fun s : Word.State k (2 * n + secAddRand n k) =>
    countOps s.program (fun op => !op.IsXorAffine)) (congrArg Prod.snd et)
  exact h.trans (ht.cost.trans (Nat.zero_add _))

/-- The program of the conversion gives a correct circuit description. -/
theorem cgvA2B_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (cgvA2BRand n k) (cgvA2BBody n k) = true := by
  obtain ⟨ds, t, et, ht, hd, ld, _⟩ := CGV.run_a2b n k
  exact Word.buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hd ld

/-- The gate count of the conversion. One gate is the constant zero. -/
theorem cgvA2B_size (n k : ℕ) : (cgvA2B n k).size = cgvA2BGates n k + 1 := by
  obtain ⟨ds, t, et, ht, _⟩ := CGV.run_a2b n k
  simp [cgvA2B, MaskedCircuit.build, et, ht.size, BuildState.empty]

/-- The number of random values of the conversion circuit. -/
theorem cgvA2B_randCount (n k : ℕ) : (cgvA2B n k).randCount = cgvA2BRand n k := rfl

/-! ### Correctness -/

/-- Correctness: the secure addition adds the secrets modulo `2 ^ k`. -/
theorem secAdd_implements (n k : ℕ) :
    Implements ((secAdd n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) := by
  obtain ⟨u, t, ds, _, _, _, et, _, _, _, ld, vt, _⟩ := CGV.top_add n k
  intro x ρ i
  have h := Word.output_list et ld x ρ i
  refine (congrArg (List.foldr (· ^^^ ·) 0) h).trans ((vt _).trans ?_)
  exact congrArg₂ (· + ·) (CGV.total_shares u x ρ 0) (CGV.total_shares u x ρ 1)

/-- Correctness: the conversion keeps the secret. -/
theorem cgvA2B_implements (n k : ℕ) :
    Implements ((cgvA2B n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (xorEncoding n k) (fun s => s) := by
  obtain ⟨ds, t, et, _, _, ld, vt⟩ := CGV.run_a2b n k
  intro x ρ i
  have h := Word.output_list et ld x ρ i
  rw [Subsingleton.elim i 0] at h ⊢
  exact (congrArg (List.foldr (· ^^^ ·) 0) h).trans (vt x ρ)

/-! ### Security -/

/-- The secure addition is `(n - 1)`-NI for each number of shares and each word size. -/
theorem secAdd_isNI (n k : ℕ) : IsNI ((secAdd n k).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : n = 0
  · rw [show n - 1 = 0 by omega]
    exact isNI_zero _
  obtain ⟨u, t, ds, us, ur, vu, et, _, ht, _, ld, _, sim⟩ := CGV.top_add n k
  intro P hP
  obtain ⟨raw, Q, hc, hQ, top⟩ := CGV.secure_top (secAddBody n k) u t ds et ld us ur vu ht P
  replace hc : raw.card + Q.card ≤ P.card := hc
  obtain ⟨X, Y, cX, cY, h⟩ := sim Q ∅ hQ (by rw [Finset.card_empty]; omega)
  rw [Finset.card_empty] at cX cY
  refine ⟨fun i => CGV.sharesIn n i raw ∪ if i = 0 then X else Y, fun i => ?_, ?_⟩
  · have h₁ := Finset.card_union_le (CGV.sharesIn n i raw) (if i = 0 then X else Y)
    have h₂ := CGV.card_sharesIn n i raw
    have h₃ : (if i = 0 then X else Y).card ≤ Q.card := by split <;> omega
    exact h₁.trans (by omega)
  have full : Simulatable (((secAdd n k).toGadget (wordInterp k)).obs
      (P ∪ ((secAdd n k).toGadget (wordInterp k)).outWires ∅))
      fun i => CGV.sharesIn n i raw ∪ if i = 0 then X else Y := by
    intro x y hxy
    refine top ∅ _ (by simpa using h) x y (fun i j hj => ?_) fun j hj => ?_
    · exact hxy i j (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    · rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact (CGV.read_shares u x _ 0 i).trans ((hxy 0 i (Finset.mem_union_right _
          (by simpa using hi))).trans (CGV.read_shares u y _ 0 i).symm)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact (CGV.read_shares u x _ 1 i).trans ((hxy 1 i (Finset.mem_union_right _
          (by simpa using hi))).trans (CGV.read_shares u y _ 1 i).symm)
  exact full.restrict_obs Finset.subset_union_left

/-- The secure addition with `n + 1` shares is secure for `n` probes. -/
theorem secAdd_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((secAdd (n + 1) k).toGadget (wordInterp k)) (xorEncoding (n + 1) k) n :=
  (secAdd_isNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k)

/-- The conversion is `(n - 1)`-SNI for each number of shares and each word size. -/
theorem cgvA2B_isSNI (n k : ℕ) : IsSNI ((cgvA2B n k).toGadget (wordInterp k)) (n - 1) := by
  cases n with
  | zero => exact isSNI_zero _
  | succ n =>
    obtain ⟨u, t, ds, us, ur, vu, et, _, ht, _, ld, _, sim⟩ := CGV.top_a2b n k
    intro P O hP
    obtain ⟨raw, Q, hc, hQ, top⟩ :=
      CGV.secure_top (cgvA2BBody (n + 1) k) u t ds et ld us ur vu ht P
    replace hc : raw.card + Q.card ≤ P.card := hc
    have cO : (O.image Prod.snd).card ≤ O.card := Finset.card_image_le
    obtain ⟨D, cD, hD, h⟩ := sim Q (O.image Prod.snd) hQ (by omega)
    refine ⟨fun i => CGV.sharesIn (n + 1) i (raw ∪ D), fun i => ?_, fun x y hxy => ?_⟩
    · have h₁ := CGV.card_sharesIn (n + 1) i (raw ∪ D)
      have h₂ := Finset.card_union_le raw D
      exact h₁.trans (by omega)
    have share (i : Fin 1) (j : Fin (n + 1)) (hj : shareId (n + 1) i j ∈ raw ∪ D) :
        x i j = y i j := hxy i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    refine top O D h x y (fun i j hj => share i j (Finset.mem_union_left _ hj)) fun j hj => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (hD j hj)
    have e := share 0 ⟨l, List.mem_range.mp hl⟩ (Finset.mem_union_right _ hj)
    exact (Word.valAt_share u x _ 0 ⟨l, List.mem_range.mp hl⟩).trans
      (e.trans (Word.valAt_share u y _ 0 ⟨l, List.mem_range.mp hl⟩).symm)

/-- The conversion is `(n - 1)`-NI. -/
theorem cgvA2B_isNI (n k : ℕ) : IsNI ((cgvA2B n k).toGadget (wordInterp k)) (n - 1) :=
  (cgvA2B_isSNI n k).isNI

/-- The conversion with `n + 1` shares is secure for `n` probes. -/
theorem cgvA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((cgvA2B (n + 1) k).toGadget (wordInterp k))
      (addEncoding (n + 1) (BitVec k)) n :=
  (cgvA2B_isSNI (n + 1) k).isProbingSecure (addEncoding_isPrivate n (BitVec k))

end Masking
