/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Coron17.Simulation
public import Masking.Gadgets.Coron17.Uniform

/-!
# The high-order conversion of Coron (CHES 2017)

The circuit `Masking.coronB2A n k` changes `n` Boolean shares into `n` arithmetic shares on
`k`-bit words. This file has the statements about the circuit.

## Main statements

* `Masking.coronB2A_buildOk`: the program gives a well-formed circuit description.
* `Masking.coronB2A_size`, `Masking.coronB2A_randCount`: the costs of the circuit.
* `Masking.coronGates_add_coronRand`: the relation between the gate count of the program
  `Masking.coronCM` and the operation count `Masking.coronOps`.
* `Masking.coronB2A_size_add_coronRand`: the same relation for the full circuit.
* `Masking.coronB2A_implements`: the conversion keeps the secret.
* `Masking.coronB2A_isSNI`: the conversion is `(n - 1)`-SNI for each `n` and each `k`.
* `Masking.coronB2A_isUniform_output`: for each fixed input sharing, uniform random values give a
  uniform output sharing of the secret.

## Implementation notes

The function `Masking.coronOps` counts the generation of a random value as one operation. The gate
count of this library does not include the random values. One more difference stays. It is two
operations for an even `n ≥ 3` and three operations for an odd `n ≥ 3`, at each level of the
recursion. The function `Masking.coronSelect` counts this difference. Its documentation gives an
interpretation, which is a derivation of this project.

The full circuit has one more gate than the program `Masking.coronCM`: the constant zero.

## References

* J.-S. Coron, *High-Order Conversion From Boolean to Arithmetic Masking*, CHES 2017.
* L. Bettale, J.-S. Coron, R. Zeitoun, *Improved High-Order Conversion From Boolean to
  Arithmetic Masking*, TCHES 2018, Section 3.2.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Costs -/

/-- The program gives a well-formed circuit description. -/
theorem coronB2A_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (coronRand n) (coronB2ABody n k) = true := by
  obtain ⟨ds, t, d, et, ht, hd, ld, _⟩ := Coron.run_body n k
  exact Word.buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hd ld

/-- The gate count of the circuit: the gates of `C n` and one constant gate. -/
theorem coronB2A_size (n k : ℕ) : (coronB2A n k).size = coronGates n + 1 := by
  obtain ⟨ds, t, d, et, ht, _⟩ := Coron.run_body n k
  simp [coronB2A, MaskedCircuit.build, et, ht.size, BuildState.empty]

/-- The number of random values is `coronRand n`. -/
theorem coronB2A_randCount (n k : ℕ) : (coronB2A n k).randCount = coronRand n := rfl

/-- The relation between the two cost models for the program `coronCM`. The operation count
`coronOps` is the sum of the gates of `coronCM`, the random values, and `coronSelect`. The constant
gate of the full circuit is not in `coronGates` (see `coronB2A_size_add_coronRand`). -/
theorem coronGates_add_coronRand (n : ℕ) :
    coronGates n + coronRand n + coronSelect n = coronOps n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 =>
    have ih := coronGates_add_coronRand (n + 2)
    rw [coronGates, coronRand, coronSelect, coronOps]
    split <;> omega

/-- The relation between the two cost models for the full circuit. The circuit has one more gate than
the program `coronCM`: the constant zero. -/
theorem coronB2A_size_add_coronRand (n k : ℕ) :
    (coronB2A n k).size + coronRand n + coronSelect n = coronOps n + 1 := by
  have h := coronGates_add_coronRand n
  rw [coronB2A_size]
  omega

/-- The gate count of the program `coronCM` is at most the operation count `coronOps`. The full
circuit has one more gate. -/
theorem coronGates_le_coronOps (n : ℕ) : coronGates n ≤ coronOps n := by
  have h := coronGates_add_coronRand n
  omega

/-- A lower bound for the gate count of the program `coronCM`. -/
theorem two_pow_le_coronGates (n : ℕ) (hn : 2 ≤ n) : 2 ^ n ≤ coronGates n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [coronGates, pow_succ]
    omega

/-- The gate count of the program `coronCM` is of the order `2 ^ n`. -/
theorem coronGates_isTheta : IsThetaAtTop coronGates fun n => 2 ^ n := by
  refine (isThetaAtTop_iff _ _).mpr
    ⟨(isBigOAtTop_of_le coronGates_le_coronOps).trans coronOps_isTheta.1, ?_⟩
  refine (isBigOAtTop_iff _ _).mpr ⟨1, 2, fun n hn => ?_⟩
  rw [Nat.one_mul]
  exact two_pow_le_coronGates n hn

/-- The gate count does not depend on the word size. -/
theorem coronB2A_size_kIndependent : KIndependent fun n k => (coronB2A n k).size := by
  intro n k k'
  exact (coronB2A_size n k).trans (coronB2A_size n k').symm

/-- The number of random values does not depend on the word size. -/
theorem coronB2A_randCount_kIndependent : KIndependent fun n k => (coronB2A n k).randCount :=
  fun _ _ _ => rfl

/-! ### Correctness -/

/-- Correctness: the conversion keeps the secret. -/
theorem coronB2A_implements (n k : ℕ) :
    Implements ((coronB2A n k).toGadget (wordInterp k)) (xorEncoding n k)
      (addEncoding n (BitVec k)) (fun s => s) := by
  obtain ⟨ds, t, d, et, _, _, ld, vt⟩ := Coron.run_body n k
  intro x ρ j
  have h := congrArg List.sum (Word.output_list et ld x ρ j)
  rw [List.sum_ofFn, vt x ρ, Subsingleton.elim j 0] at h
  rw [Subsingleton.elim j 0]
  exact h

/-! ### Security -/

namespace Coron

open Word BCZ

variable {n k : ℕ}

private abbrev inputSize (n : ℕ) := 1 * n + coronRand n

private theorem top_ports (s : Word.State k (inputSize n))
    (x : Fin 1 → Words n k) (ρ : Words (coronRand n) k) :
    ports n s (shareIds n 0) (inputs x ρ) = x 0 := by
  apply List.ofFn_injective
  rw [ports_list s (shareIds n 0) (by simp [shareIds])]
  exact map_shares s x ρ 0

private theorem top_masks (s : Word.State k (inputSize n)) (hs : s.nextRand = 0)
    (x : Fin 1 → Words n k) (ρ : Words (coronRand n) k) :
    masks (coronRand n) (randId 1 n 0) s (inputs x ρ) = ρ := by
  funext i
  unfold masks
  rw [hs]
  exact valAt_rand s x ρ i

/-- Convert a proof about identifiers to a proof about the program wires. -/
private theorem secure_ids (hn : 1 ≤ n) (t : Word.State k (inputSize n)) (ds : List WireId)
    (he : (coronB2ABody n k).run' = ([ds], t)) (hl : ds.length = n)
    (sim : ∀ P O : Finset WireId, (∀ i ∈ P, i < inputSize n + t.size) →
      (∀ i ∈ O, i ∈ ds) → P.card + O.card < n →
      ∃ S : Finset (Fin n), S.card ≤ P.card ∧
        ∀ x y : Fin 1 → Words n k, AgreeOn (fun _ => S) x y →
          ∃ d : Equiv.Perm (Words (coronRand n) k), ∀ ρ, ∀ i ∈ P ∪ O,
            valAt t (inputs x ρ) i = valAt t (inputs y (d ρ)) i) :
    IsSNI ((coronB2A n k).toGadget (wordInterp k)) (n-1) := by
  let c := coronB2A n k
  let G := c.toGadget (wordInterp k)
  let wid : Option (Wire c.inputCount c.size) → WireId := fun w => (w.map Wire.toId).getD 0
  let out : Fin 1 × Fin n → WireId := fun p => ds[p.2.val]'(hl.symm ▸ p.2.isLt)
  have wire (x : Fin 1 → Words n k) (ρ : Words (coronRand n) k)
      (w : Wire c.inputCount c.size) :
      G.wire (some w) x ρ = valAt t (inputs x ρ) (wid (some w)) := by
    have h := wire_val (o := n) (coronB2ABody n k) x ρ (Wire.toId
      (show Wire (1*n + coronRand n) (coronB2ABody n k).run'.2.size from w))
    rw [resolve_toId] at h
    exact h.trans (by change valAt (coronB2ABody n k).run'.2 _ (wid (some w)) = _; rw [he])
  have output (x : Fin 1 → Words n k) (ρ : Words (coronRand n) k) (p : Fin 1 × Fin n) :
      G.wire (G.out p.1 p.2) x ρ = valAt t (inputs x ρ) (out p) := by
    have hi : p.2.val < ds.length := hl.symm ▸ p.2.isLt
    refine (output_read he hl x ρ p.1 p.2).trans ?_
    unfold BCZ.read
    rw [← List.getElem_eq_getD (h := hi)]
  intro P O hp
  have hp' : (P.image wid).card + (O.image out).card < n :=
    Nat.lt_of_le_of_lt (Nat.add_le_add Finset.card_image_le Finset.card_image_le) (by omega)
  have bound : ∀ i ∈ P.image wid, i < inputSize n + t.size := by
    intro i hi
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hi
    cases w with
    | none => change 0 < inputSize n + t.size; unfold inputSize; omega
    | some w =>
      have hw : Wire.toId w < c.inputCount + c.size :=
        (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
      have hs : c.size = t.size := congrArg (fun res => res.2.size) he
      exact hw.trans_eq (congrArg (c.inputCount + ·) hs)
  obtain ⟨S,hS,hs⟩ := sim _ _ bound (by
    intro i hi
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
    exact List.getElem_mem (hl.symm ▸ p.2.isLt)) hp'
  refine ⟨fun _ => S, fun _ => hS.trans Finset.card_image_le, ?_⟩
  intro x y hxy
  obtain ⟨d,hd⟩ := hs x y hxy
  apply sameDist_of_equiv d
  intro ρ
  funext w
  rcases Finset.mem_union.mp w.property with hw | hw
  · have h := hd ρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem wid hw))
    change G.wire w.val y (d ρ) = G.wire w.val x ρ
    cases e : w.val with
    | none => rfl
    | some v =>
      rw [e] at h
      exact (wire y _ v).trans (h.symm.trans (wire x _ v).symm)
  · obtain ⟨p,hp,hw⟩ := Finset.mem_image.mp hw
    have h := hd ρ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem out hp))
    change G.wire w.val y (d ρ) = G.wire w.val x ρ
    rw [← hw]
    exact (output y _ p).trans (h.symm.trans (output x _ p).symm)

/-- Direct input probes consume one share each. The call of `C n` handles the other probes. -/
private theorem secure_top (n k : ℕ) (hn : 2 ≤ n) :
    IsSNI ((coronB2A n k).toGadget (wordInterp k)) (n-1) := by
  let s := BuildState.empty (wordSignature k) (inputSize n)
  obtain ⟨u,eu,hu,vu⟩ := run_const s 0
  have us : u.size = 1 := hu.size
  have ur : u.nextRand = 0 := hu.rand
  have hx : Valid u (shareIds n 0) := valid_shares u 0 (by decide)
  have hl : (shareIds n 0).length = n := by simp [shareIds]
  have hr : randId 1 n 0 + u.nextRand + coronRand n ≤ inputSize n := by rw [ur]; exact le_rfl
  obtain ⟨ds,t,d,et,ht,_,ld,_⟩ :=
    run_cm k (inputSize n) (randId 1 n 0) (inputSize n) n u _ hu.last vu hx hl hr
  have he : (coronB2ABody n k).run' = ([ds], t) :=
    (bind_run eu).trans (bind_run et)
  apply secure_ids (by omega) t ds he ld
  intro P O hp ho hlt
  let raw := P.filter (· < n)
  let internal := (P.filter (fun i => ¬ i < n)).erase (inputSize n)
  have sizes : raw.card + internal.card ≤ P.card :=
    (Nat.add_le_add_left Finset.card_erase_le raw.card).trans_eq
      (Finset.card_filter_add_card_filter_not (s := P) (· < n))
  have reg : ∀ j ∈ internal, Region (randId 1 n 0) u t j := by
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    obtain ⟨hm,hj'⟩ := Finset.mem_filter.mp hmem
    have hj'' := hp j hm
    unfold Region
    rw [us, ht.rand, ur]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · right
      simp only [randId, Nat.add_zero, Nat.zero_add, Nat.one_mul]
      exact ⟨Nat.le_of_not_gt hj', by simpa [inputSize] using h⟩
    · exact Or.inl ⟨h, hj''⟩
  have cost : internal.card + O.card < n := by omega
  have call : SecureCall k (inputSize n) (randId 1 n 0) (inputSize n) n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact simulate_cm _ _ _ _ m
  obtain ⟨S,hS,solve⟩ := call u t _ ds hu.last vu hx hl hr et internal O reg ho
  have hS := hS cost
  let ids := raw ∪ S.image Fin.val
  let T := Finset.univ.filter (fun j : Fin n => j.val ∈ ids)
  have hc : T.card ≤ P.card := by
    rw [← Finset.card_image_of_injective T Fin.val_injective]
    have hsub : T.image Fin.val ⊆ ids := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hj).2
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left (Finset.card_image_le.trans hS) _).trans sizes))
  refine ⟨T,hc,?_⟩
  intro x y hagree
  have agree (j : Fin n) (hj : j.val ∈ ids) : x 0 j = y 0 j :=
    hagree 0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  obtain ⟨d,hd⟩ := solve (x 0) (y 0) fun j hj =>
    agree j (Finset.mem_union_right _ (Finset.mem_image_of_mem Fin.val hj))
  refine ⟨d, fun ρ => ?_⟩
  have hi := hd (inputs x ρ) (inputs y (d ρ)) (top_ports u x ρ) (top_ports u y (d ρ))
    (by rw [top_masks u ur, top_masks u ur])
  intro i h
  rcases Finset.mem_union.mp h with h | h
  · by_cases hraw : i < n
    · let j : Fin n := ⟨i,hraw⟩
      have eq := agree j (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hraw⟩))
      have id : shareId n (0 : Fin 1) j = i := by simp [shareId, j]
      rw [← id]
      exact (valAt_share t x ρ 0 j).trans (eq.trans (valAt_share t y (d ρ) 0 j).symm)
    by_cases hz : i = inputSize n
    · subst i
      exact (ht.old _ _ hu.last).trans ((vu _).trans ((vu _).symm.trans
        (ht.old _ _ hu.last).symm))
    exact hi i (Finset.mem_union_left _ (Finset.mem_erase.mpr
      ⟨hz,Finset.mem_filter.mpr ⟨h,hraw⟩⟩))
  · exact hi i (Finset.mem_union_right _ h)

end Coron

/-- The conversion is `(n - 1)`-SNI for each number of shares and each word size. -/
theorem coronB2A_isSNI (n k : ℕ) :
    IsSNI ((coronB2A n k).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : 2 ≤ n
  · exact Coron.secure_top n k hn
  · rw [show n - 1 = 0 by omega]
    exact isSNI_zero _

/-- The conversion is `(n - 1)`-NI. -/
theorem coronB2A_isNI (n k : ℕ) :
    IsNI ((coronB2A n k).toGadget (wordInterp k)) (n - 1) :=
  (coronB2A_isSNI n k).isNI

/-- For each fixed input sharing `x`, uniform random values give a uniform output sharing: each
arithmetic sharing of the secret has the same probability. -/
theorem coronB2A_isUniform_output (n k : ℕ) (hn : 0 < n) (x : Fin 1 → Fin n → BitVec k) :
    IsUniform fun ρ : Fin (coronB2A n k).randCount → BitVec k =>
      (⟨((coronB2A n k).toGadget (wordInterp k)).output x ρ 0, coronB2A_implements n k x ρ 0⟩ :
        (addEncoding n (BitVec k)).Sharing (xorSum (x 0))) :=
  (coronB2A_isSNI n k).isUniform_output (coronB2A_implements n k)
    (addEncoding_isCancellative n (BitVec k)) 0 hn (fun s => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨y, hy⟩ := xorEncoding_isSurjective m k s
      exact ⟨fun _ => y, hy⟩) x

end Masking
