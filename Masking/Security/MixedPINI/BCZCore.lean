/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.MixedPINI.Composition
public import Masking.Security.MixedPINI.Decoded
public import Masking.Gadgets.HighOrderB2A

/-!
# The gadget `C n` of Bettale, Coron and Zeitoun

The function `C n` has `n + 1` Boolean input shares and `n` arithmetic output shares.
In the library, `Masking.bczCM` is a program that is a part of the conversion `Masking.bczB2A`.
This file makes a masked circuit with this program. It is a concrete gadget with different numbers
of input shares and output shares.

## Main definitions

* `Masking.bczCore n k`: the circuit of `C n` on `k`-bit words.

## Main statements

The statements about the security and the correctness need `1 ≤ n`. The two statements that something is
not possible, and the characterisation of the labels, need also `1 ≤ k`: for `k = 0` there is only one
word.

* `Masking.bczCore_simulate`: Lemma 7 of the paper, for the wires of the circuit. The probes can be
  input shares also.
* `Masking.bczCore_isSNI`: the first case of Lemma 7. It is the order `n - 1` of SNI. For `n = 1` this
  is the order zero, which has no security content.
* `Masking.bczCore_full_order`: the second case of Lemma 7, with `Masking.SimulatableDec`.
* `Masking.bczCore_outputs_not_simulatable`: the second case is necessary.
* `Masking.bczCore_isPINIOn`: for all input labels and all injective output labels, the gadget is PINI
  with share domains for the order `n - 1`.
* `Masking.bczCore_isPINIOn_iff`: the exact condition for all labels and all orders.
* `Masking.bczCore_isPINIOn_fold`: for the domains `Fin n`, the output labels `id`, and all input labels,
  this holds for each order. It is not sufficient to have `n` labels: the output labels must cover the
  input labels.
* `Masking.bczCore_not_isPINIOn`: with injective input labels, the order `n` is not possible.
* `Masking.bczCore_comp_appendZero_isPINI`: an application of the composition theorem. The sequence
  from `n` shares to `n + 1` shares to `n` shares is PINI.

For the meaning of "each order", see the documentation of `Masking.Security.MixedPINI.Defs`. For the
labels of `Masking.bczCore_isPINIOn_fold`, all `n` domains together contain all `n + 1` input shares.
For `1 ≤ k` the Boolean encoding is not private for `n + 1` shares. Thus
`Masking.IsPINIOn.isProbingSecure` has no application for the order `n`. The content is the order `n - 1`. For example,
let `n = 2`, let the input labels be `0, 0, 1`, and let the order be `1`. One domain has at most two of
the three input shares, and the Boolean encoding is private for two shares. Thus
`Masking.IsPINIOn.isProbingSecure` gives probing security for the order one.

## References

* L. Bettale, J.-S. Coron, R. Zeitoun, *Improved High-Order Conversion From Boolean to Arithmetic
  Masking*, TCHES 2018, Algorithm 2 and Lemma 7.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- The program of `C n`: the inputs of `Masking.bczCM` are the `n + 1` input shares. -/
def bczCoreBody (n k : ℕ) :
    BuildM (wordSignature k) (1 * (n + 1) + bczRand n) (List (List WireId)) := do
  let ds ← bczCM (randId 1 (n + 1) 0) n (shareIds (n + 1) 0)
  pure [ds]

/-- The circuit of `C n`: `n + 1` Boolean input shares and `n` arithmetic output shares. -/
def bczCore (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n + 1) n :=
  MaskedCircuit.build 1 (n + 1) n 1 (bczRand n) (bczCoreBody n k)

namespace BCZ

open Word

variable {n k : ℕ}

/-- The request `none` of the simulator in `Masking.Gadgets.BCZSimulation` is a request for the
decoded secret. This is the condition in `Masking.SimulatableDec` for `S = ∅`. -/
theorem match_none_iff (x y : Words n k) :
    Match none x y ↔ (xorEncoding n k).decode x = (xorEncoding n k).decode y :=
  Iff.rfl

/-- The request `some S` of the simulator is a request for the shares in `S`. This is the condition
in `Masking.Simulatable`. -/
theorem match_some_iff (S : Finset (Fin n)) (x y : Fin 1 → Words n k) :
    Match (some S) (x 0) (y 0) ↔ AgreeOn (fun _ => S) x y :=
  ⟨fun h i j hj => by rw [Subsingleton.elim i 0]; exact h j hj, fun h => h 0⟩

private abbrev coreInputs (n : ℕ) := 1 * (n + 1) + bczRand n

private theorem core_run (n k : ℕ) :
    ∃ ds t d, bczCM (randId 1 (n + 1) 0) n (shareIds (n + 1) 0)
        (BuildState.empty (wordSignature k) (coreInputs n)) = (ds, t) ∧
      Step (BuildState.empty _ _) t (bczGates n) (bczRand n) d ∧ Valid t ds ∧ ds.length = n ∧
      ∀ (x : Fin 1 → Fin (n + 1) → BitVec k) (ρ : Fin (bczRand n) → BitVec k), 1 ≤ n →
        (ds.map (valAt t (inputs x ρ))).sum = xorSum (x 0) := by
  let s := BuildState.empty (wordSignature k) (coreInputs n)
  obtain ⟨ds, t, d, e, ht, hd, ld, vt⟩ := run_cm s n (shareIds (n + 1) 0)
    (valid_shares s 0 (by decide)) (by simp [shareIds]) (base := randId 1 (n + 1) 0)
    (by simp [s, randId, BuildState.empty])
  refine ⟨ds, t, d, e, ht, hd, ld, fun x ρ hn => ?_⟩
  rw [vt _ hn]
  exact congrArg (fun l => l.foldr (· ^^^ ·) 0) (map_shares s x ρ 0)

private theorem core_body {ds : List WireId} {t : Word.State k (coreInputs n)}
    (e : bczCM (randId 1 (n + 1) 0) n (shareIds (n + 1) 0)
      (BuildState.empty (wordSignature k) (coreInputs n)) = (ds, t)) :
    (bczCoreBody n k).run' = ([ds], t) := by
  change bczCoreBody n k _ = _
  simp only [bczCoreBody, BuildM.bind_apply, BuildM.pure_apply, e]

private theorem core_ports (x : Fin 1 → Words (n + 1) k) (ρ : Words (bczRand n) k) :
    ports (n + 1) (BuildState.empty (wordSignature k) (coreInputs n)) (shareIds (n + 1) 0)
      (inputs x ρ) = x 0 := by
  funext i
  have hi : i.val < (shareIds (n + 1) 0).length := by simp [shareIds]; omega
  unfold ports
  rw [← List.getElem_eq_getD (h := hi)]
  simp only [shareIds, List.getElem_map, List.getElem_range]
  exact valAt_share _ x ρ 0 i

private theorem core_masks (x : Fin 1 → Words (n + 1) k) (ρ : Words (bczRand n) k) :
    masks (bczRand n) (randId 1 (n + 1) 0)
      (BuildState.empty (wordSignature k) (coreInputs n)) (inputs x ρ) = ρ :=
  funext fun i => valAt_rand _ x ρ i

/-- The identifiers of a probe set, and the transfer of a simulation to the gadget. -/
private theorem core_transfer {ds : List WireId} {t : Word.State k (coreInputs n)}
    (he : (bczCoreBody n k).run' = ([ds], t)) (hl : ds.length = n)
    (P : Finset (Option (Wire (bczCore n k).inputCount (bczCore n k).size)))
    (O : Finset (Fin 1 × Fin n)) :
    ∃ P' O' : Finset WireId, P'.card ≤ P.card ∧ O'.card ≤ O.card ∧
      (∀ i ∈ P', i < coreInputs n + t.size) ∧ (∀ i ∈ O', i ∈ ds) ∧
      ∀ (x y : Fin 1 → Words (n + 1) k) (d : Equiv.Perm (Words (bczRand n) k)),
        (∀ ρ, ∀ i ∈ P' ∪ O', valAt t (inputs x ρ) i = valAt t (inputs y (d ρ)) i) →
        SameDist (((bczCore n k).toGadget (wordInterp k)).obs
            (P ∪ ((bczCore n k).toGadget (wordInterp k)).outWires O) x)
          (((bczCore n k).toGadget (wordInterp k)).obs
            (P ∪ ((bczCore n k).toGadget (wordInterp k)).outWires O) y) := by
  let c := bczCore n k
  let G := c.toGadget (wordInterp k)
  let wid : Option (Wire c.inputCount c.size) → WireId := fun w => (w.map Wire.toId).getD 0
  let out : Fin 1 × Fin n → WireId := fun p => ds[p.2.val]'(hl.symm ▸ p.2.isLt)
  have wire (x : Fin 1 → Words (n + 1) k) (ρ : Words (bczRand n) k)
      (w : Wire c.inputCount c.size) :
      G.wire (some w) x ρ = valAt t (inputs x ρ) (wid (some w)) := by
    have h := wire_val (o := n) (bczCoreBody n k) x ρ (Wire.toId
      (show Wire (coreInputs n) (bczCoreBody n k).run'.2.size from w))
    rw [resolve_toId] at h
    exact h.trans (by change valAt (bczCoreBody n k).run'.2 _ (wid (some w)) = _; rw [he])
  have output (x : Fin 1 → Words (n + 1) k) (ρ : Words (bczRand n) k) (p : Fin 1 × Fin n) :
      G.wire (G.out p.1 p.2) x ρ = valAt t (inputs x ρ) (out p) := by
    have hi : p.2.val < ds.length := hl.symm ▸ p.2.isLt
    have h := congrArg (fun l => l[p.2.val]?) (output_list he hl x ρ p.1)
    simp only [List.getElem?_ofFn, p.2.isLt, ↓reduceDIte, Fin.eta,
      List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h
    exact Option.some.inj h
  refine ⟨P.image wid, O.image out, Finset.card_image_le, Finset.card_image_le, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    cases w with
    | none => change 0 < coreInputs n + t.size; unfold coreInputs; omega
    | some w =>
      have hw : Wire.toId w < c.inputCount + c.size :=
        (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
      have hs : c.size = t.size := congrArg (fun res => res.2.size) he
      exact hw.trans_eq (congrArg (c.inputCount + ·) hs)
  · intro i hi
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi
    exact List.getElem_mem (hl.symm ▸ p.2.isLt)
  · intro x y d hd
    apply sameDist_of_equiv d
    intro ρ
    funext w
    change G.wire w.val y (d ρ) = G.wire w.val x ρ
    rcases Finset.mem_union.mp w.property with hw | hw
    · have h := hd ρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem wid hw))
      cases e : w.val with
      | none => rfl
      | some v =>
        rw [e] at h
        exact (wire y _ v).trans (h.symm.trans (wire x _ v).symm)
    · obtain ⟨p, hp, hw⟩ := Finset.mem_image.mp hw
      have h := hd ρ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem out hp))
      rw [← hw]
      exact (output y _ p).trans (h.symm.trans (output x _ p).symm)

end BCZ

open BCZ Word in
/-- Lemma 7 of Bettale, Coron and Zeitoun, for all wires of the circuit. For fewer than `n`
observations, at most `|P|` input shares are sufficient. For `n` observations, there is one more
case: the XOR of all input shares is sufficient, or at most `n` of the `n + 1` input shares. -/
theorem bczCore_simulate (n k : ℕ) (hn : 1 ≤ n)
    (P : Finset (Option (Wire (bczCore n k).inputCount (bczCore n k).size)))
    (O : Finset (Fin 1 × Fin n)) (h : P.card + O.card ≤ n) :
    let G := (bczCore n k).toGadget (wordInterp k)
    (∃ S : Finset (Fin (n + 1)), S.card ≤ P.card ∧
        Simulatable (G.obs (P ∪ G.outWires O)) fun _ => S) ∨
      P.card + O.card = n ∧
        ((∃ S : Finset (Fin (n + 1)), S.card ≤ n ∧
            Simulatable (G.obs (P ∪ G.outWires O)) fun _ => S) ∨
          SimulatableDec (G.obs (P ∪ G.outWires O)) (xorEncoding (n + 1) k) fun _ => ∅) := by
  intro G
  let s := BuildState.empty (wordSignature k) (1 * (n + 1) + bczRand n)
  obtain ⟨ds, t, d, e, ht, _, hl, _⟩ := core_run n k
  obtain ⟨P', O', hP', hO', bound, hds, transfer⟩ := core_transfer (core_body e) hl P O
  let raw := P'.filter (· < n + 1)
  let internal := P'.filter fun i => ¬ i < n + 1
  have sizes : raw.card + internal.card = P'.card :=
    Finset.card_filter_add_card_filter_not (s := P') (· < n + 1)
  have reg : ∀ j ∈ internal, Region (randId 1 (n + 1) 0) s t j := by
    intro j hj
    obtain ⟨hm, hj'⟩ := Finset.mem_filter.mp hj
    have hb : j < 1 * (n + 1) + bczRand n + t.size := bound j hm
    unfold Region
    rw [ht.rand]
    simp only [s, BuildState.empty, randId, Nat.add_zero, Nat.zero_add, Nat.one_mul]
    simp only [Nat.one_mul] at hb
    by_cases hr : j < n + 1 + bczRand n
    · exact Or.inr ⟨Nat.le_of_not_lt hj', hr⟩
    · exact Or.inl ⟨Nat.le_of_not_lt hr, hb⟩
  obtain ⟨q, hq, solve⟩ := simulate s t (shareIds (n + 1) 0) ds hn
    (valid_shares s 0 (by decide)) (by simp [shareIds])
    (by simp [s, randId, BuildState.empty]) e internal O' reg hds (by omega)
  -- A probe on an input share needs this share.
  have finish (S : Finset (Fin (n + 1))) (hS : ∀ i : Fin (n + 1), i.val ∈ raw → i ∈ S)
      (x y : Fin 1 → Words (n + 1) k) (hxy : AgreeOn (fun _ => S) x y)
      (hm : Match q (x 0) (y 0)) :
      SameDist (G.obs (P ∪ G.outWires O) x) (G.obs (P ∪ G.outWires O) y) := by
    obtain ⟨p, hp⟩ := solve _ _ hm
    refine transfer x y p fun ρ i hi => ?_
    have hi' := hp (inputs x ρ) (inputs y (p ρ)) (core_ports x ρ) (core_ports y (p ρ))
      ((core_masks y (p ρ)).trans (congrArg p (core_masks x ρ).symm))
    rcases Finset.mem_union.mp hi with hi | hi
    · by_cases hr : i < n + 1
      · let j : Fin (n + 1) := ⟨i, hr⟩
        have id : shareId (n + 1) (0 : Fin 1) j = i := by simp [shareId, j]
        rw [← id]
        exact (valAt_share t x ρ 0 j).trans
          ((hxy 0 j (hS j (Finset.mem_filter.mpr ⟨hi, hr⟩))).trans
            (valAt_share t y (p ρ) 0 j).symm)
      · exact hi' i (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hr⟩))
    · exact hi' i (Finset.mem_union_right _ hi)
  -- The input shares with a direct probe.
  let direct : Finset (Fin (n + 1)) := Finset.univ.filter fun i => i.val ∈ raw
  have hdirect : direct.card ≤ raw.card := by
    rw [← Finset.card_image_of_injective direct Fin.val_injective]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  have mem_direct (i : Fin (n + 1)) (hi : i.val ∈ raw) : i ∈ direct :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  cases q with
  | none =>
    have hfull : internal.card + O'.card = n := hq
    have hraw : raw = ∅ := Finset.card_eq_zero.mp (by omega)
    refine Or.inr ⟨by omega, Or.inr fun x y hxy hdec => ?_⟩
    refine finish ∅ (fun i hi => ?_) x y hxy ((match_none_iff _ _).mpr (hdec 0))
    rw [hraw] at hi
    exact absurd hi (Finset.notMem_empty _)
  | some S =>
    have hS : S.card ≤ if internal.card + O'.card < n then internal.card else n := hq
    have sim : Simulatable (G.obs (P ∪ G.outWires O)) fun _ => direct ∪ S := by
      intro x y hxy
      exact finish (direct ∪ S) (fun i hi => Finset.mem_union_left _ (mem_direct i hi)) x y hxy
        fun i hi => hxy 0 i (Finset.mem_union_right _ hi)
    have hc := Finset.card_union_le direct S
    by_cases hlt : internal.card + O'.card < n
    · rw [ite_eq_left hlt] at hS
      exact Or.inl ⟨direct ∪ S, by omega, sim⟩
    · rw [ite_eq_right hlt] at hS
      exact Or.inr ⟨by omega, Or.inl ⟨direct ∪ S, by omega, sim⟩⟩

/-- The program obeys the conditions of the builder. -/
theorem bczCore_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 (n + 1) n 1 (bczRand n) (bczCoreBody n k) = true := by
  obtain ⟨ds, t, d, e, ht, hd, hl, _⟩ := BCZ.core_run n k
  exact Word.buildOk_single (BCZ.core_body e) ht.ok
    (by simpa [BuildState.empty] using ht.rand) hd hl

/-- The gate count of the circuit is the gate count of the program `C n`. -/
theorem bczCore_size (n k : ℕ) : (bczCore n k).size = bczGates n := by
  obtain ⟨ds, t, d, e, ht, _⟩ := BCZ.core_run n k
  change (bczCoreBody n k).run'.2.size = _
  rw [BCZ.core_body e, ht.size]
  exact Nat.zero_add _

/-- Correctness: `C n` converts `n + 1` Boolean shares to `n` arithmetic shares. -/
theorem bczCore_implements (n k : ℕ) (hn : 1 ≤ n) :
    Implements ((bczCore n k).toGadget (wordInterp k)) (xorEncoding (n + 1) k)
      (addEncoding n (BitVec k)) (fun s => s) := by
  obtain ⟨ds, t, d, e, _, _, hl, vt⟩ := BCZ.core_run n k
  intro x ρ j
  have h := congrArg List.sum (Word.output_list (BCZ.core_body e) hl x ρ j)
  rw [List.sum_ofFn, vt x ρ hn, Subsingleton.elim j 0] at h
  rw [Subsingleton.elim j 0]
  exact h

/-! ### The two cases of Lemma 7 -/

/-- The first case of Lemma 7: the gadget is `(n - 1)`-SNI. -/
theorem bczCore_isSNI (n k : ℕ) (hn : 1 ≤ n) :
    IsSNI ((bczCore n k).toGadget (wordInterp k)) (n - 1) := by
  intro P O h
  rcases bczCore_simulate n k hn P O (by omega) with ⟨S, hS, hs⟩ | ⟨h', _⟩
  · exact ⟨fun _ => S, fun _ => hS, hs⟩
  · omega

/-- The second case of Lemma 7: `n` observations are simulatable from at most `n` of the `n + 1`
input shares, or from the decoded secret only. -/
theorem bczCore_full_order (n k : ℕ) (hn : 1 ≤ n)
    (P : Finset (Option (Wire (bczCore n k).inputCount (bczCore n k).size)))
    (O : Finset (Fin 1 × Fin n)) (h : P.card + O.card = n) :
    let G := (bczCore n k).toGadget (wordInterp k)
    (∃ S : Finset (Fin (n + 1)), S.card ≤ n ∧
        Simulatable (G.obs (P ∪ G.outWires O)) fun _ => S) ∨
      SimulatableDec (G.obs (P ∪ G.outWires O)) (xorEncoding (n + 1) k) fun _ => ∅ := by
  intro G
  rcases bczCore_simulate n k hn P O h.le with ⟨S, hS, hs⟩ | ⟨_, h'⟩
  · exact Or.inl ⟨S, by omega, hs⟩
  · exact h'

private theorem word_zero_ne_one {k : ℕ} (hk : 1 ≤ k) : (0 : BitVec k) ≠ 1 := by
  intro h
  have h := congrArg BitVec.toNat h
  have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  simp [Nat.mod_eq_of_lt hp] at h

/-- The second case is necessary: the `n` output shares together are not simulatable from `n` of
the `n + 1` input shares. -/
theorem bczCore_outputs_not_simulatable (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (S : Finset (Fin (n + 1))) (hS : S.card ≤ n) :
    let G := (bczCore n k).toGadget (wordInterp k)
    ¬ Simulatable (G.obs (G.outWires Finset.univ)) fun _ => S := by
  intro G h
  obtain ⟨y, hy, hd⟩ := (xorEncoding_isPrivate n k).exists_completion
    (xorEncoding_isSurjective n k) S hS (fun _ => 0) (1 ^^^ xorSum fun _ : Fin (n + 1) => 0)
  have : Nonempty (Fin (bczCore n k).randCount → BitVec k) := ⟨fun _ => 0⟩
  have e := congrFun (decode_eq_of_simulatable_outputs (bczCore_implements n k hn) h
    (x := fun _ _ => 0) (x' := fun _ => y) fun _ j hj => (hy j hj).symm) 0
  have e : xorSum (fun _ : Fin (n + 1) => (0 : BitVec k)) =
      1 ^^^ xorSum fun _ : Fin (n + 1) => 0 := e.trans hd
  have e := congrArg (· ^^^ xorSum fun _ : Fin (n + 1) => (0 : BitVec k)) e
  simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at e
  exact word_zero_ne_one hk e

/-! ### Probe-isolating non-interference with share domains -/

section Labels

variable {D : Type*} [DecidableEq D]

/-- The gadget `C n` is PINI with share domains for the order `n - 1`, for all input labels and for all
injective output labels. -/
theorem bczCore_isPINIOn (n k : ℕ) (hn : 1 ≤ n) (dI : Fin (n + 1) → D) {dO : Fin n → D}
    (hd : Function.Injective dO) :
    IsPINIOn ((bczCore n k).toGadget (wordInterp k)) dI dO (n - 1) :=
  (bczCore_isSNI n k hn).isPINIOn dI hd

/-- If the domains are the `n` output indices, the output labels are `id`, and each input share has one of
these domains, then the gadget `C n` has the notion for each order. Two of the `n + 1` input shares are
then in the same domain. For the orders `n` and above, the simulator can request all the domains. -/
theorem bczCore_isPINIOn_fold (n k : ℕ) (hn : 1 ≤ n) (dI : Fin (n + 1) → Fin n) (t : ℕ) :
    IsPINIOn ((bczCore n k).toGadget (wordInterp k)) dI id t :=
  (bczCore_isPINIOn n k hn dI Function.injective_id).of_card_le (by simp; omega) t

/-- The exact condition for the gadget `C n`, for all labels and all orders. The gadget has the notion if
and only if the order `t` is less than the number of the output labels, or each input label is an output
label. -/
theorem bczCore_isPINIOn_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (dI : Fin (n + 1) → D)
    (dO : Fin n → D) (t : ℕ) :
    IsPINIOn ((bczCore n k).toGadget (wordInterp k)) dI dO t ↔
      t < (Finset.univ.image dO).card ∨ ∀ i, dI i ∈ Finset.univ.image dO := by
  refine ⟨fun h => ?_, MixedPINI.isPINIOn_of_isSNI (bczCore_isSNI n k hn) dI dO⟩
  by_contra hc
  push Not at hc
  obtain ⟨ht, i, hi⟩ := hc
  -- Request all output shares, and no probe.
  obtain ⟨B, hB, hs⟩ := h ∅ (Finset.univ.image dO) (by simpa using ht)
  have hB : B = ∅ := Finset.card_eq_zero.mp (by simpa using hB)
  subst B
  rw [Finset.union_empty] at hs
  refine bczCore_outputs_not_simulatable n k hn hk (sharesIn dI (Finset.univ.image dO)) ?_
    (hs.restrict_obs ?_)
  · have hlt := Finset.card_lt_univ_of_notMem fun hm => hi ((mem_sharesIn dI _ i).mp hm)
    rw [Fintype.card_fin] at hlt
    omega
  · refine fun w hw => Finset.mem_union_right _ ?_
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_univ _,
      (mem_sharesIn _ _ _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩, rfl⟩

/-- If each input share has its own domain, the gadget `C n` does not have the notion for the
order `n`: there are at most `n` output labels, and thus they do not contain all the `n + 1` input
labels. -/
theorem bczCore_not_isPINIOn (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {dI : Fin (n + 1) → D}
    (hI : Function.Injective dI) (dO : Fin n → D) :
    ¬ IsPINIOn ((bczCore n k).toGadget (wordInterp k)) dI dO n := by
  rw [bczCore_isPINIOn_iff n k hn hk]
  have hc : (Finset.univ.image dO).card ≤ n := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := dO)
  rintro (h | h)
  · omega
  · have hle := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => h i :
      Finset.univ.image dI ⊆ Finset.univ.image dO)
    rw [Finset.card_image_of_injective _ hI, Finset.card_univ, Fintype.card_fin] at hle
    omega

/-- An application of the composition theorem to a sequence that changes the number of shares two
times: from `n` shares to `n + 1` shares, and then to `n` shares. The result is PINI in the usual
sense, for each order. The sequence is the algorithm for the conversion of `n` shares. -/
theorem bczCore_comp_appendZero_isPINI (n k : ℕ) (hn : 1 ≤ n) (t : ℕ) :
    IsPINI (((bczCore n k).toGadget (wordInterp k)).comp (appendZero (BitVec k) n)) t := by
  have h := (bczCore_isPINIOn n k hn id (Fin.castSucc_injective n)).comp
    (appendZero_isPINIOn (BitVec k) n (n - 1))
  exact isPINIOn_id_iff.mp ((isPINIOn_id_iff.mpr
    ((isPINIOn_iff_isPINI (Fin.castSucc_injective n)).mp h)).of_card_le (by simp; omega) t)

end Labels

end Masking
