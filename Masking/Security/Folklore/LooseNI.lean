/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Masked
public import Masking.Security.Folklore.Intersection

/-!
# The loose form and the tight form of non-interference

The literature has two forms of `t`-non-interference. Both forms examine each set `P` of at most
`t` probes.

* The tight form permits at most `|P|` shares of each input. This is `Masking.IsNI`.
* The loose form permits at most `t` shares of each input. This is `Masking.IsLooseNI`.

The tight form gives the loose form. The loose form gives the tight form under three conditions:

* `[Finite ι]`: the number of inputs is finite;
* `t < nI`: the order is less than the number of input shares;
* `Masking.Gadget.InputsProbeable`: each input share is a wire that the adversary can probe.

This file proves the equivalence, and it gives a counterexample for each of the three conditions.
Each counterexample obeys the other two conditions. The orders `t ≤ 1` need no condition.

## Main definitions

* `Masking.IsLooseNI G t`: the loose form.
* `Masking.Gadget.InputsProbeable G`: each input share is a wire of the gadget.
* `Masking.Gadget.withInputs G`: the gadget `G` with one more wire for each input share.
* `Masking.partialXor J k`: a gadget with one wire, which is the XOR of the shares in `J`.
* `Masking.cofiniteAnd J`: a gadget with an infinite number of inputs and one wire.

## Main statements

* `Masking.IsNI.isLooseNI`: the tight form gives the loose form.
* `Masking.IsLooseNI.isNI`: the loose form gives the tight form under the three conditions.
* `Masking.isNI_iff_forall_isLooseNI`: without conditions, the tight form for `t` is the loose form
  for each order that is at most `t`.
* `Masking.isLooseNI_one_iff_isNI`: without conditions, the two forms are equivalent for the order
  one.
* `Masking.MaskedCircuit.isLooseNI_iff_isNI`: the equivalence for a circuit that obeys
  `MaskedCircuit.Complete`, with a finite number of inputs, a finite value type, and `t < nI`.
* `Masking.isLooseNI_partialXor_iff`, `Masking.isNI_partialXor_iff`: the exact orders `t ≥ 1` of
  `partialXor J k`, for words of at least one bit.
* `Masking.exists_isLooseNI_not_isNI`: the counterexample for `Gadget.InputsProbeable`.
  `Masking.partialXor_three` is the instance with three shares, the order two, and one wire
  `x 0 ⊕ x 1`.
* `Masking.isLooseNI_not_isNI_of_le`: the counterexample for `t < nI`.
* `Masking.exists_inputsProbeable_isLooseNI_not_isNI`: the counterexample for `[Finite ι]`.
* `Masking.IsLooseNI.isProbingSecure`: the loose form for `t` and an encoding that is private for
  `t` give probing security for `t`.

## Implementation notes

The equivalence uses the least simulation set. This set exists for a finite number of inputs.

## References

* S. Belaïd, *Security of Cryptosystems Against Power-Analysis Attacks*, PhD thesis, 2015.
  Definition 12 is the loose form (`t`-NI). Definition 13 is the tight form (`t`-TNI). The thesis
  always includes the input wires in the leakage of a gadget. This is `Gadget.InputsProbeable`.

The proofs in this file are derivations of this project.
-/

@[expose] public section

namespace Masking

variable {ι κ μ : Type*} {n nI nM nO : ℕ} {V R W : Type*}

section

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- `t`-non-interference in the loose form: each set of at most `t` wires is simulatable from at
most `t` shares of each input. The tight form `IsNI` has the bound `|P|` for the probe set `P`. -/
def IsLooseNI (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ P : Finset W, P.card ≤ t →
    ∃ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ t) ∧ Simulatable (G.obs P) S

instance IsLooseNI.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (G : Gadget ι κ nI nO V R W) (t : ℕ) : Decidable (IsLooseNI G t) := by
  unfold IsLooseNI
  infer_instance

omit [DecidableEq W] in
/-- The tight form gives the loose form. -/
theorem IsNI.isLooseNI {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsNI G t) : IsLooseNI G t := by
  intro P hP
  obtain ⟨S, hS, hs⟩ := h P hP
  exact ⟨S, fun i => (hS i).trans hP, hs⟩

omit [DecidableEq W] in
/-- The tight form for the order `t` is the loose form for each order that is at most `t`.
This equivalence has no conditions. -/
theorem isNI_iff_forall_isLooseNI {G : Gadget ι κ nI nO V R W} {t : ℕ} :
    IsNI G t ↔ ∀ t' ≤ t, IsLooseNI G t' :=
  ⟨fun h _ ht => (h.mono ht).isLooseNI, fun h P hP => h P.card hP P le_rfl⟩

/-- For the order one, the two forms are equivalent. This equivalence has no conditions. -/
theorem isLooseNI_one_iff_isNI {G : Gadget ι κ nI nO V R W} : IsLooseNI G 1 ↔ IsNI G 1 := by
  refine ⟨fun h => isNI_iff_forall_isLooseNI.mpr fun t' ht' => ?_, IsNI.isLooseNI⟩
  obtain rfl | rfl : t' = 0 ∨ t' = 1 := by omega
  · exact (isNI_zero _).isLooseNI
  · exact h

omit [DecidableEq W] in
/-- If the order is not less than the number of input shares, each gadget is loosely
non-interfering. The theorem `isLooseNI_not_isNI_of_le` uses this to show that the condition
`t < nI` of `IsLooseNI.isNI` is necessary. -/
theorem isLooseNI_of_le (G : Gadget ι κ nI nO V R W) {t : ℕ} (ht : nI ≤ t) : IsLooseNI G t :=
  fun _ _ => ⟨fun _ => Finset.univ, fun _ => by simpa using ht, simulatable_univ _⟩

omit [DecidableEq W] in
/-- For a finite number of inputs, loose non-interference is a bound for each input on the least
simulation set. The bound is `t`. -/
theorem isLooseNI_iff_card_simSupport [Finite ι] {G : Gadget ι κ nI nO V R W} {t : ℕ} :
    IsLooseNI G t ↔ ∀ P : Finset W, P.card ≤ t → ∀ i, (simSupport (G.obs P) i).card ≤ t := by
  refine ⟨fun h P hP i => ?_, fun h P hP => ⟨_, h P hP, simulatable_simSupport _⟩⟩
  obtain ⟨S, hS, hs⟩ := h P hP
  exact (Finset.card_le_card (hs.simSupport_subset i)).trans (hS i)

/-- The loose form for the order `t` and an encoding that is private for the order `t` give probing
security for the order `t`. The loose form alone is not sufficient. For example, the gadget
`Gadget.wiring Unit 2 Bool` is loosely 1-non-interfering. With the encoding that decodes `x` to
`x 0`, one probe reads the secret. -/
theorem IsLooseNI.isProbingSecure [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} (h : IsLooseNI G t)
    (henc : enc.IsPrivate t) : IsProbingSecure G enc t := by
  intro P hP s s'
  obtain ⟨S, hS, hs⟩ := h P hP
  exact (hs.joint_sharing hS henc s s').comp Prod.snd

end

/-! ### Gadgets with input shares that are wires -/

namespace Gadget

/-- Each input share is a wire of the gadget. Thus the adversary can probe it. -/
def InputsProbeable (G : Gadget ι κ nI nO V R W) : Prop :=
  ∀ (i : ι) (j : Fin nI), ∃ w, ∀ x r, G.wire w x r = x i j

instance InputsProbeable.decidable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype R] [Fintype W] (G : Gadget ι κ nI nO V R W) : Decidable G.InputsProbeable := by
  unfold InputsProbeable
  infer_instance

/-- The gadget `G` with one more wire for each input share. -/
def withInputs (G : Gadget ι κ nI nO V R W) : Gadget ι κ nI nO V R (W ⊕ ι × Fin nI) where
  wire
    | .inl w, x, r => G.wire w x r
    | .inr p, x, _ => x p.1 p.2
  out k j := .inl (G.out k j)

theorem inputsProbeable_withInputs (G : Gadget ι κ nI nO V R W) :
    G.withInputs.InputsProbeable :=
  fun i j => ⟨.inr (i, j), fun _ _ => rfl⟩

@[simp]
theorem output_withInputs (G : Gadget ι κ nI nO V R W) (x : ι → Fin nI → V) (r : R) :
    G.withInputs.output x r = G.output x r := rfl

theorem inputsProbeable_wiring (ι : Type*) (n : ℕ) (V : Type*) :
    (wiring ι n V).InputsProbeable :=
  fun i j => ⟨(i, j), fun _ _ => rfl⟩

/-- In a sequential composition, the first gadget gives the wires of the input shares. -/
theorem InputsProbeable.comp {R₁ R₂ W₁ W₂ : Type*} {G₁ : Gadget ι κ nI nM V R₁ W₁}
    (h : G₁.InputsProbeable) (G₂ : Gadget κ μ nM nO V R₂ W₂) : (G₂.comp G₁).InputsProbeable := by
  intro i j
  obtain ⟨w, hw⟩ := h i j
  exact ⟨.inl w, fun x r => hw x r.1⟩

/-- Fan-out keeps the wires of the input shares, if each new input goes to an old input. -/
theorem InputsProbeable.mapInputs {ι' : Type*} {G : Gadget ι κ nI nO V R W}
    (h : G.InputsProbeable) {f : ι → ι'} (hf : Function.Surjective f) :
    (G.mapInputs f).InputsProbeable := by
  intro i' j
  obtain ⟨i, rfl⟩ := hf i'
  obtain ⟨w, hw⟩ := h i j
  exact ⟨w, fun x r => hw (fun l => x (f l)) r⟩

end Gadget

/-- In a masked circuit that obeys `MaskedCircuit.Complete`, the input shares are wires. The
condition `Complete` says that the circuit inputs contain each input share and each random value.
This proof uses the part about the input shares. -/
theorem MaskedCircuit.Complete.inputsProbeable {σ : Cslib.Circuits.Signature.{0}} [Inhabited V]
    {c : MaskedCircuit σ ι κ nI nO} (h : c.Complete) (I : Cslib.Circuits.Interpretation σ V) :
    (c.toGadget I).InputsProbeable := by
  intro i j
  obtain ⟨a, ha⟩ := h (.inl (i, j))
  exact ⟨some (.input a), fun x r => c.toGadget_wire_input_share I x r a (i, j) ha⟩

/-! ### The equivalence -/

section

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- **The loose form gives the tight form.** The conditions are: the number of inputs is finite, the
order `t` is less than the number of input shares, and each input share is a wire.

Assume that `P` needs more than `|P|` shares of an input. The proof adds probes on shares of this
input that are not in the least simulation set of `P`. It adds `t - |P|` probes, or all such shares
if there are fewer. The new probe set has at most `t` elements, and it needs more than `t` shares of
the input. -/
theorem IsLooseNI.isNI [Finite ι] {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsLooseNI G t)
    (ht : t < nI) (hG : G.InputsProbeable) : IsNI G t := by
  rw [isNI_iff_card_simSupport]
  intro P hP i
  by_contra hlt
  let S := simSupport (G.obs P) i
  have hlt : P.card < S.card := Nat.lt_of_not_le hlt
  -- The new probes: input shares that are not in `S`.
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
    (Nat.min_le_right (t - P.card) (Finset.univ \ S).card)
  have hcompl : (Finset.univ \ S).card = nI - S.card := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  have hdisj : Disjoint S T :=
    Finset.disjoint_of_subset_right hT (Finset.disjoint_sdiff)
  have hbig : t < (S ∪ T).card := by
    have : S.card ≤ nI := by simpa using Finset.card_le_univ S
    rw [Finset.card_union_of_disjoint hdisj, hTc, hcompl]
    omega
  choose w hw using hG i
  have hQ : (P ∪ T.image w).card ≤ t := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := T) (f := w)
    omega
  obtain ⟨S', hS', hs⟩ := h _ hQ
  refine Nat.lt_irrefl t (hbig.trans_le ((Finset.card_le_card ?_).trans (hS' i)))
  refine Finset.union_subset
    ((hs.restrict_obs Finset.subset_union_left).simSupport_subset i) fun j hj => ?_
  -- The set `S` is not empty. Thus the distribution of the observation is not the same for all
  -- inputs. It follows that `R` is not empty and that `V` has two different values.
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
  obtain ⟨x, x', _, hne⟩ := mem_simSupport.mp hj₀
  have : Nonempty R := by
    by_contra hR
    have := not_nonempty_iff.mp hR
    exact hne fun v => by simp [count]
  have : Nontrivial V := by
    by_contra hV
    have := not_nontrivial_iff_subsingleton.mp hV
    exact hne (by rw [Subsingleton.elim x x'])
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  by_contra hjS
  classical
  let y : ι → Fin nI → V := fun i' j' => if i' = i ∧ j' = j then b else a
  have hy : AgreeOn S' (fun _ _ => a) y := by
    intro i' j' hj'
    refine (ite_eq_right ?_).symm
    rintro ⟨rfl, rfl⟩
    exact hjS hj'
  obtain ⟨e, he⟩ := (hs _ _ hy).exists_equiv
  have hm : w j ∈ P ∪ T.image w := Finset.mem_union_right _ (Finset.mem_image_of_mem w hj)
  have hv := congrFun (he (Classical.arbitrary R)) ⟨w j, hm⟩
  simp only [Gadget.obs_apply, hw] at hv
  exact hab (hv.symm.trans (ite_eq_left ⟨rfl, rfl⟩))

/-- The two forms of non-interference are equivalent under the three conditions: a finite number of
inputs, `t < nI`, and input shares that are wires. -/
theorem isLooseNI_iff_isNI [Finite ι] {G : Gadget ι κ nI nO V R W} {t : ℕ} (ht : t < nI)
    (hG : G.InputsProbeable) : IsLooseNI G t ↔ IsNI G t :=
  ⟨fun h => h.isNI ht hG, IsNI.isLooseNI⟩

end

/-- For a masked circuit that obeys `MaskedCircuit.Complete`, the two forms are equivalent for each
order that is less than the number of input shares. The number of inputs and the value type are
finite. The condition `Complete` says that the circuit inputs contain each input share and each
random value. Each circuit of `MaskedCircuit.build` obeys it. -/
theorem MaskedCircuit.isLooseNI_iff_isNI {σ : Cslib.Circuits.Signature.{0}} [Finite ι]
    [Inhabited V] [Fintype V] [DecidableEq V] {c : MaskedCircuit σ ι κ nI nO} (h : c.Complete)
    (I : Cslib.Circuits.Interpretation σ V) {t : ℕ} (ht : t < nI) :
    IsLooseNI (c.toGadget I) t ↔ IsNI (c.toGadget I) t :=
  Masking.isLooseNI_iff_isNI ht (h.inputsProbeable I)

/-! ### The counterexamples -/

/-- A gadget with one input sharing and one wire. The wire is the XOR of the shares in `J`.
This gadget has no separate wires for the input shares. If `J` has one element, the wire is equal to
that input share. -/
def partialXor (J : Finset (Fin n)) (k : ℕ) :
    Gadget Unit Unit n 1 (BitVec k) Unit Unit where
  wire _ x _ := xorSum fun j => if j ∈ J then x () j else 0
  out _ _ := ()

/-- For words of at least one bit, the least simulation set of a probe set of `partialXor J k` that
is not empty is `J`. -/
theorem simulatable_partialXor_iff {J : Finset (Fin n)} {k : ℕ} (hk : 1 ≤ k) {P : Finset Unit}
    (hP : P.Nonempty) {S : Unit → Finset (Fin n)} :
    Simulatable ((partialXor J k).obs P) S ↔ J ⊆ S () := by
  constructor
  · intro h j hj
    by_contra hjS
    let y : Unit → Fin n → BitVec k := fun _ => Function.update (fun _ => 0) j 1
    have hy : AgreeOn S (fun _ _ => 0) y := by
      intro _ l hl
      have hne : l ≠ j := fun e => hjS (e ▸ hl)
      simp [y, hne]
    obtain ⟨e, he⟩ := (h _ _ hy).exists_equiv
    obtain ⟨w, hw⟩ := hP
    have hv := congrFun (he ()) ⟨w, hw⟩
    have h₁ : xorSum (fun l => if l ∈ J then y () l else 0) = 1 := by
      rw [show (fun l => if l ∈ J then y () l else 0) = Function.update (fun _ => 0) j 1 from ?_]
      · exact xorSum_update_zero j 1
      · funext l
        by_cases hl : l = j
        · subst hl
          simp [hj, y]
        · simp [y, hl]
    have h₀ : xorSum (fun l => if l ∈ J then (0 : BitVec k) else 0) = 0 := by
      simp only [ite_self]
      exact xorSum_const_zero
    exact one_ne_zero_bitVec hk (h₁.symm.trans (hv.trans h₀))
  · intro h
    refine simulatable_of_pointwise fun x x' hx _ => funext fun _ => ?_
    refine congrArg xorSum (funext fun l => ?_)
    by_cases hl : l ∈ J
    · simp [hl, hx () l (h hl)]
    · simp [hl]

/-- For words of at least one bit and for `t ≥ 1`, the gadget `partialXor J k` is loosely
`t`-non-interfering exactly for `|J| ≤ t`. For `t = 0`, each gadget is loosely non-interfering. -/
theorem isLooseNI_partialXor_iff {J : Finset (Fin n)} {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    IsLooseNI (partialXor J k) t ↔ J.card ≤ t := by
  constructor
  · intro h
    obtain ⟨S, hS, hs⟩ := h {()} (by simpa using ht)
    exact (Finset.card_le_card
      ((simulatable_partialXor_iff hk (by simp)).mp hs)).trans (hS ())
  · intro h P _
    refine ⟨fun _ => J, fun _ => h, ?_⟩
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact simulatable_of_pointwise fun _ _ _ _ => funext fun w =>
        absurd w.2 (Finset.notMem_empty _)
    · exact (simulatable_partialXor_iff hk hP).mpr (Finset.Subset.refl _)

/-- For words of at least one bit and for `t ≥ 1`, the gadget `partialXor J k` is
`t`-non-interfering in the tight form exactly if `J` has at most one share. For `t = 0`, each gadget
is non-interfering. -/
theorem isNI_partialXor_iff {J : Finset (Fin n)} {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    IsNI (partialXor J k) t ↔ J.card ≤ 1 := by
  constructor
  · intro h
    exact (isLooseNI_partialXor_iff hk le_rfl).mp (h.mono ht).isLooseNI
  · intro h
    rw [isNI_iff_forall_isLooseNI]
    intro t' _
    rcases Nat.eq_zero_or_pos t' with rfl | ht'
    · exact (isNI_zero _).isLooseNI
    · exact (isLooseNI_partialXor_iff hk ht').mpr (h.trans ht')

/-- **The condition on the input shares is necessary.** For each order `t ≥ 2`, each number of
shares `n > t`, and words of at least one bit, a gadget with one input exists that is
`t`-non-interfering in the loose form and not in the tight form. Its only wire is the XOR of `t`
shares. -/
theorem exists_isLooseNI_not_isNI (n t k : ℕ) (ht : 2 ≤ t) (htn : t < n) (hk : 1 ≤ k) :
    ∃ J : Finset (Fin n), IsLooseNI (partialXor J k) t ∧ ¬ IsNI (partialXor J k) t := by
  obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq
    (show t ≤ (Finset.univ : Finset (Fin n)).card by simpa using htn.le)
  exact ⟨J, (isLooseNI_partialXor_iff hk (by omega)).mpr hJ.le,
    fun h => by have := (isNI_partialXor_iff hk (by omega)).mp h; omega⟩

/-- The counterexample with three shares, the order two, and one wire `x 0 ⊕ x 1`. It is loosely
2-non-interfering. It is not 2-non-interfering in the tight form. It is also not loosely
1-non-interfering. Thus the loose form is not monotone in the order. -/
theorem partialXor_three (k : ℕ) (hk : 1 ≤ k) :
    (∀ x r, (partialXor ({0, 1} : Finset (Fin 3)) k).wire () x r = x () 0 ^^^ x () 1) ∧
      IsLooseNI (partialXor ({0, 1} : Finset (Fin 3)) k) 2 ∧
      ¬ IsNI (partialXor ({0, 1} : Finset (Fin 3)) k) 2 ∧
      ¬ IsLooseNI (partialXor ({0, 1} : Finset (Fin 3)) k) 1 := by
  refine ⟨fun x _ => ?_, (isLooseNI_partialXor_iff hk (by omega)).mpr (by decide),
    fun h => absurd ((isNI_partialXor_iff hk (by omega)).mp h) (by decide),
    fun h => absurd ((isLooseNI_partialXor_iff hk le_rfl).mp h) (by decide)⟩
  change xorSum _ = _
  simp [xorSum_succ]

/-- With one more wire for each input share, the gadget `partialXor J k` is not loosely
`t`-non-interfering for `|J| ≥ 2`, `k ≥ 1`, and `1 ≤ t < n`. Thus, for these orders, it is no longer
a counterexample when the input shares are wires. For `t ≥ n`, `isLooseNI_of_le` applies, and the
gadget is loosely `t`-non-interfering. -/
theorem not_isLooseNI_withInputs_partialXor {J : Finset (Fin n)} {k t : ℕ} (hk : 1 ≤ k)
    (hJ : 2 ≤ J.card) (ht : 1 ≤ t) (htn : t < n) :
    ¬ IsLooseNI (partialXor J k).withInputs t := by
  intro h
  have hNI := h.isNI htn (partialXor J k).inputsProbeable_withInputs
  obtain ⟨S, hS, hs⟩ := hNI {.inl ()} (by simpa using ht)
  have hs' : Simulatable ((partialXor J k).obs {()}) S :=
    hs.comp fun v w => v ⟨.inl w.1, by simp⟩
  have := Finset.card_le_card ((simulatable_partialXor_iff hk (by simp)).mp hs')
  have := hS ()
  simp at this
  omega

/-- **The condition `t < nI` is necessary.** For each order `t` that is not less than the number of
shares `n ≥ 2`, and for words of at least one bit, the gadget with the wire `x 0 ⊕ … ⊕ x (n - 1)`
and with a wire for each input share is `t`-non-interfering in the loose form and not in the tight
form. -/
theorem isLooseNI_not_isNI_of_le (n t k : ℕ) (hn : 2 ≤ n) (htn : n ≤ t) (hk : 1 ≤ k) :
    (partialXor (Finset.univ : Finset (Fin n)) k).withInputs.InputsProbeable ∧
      IsLooseNI (partialXor (Finset.univ : Finset (Fin n)) k).withInputs t ∧
      ¬ IsNI (partialXor (Finset.univ : Finset (Fin n)) k).withInputs t :=
  ⟨Gadget.inputsProbeable_withInputs _, isLooseNI_of_le _ htn, fun h =>
    not_isLooseNI_withInputs_partialXor hk (by simpa using hn) le_rfl (by omega)
      (h.mono (by omega)).isLooseNI⟩

/-! ### The counterexample with an infinite number of inputs -/

open Classical in
/-- A gadget with one input sharing for each natural number, and one wire. The wire tells whether
the shares in `J` are `true` for all inputs but a finite number of them. -/
noncomputable def cofiniteAnd (J : Finset (Fin n)) : Gadget ℕ Unit n 1 Bool Unit Unit where
  wire _ x _ := decide (∃ N, ∀ i, N ≤ i → ∀ j ∈ J, x i j = true)
  out _ _ := ()

/-- The gadget `cofiniteAnd J` with a wire for each input share is loosely `t`-non-interfering for
`|J| ≤ t`.

A probe set touches a finite number of inputs. For these inputs, the simulator uses the probed
shares only. The wire of `cofiniteAnd J` does not depend on a finite number of inputs. For all other
inputs, the simulator uses the shares in `J`. -/
theorem isLooseNI_withInputs_cofiniteAnd {J : Finset (Fin n)} {t : ℕ} (hJ : J.card ≤ t) :
    IsLooseNI (cofiniteAnd J).withInputs t := by
  intro P hP
  let A (i : ℕ) : Finset (Fin n) :=
    Finset.univ.filter fun j => (.inr (i, j) : Unit ⊕ ℕ × Fin n) ∈ P
  refine ⟨fun i => if (A i).Nonempty then A i else J, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · refine (Finset.card_le_card_of_injOn (fun j => Sum.inr (i, j)) ?_ ?_).trans hP
      · intro j hj
        exact (Finset.mem_filter.mp hj).2
      · intro a _ b _ e
        simpa using e
    · exact hJ
  · refine simulatable_of_pointwise fun x x' hx _ => funext fun w => ?_
    obtain ⟨u | ⟨i, j⟩, hw⟩ := w
    · -- No input from `M` on has a probed share.
      let M := (P.toRight.image Prod.fst).sup id + 1
      have hM (i : ℕ) (hi : M ≤ i) : ¬ (A i).Nonempty := by
        rintro ⟨j, hj⟩
        have : i ≤ (P.toRight.image Prod.fst).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr
            ⟨(i, j), Finset.mem_toRight.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
        omega
      have key (y y' : ℕ → Fin n → Bool) (hy : ∀ i, M ≤ i → ∀ j ∈ J, y i j = y' i j) :
          (∃ N, ∀ i, N ≤ i → ∀ j ∈ J, y i j = true) →
            ∃ N, ∀ i, N ≤ i → ∀ j ∈ J, y' i j = true := by
        rintro ⟨N, hN⟩
        exact ⟨max N M, fun i hi j hj => (hy i ((le_max_right _ _).trans hi) j hj).symm.trans
          (hN i ((le_max_left _ _).trans hi) j hj)⟩
      have hJx (i : ℕ) (hi : M ≤ i) (j : Fin n) (hj : j ∈ J) : x i j = x' i j :=
        hx i j (by simpa [hM i hi] using hj)
      exact decide_eq_decide.mpr
        ⟨key x x' hJx, key x' x fun i hi j hj => (hJx i hi j hj).symm⟩
    · have hj : j ∈ A i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw⟩
      exact hx i j (by simpa [show (A i).Nonempty from ⟨j, hj⟩] using hj)

/-- The gadget `cofiniteAnd J` with a wire for each input share is not `t`-non-interfering in the
tight form for `|J| ≥ 2` and `t ≥ 1`.

One probe on the wire of `cofiniteAnd J` permits at most one share of each input. Thus each input
has a share in `J` that the simulator does not know. A change of these shares changes the wire. -/
theorem not_isNI_withInputs_cofiniteAnd {J : Finset (Fin n)} {t : ℕ} (hJ : 2 ≤ J.card)
    (ht : 1 ≤ t) : ¬ IsNI (cofiniteAnd J).withInputs t := by
  intro h
  obtain ⟨S, hS, hs⟩ := h {.inl ()} (by simpa using ht)
  have hm (i : ℕ) : ∃ j ∈ J, j ∉ S i := by
    by_contra hne
    push Not at hne
    have := (Finset.card_le_card hne).trans (hS i)
    rw [Finset.card_singleton] at this
    omega
  choose m hmJ hmS using hm
  have hx : AgreeOn S (fun _ _ => true) fun i j => decide (j ≠ m i) := by
    intro i j hj
    have : j ≠ m i := fun e => hmS i (e ▸ hj)
    simp [this]
  obtain ⟨e, he⟩ := (hs _ _ hx).exists_equiv
  have hv := congrFun (he ()) ⟨.inl (), Finset.mem_singleton_self _⟩
  obtain ⟨N, hN⟩ := (decide_eq_decide.mp hv).mpr ⟨0, fun _ _ _ _ => rfl⟩
  simpa using hN N le_rfl (m N) (hmJ N)

/-- **The condition `[Finite ι]` is necessary.** For each order `t ≥ 2` and each number of shares
`n > t`, a gadget with an infinite number of inputs exists that has a wire for each input share, and
that is `t`-non-interfering in the loose form and not in the tight form. -/
theorem exists_inputsProbeable_isLooseNI_not_isNI (n t : ℕ) (ht : 2 ≤ t) (htn : t < n) :
    ∃ G : Gadget ℕ Unit n 1 Bool Unit (Unit ⊕ ℕ × Fin n),
      G.InputsProbeable ∧ IsLooseNI G t ∧ ¬ IsNI G t := by
  obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq
    (show t ≤ (Finset.univ : Finset (Fin n)).card by simpa using htn.le)
  exact ⟨(cofiniteAnd J).withInputs, Gadget.inputsProbeable_withInputs _,
    isLooseNI_withInputs_cofiniteAnd hJ.le, not_isNI_withInputs_cofiniteAnd (by omega) (by omega)⟩

end Masking
