/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.RandomProbing.FailureFunction
public import Masking.Security.Relations
public import Masking.Circuit.Masked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Random probing security of a gadget

In the random probing model, each wire leaks with the probability `p`, and the leakage events
are independent. A set `P` of leaking wires is a *failure set* if the distribution of its
values depends on the secrets. The gadget is `(p, ε)`-random probing secure if the set of the
leaking wires is a failure set with a probability of at most `ε`.

The parameter `L` of the definitions is the set of the wires that can leak. Its size is the
number `s` in the failure function. The parameter is necessary because the conventions of the
literature are different: Belaïd et al. do not let the output wires of a gadget leak, because
the output wires are the input wires of the next gadget.

## Main definitions

* `Masking.IsFailureSet G enc P`: the distribution of the values on `P` depends on the secrets.
* `Masking.IsThresholdFailure G t P`: the simulation of `P` needs more than `t` shares of an
  input.
* `Masking.IsRandomProbingSecure G enc L p ε`: the failure function is at most `ε` at `p`.
* `Masking.leakageDist`: the weighted mean, over the sets of leaking wires, of the statistical
  distances between the values for two secrets.
* `Masking.leakageLaw`: the joint law of the set of the leaking wires and of their values.
* `Masking.MaskedCircuit.wires`: the wires of a program, without the constant wire `none`. Each
  identifier of the program is in this set one time.

## Main statements

* `Masking.isProbingSecure_iff_failureCoeff`: `t`-probing security is equivalent to
  `c i = 0` for each `i ≤ t`.
* `Masking.IsFailureSet.mono`: a superset of a failure set is a failure set.
* `Masking.IsProbingSecure.failureFn_le`: the bound for a `t`-probing secure gadget, for
  `0 ≤ p ≤ 1`.
* `Masking.isFailureSet_map_iff`: the failure sets of a table of the wire values.
* `Masking.leakageDist_eq`: for `0 ≤ p ≤ 1`, `leakageDist` is the statistical distance between the
  joint laws for two secrets.
* `Masking.IsRandomProbingSecure.leakageDist_le`: `(p, ε)`-random probing security gives
  `leakageDist ≤ ε`, for a surjective decoder, a nonempty type `R`, and `0 ≤ p ≤ 1`.
* `Masking.IsRandomProbingSecure.exists_simulator`: with the same conditions and a nonempty type
  `V`, a law that does not depend on the secrets is `ε`-close to the leakage of each secret.
* `Masking.hasAmplificationOrder_of_isProbingSecure`: a gadget with `n + 1` input shares that is
  `n`-probing secure has the amplification order `n + 1`. The conditions are a surjective decoder,
  two or more values, a nonempty type `R`, and that all shares of one input can leak.

## Implementation notes

The relation `SameDist` compares counts by cross multiplication. Thus it is always true if one of
the two sample spaces is empty. The function `statDist` has a division, and a division by zero has
the value zero in Lean. The theorems about distances thus have the conditions that each secret has
a sharing (`Encoding.IsSurjective`) and that the type `R` of the random values is not empty.

The literature uses a *simulation with abort*: the simulator fails for some sets `P`, and it is
perfect for all other sets. A perfect simulator without an input exists for `P` exactly if the
distribution on `P` does not depend on the secrets. Thus the failure sets of this file are the
sets for which the best simulator fails.

## References

* S. Belaïd, J.-S. Coron, E. Prouff, M. Rivain, A. R. Taleb, *Random Probing Security:
  Verification, Composition, Expansion and New Constructions*, CRYPTO 2020, Definitions 4 and 5,
  Section 3.1.
* M. Rivain, *On the Provable Security of Cryptographic Implementations*, habilitation thesis,
  2022, Definition 9 and Section 6.2.
-/

@[expose] public section

namespace Masking

open Finset

variable {ι κ : Type*} {nI nO : ℕ} {V R W K : Type*}

/-! ### Failure sets -/

section Failure

variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype R]

/-- The values on the wires `P` for uniformly random sharings of the secrets `s`. -/
def Gadget.secretObs (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V) (P : Finset W)
    (s : ι → V) (q : ((i : ι) → enc.Sharing (s i)) × R) : P → V :=
  G.obs P (fun i => (q.1 i).1) q.2

/-- `P` is a failure set: the distribution of the values on `P` depends on the secrets. -/
def IsFailureSet [DecidableEq W] (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V)
    (P : Finset W) : Prop :=
  ∃ s s' : ι → V, ¬ SameDist (G.secretObs enc P s) (G.secretObs enc P s')

/-- `P` is a failure set for the threshold `t`: no selection of at most `t` shares of each input
is sufficient for the simulation of the values on `P`. -/
def IsThresholdFailure (G : Gadget ι κ nI nO V R W) (t : ℕ) (P : Finset W) : Prop :=
  ∀ S : ι → Finset (Fin nI), (∀ i, (S i).card ≤ t) → ¬ Simulatable (G.obs P) S

variable [DecidableEq W]

/-- A finite check decides if a set of wires is a failure set. -/
instance IsFailureSet.decidable (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V) :
    DecidablePred (IsFailureSet G enc) := fun P => by
  unfold IsFailureSet
  infer_instance

omit [DecidableEq W] in
instance IsThresholdFailure.decidable (G : Gadget ι κ nI nO V R W) (t : ℕ) :
    DecidablePred (IsThresholdFailure G t) := fun P => by
  unfold IsThresholdFailure
  infer_instance

/-- Probing security in terms of failure sets. -/
theorem isProbingSecure_iff_failureSet {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V}
    {t : ℕ} : IsProbingSecure G enc t ↔ ∀ P : Finset W, P.card ≤ t → ¬ IsFailureSet G enc P := by
  simp only [IsFailureSet, not_exists, not_not]
  rfl

/-- A superset of a failure set is a failure set. -/
theorem IsFailureSet.mono {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {P Q : Finset W}
    (h : IsFailureSet G enc P) (hPQ : P ⊆ Q) : IsFailureSet G enc Q := by
  obtain ⟨s, s', hs⟩ := h
  exact ⟨s, s', fun hQ => hs (hQ.comp (Finset.restrict₂ (π := fun _ => V) hPQ))⟩

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq W] in
/-- A superset of a failure set for the threshold `t` is a failure set for the threshold `t`. -/
theorem IsThresholdFailure.mono {G : Gadget ι κ nI nO V R W} {t : ℕ} {P Q : Finset W}
    (h : IsThresholdFailure G t P) (hPQ : P ⊆ Q) : IsThresholdFailure G t Q :=
  fun S hS hs => h S hS (hs.restrict_obs hPQ)

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq W] in
/-- With a larger threshold, fewer sets are failure sets. -/
theorem IsThresholdFailure.anti {G : Gadget ι κ nI nO V R W} {t t' : ℕ} {P : Finset W}
    (h : IsThresholdFailure G t' P) (ht : t ≤ t') : IsThresholdFailure G t P :=
  fun S hS => h S fun i => (hS i).trans ht

/-- If `t` shares do not depend on the secret, each failure set is a failure set for the
threshold `t`. -/
theorem IsFailureSet.isThresholdFailure {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V}
    {t : ℕ} {P : Finset W} (h : IsFailureSet G enc P) (henc : enc.IsPrivate t) :
    IsThresholdFailure G t P := by
  intro S hS hs
  obtain ⟨s, s', hn⟩ := h
  exact hn ((hs.joint_sharing hS henc s s').comp Prod.snd)

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq W] in
/-- For a non-interfering gadget, a failure set for the threshold `t` has more than `t` wires. -/
theorem IsNI.not_isThresholdFailure {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsNI G t)
    {P : Finset W} (hP : P.card ≤ t) : ¬ IsThresholdFailure G t P := by
  intro hf
  obtain ⟨S, hS, hs⟩ := h P hP
  exact hf S (fun i => (hS i).trans hP) hs

/-- A wire with a constant value does not change the property of a set to be a failure set. -/
theorem isFailureSet_insert_const {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {w : W}
    {c : V} (hw : ∀ x r, G.wire w x r = c) (P : Finset W) :
    IsFailureSet G enc (insert w P) ↔ IsFailureSet G enc P := by
  refine ⟨?_, fun h => h.mono (subset_insert w P)⟩
  rintro ⟨s, s', h⟩
  refine ⟨s, s', fun hP => h ?_⟩
  let φ (y : P → V) (v : (insert w P : Finset W)) : V := if hv : v.1 ∈ P then y ⟨v.1, hv⟩ else c
  have e (s : ι → V) : G.secretObs enc (insert w P) s = φ ∘ G.secretObs enc P s := by
    funext q v
    by_cases hv : v.1 ∈ P
    · simp [φ, hv, Gadget.secretObs]
    · have he : v.1 = w := (mem_insert.mp v.2).resolve_right hv
      simp only [φ, hv, Gadget.secretObs, Gadget.obs, Function.comp_apply, dite_false]
      rw [he, hw]
  rw [e, e]
  exact hP.comp φ

/-! ### Random probing security -/

section Secure

variable (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V)

/-- `(p, ε)`-random probing security for the leaking wires `L`: the probability that the leaking
wires are a failure set is at most `ε`. -/
def IsRandomProbingSecure [CommRing K] [LE K] (L : Finset W) (p ε : K) : Prop :=
  failureFn (IsFailureSet G enc) L p ≤ ε

/-- A finite check decides random probing security for concrete values of `p` and `ε`. -/
instance IsRandomProbingSecure.decidable [CommRing K] [LE K] [DecidableLE K] (L : Finset W)
    (p ε : K) : Decidable (IsRandomProbingSecure G enc L p ε) := by
  unfold IsRandomProbingSecure
  infer_instance

variable {G enc}

/-- `t`-probing security is equivalent to `c i = 0` for each `i ≤ t`. -/
theorem isProbingSecure_iff_failureCoeff [Fintype W] {t : ℕ} :
    IsProbingSecure G enc t ↔ ∀ i ≤ t, failureCoeff (IsFailureSet G enc) univ i = 0 := by
  simp only [isProbingSecure_iff_failureSet, failureCoeff_eq_zero_iff]
  constructor
  · exact fun h i hi P _ hP => h P (hP.trans_le hi)
  · exact fun h P hP => h P.card hP P (subset_univ P) rfl

/-- `t`-probing security gives `c i = 0` for each `i ≤ t`, for each set of leaking wires. -/
theorem IsProbingSecure.failureCoeff_eq_zero {t : ℕ} (h : IsProbingSecure G enc t)
    (L : Finset W) {i : ℕ} (hi : i ≤ t) : failureCoeff (IsFailureSet G enc) L i = 0 :=
  (failureCoeff_eq_zero_iff _ _ _).mpr fun P _ hP =>
    isProbingSecure_iff_failureSet.mp h P (hP.trans_le hi)

/-- With a private encoding, the failure coefficients for the secrets are at most the failure
coefficients for the threshold `t`. -/
theorem failureCoeff_le_threshold {t : ℕ} (henc : enc.IsPrivate t) (L : Finset W) (i : ℕ) :
    failureCoeff (IsFailureSet G enc) L i ≤ failureCoeff (IsThresholdFailure G t) L i :=
  card_le_card (monotone_filter_right _ fun _ _ h => h.isThresholdFailure henc)

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq W] in
/-- A `t`-non-interfering gadget has `c i = 0` for the threshold `t` and each `i ≤ t`. -/
theorem IsNI.failureCoeff_threshold_eq_zero {t : ℕ} [DecidablePred (IsThresholdFailure G t)]
    (h : IsNI G t) (L : Finset W) {i : ℕ} (hi : i ≤ t) :
    failureCoeff (IsThresholdFailure G t) L i = 0 :=
  (failureCoeff_eq_zero_iff _ _ _).mpr fun _ _ hP => h.not_isThresholdFailure (hP.trans_le hi)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Finset W} {p ε : K}

/-- The bound for a `t`-probing secure gadget: the failure probability is at most the
probability that more than `t` wires leak. -/
theorem IsProbingSecure.failureFn_le {t : ℕ} (h : IsProbingSecure G enc t) (L : Finset W)
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    failureFn (IsFailureSet G enc) L p ≤
      ∑ i ∈ Ioc t L.card, (L.card.choose i : K) * p ^ i * (1 - p) ^ (L.card - i) :=
  failureFn_le_choose h₀ h₁ fun P _ hP => isProbingSecure_iff_failureSet.mp h P hP

/-- `t`-probing security gives random probing security with an explicit `ε`. -/
theorem IsProbingSecure.isRandomProbingSecure {t : ℕ} (h : IsProbingSecure G enc t)
    (L : Finset W) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    IsRandomProbingSecure G enc L p (∑ i ∈ Ioc t L.card, (L.card.choose i : K) * p ^ i) :=
  (h.failureFn_le L h₀ h₁).trans (sum_choose_le h₀ h₁ L.card t)

/-- Random probing security for a leakage probability gives random probing security for each
smaller leakage probability. -/
theorem IsRandomProbingSecure.mono_prob {q : K} (h : IsRandomProbingSecure G enc L q ε)
    (h₀ : 0 ≤ p) (hpq : p ≤ q) (h₁ : q ≤ 1) : IsRandomProbingSecure G enc L p ε :=
  (failureFn_mono_prob h₀ hpq h₁ fun _ _ hPQ hP => hP.mono hPQ).trans h

omit [IsStrictOrderedRing K] in
/-- A larger `ε` is a weaker statement. -/
theorem IsRandomProbingSecure.mono {ε' : K} (h : IsRandomProbingSecure G enc L p ε)
    (hε : ε ≤ ε') : IsRandomProbingSecure G enc L p ε' :=
  h.trans hε

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A constant wire does not change the failure function. -/
theorem failureFn_insert_const {w : W} {c : V} (hw : ∀ x r, G.wire w x r = c) (hL : w ∉ L) :
    failureFn (IsFailureSet G enc) (insert w L) p = failureFn (IsFailureSet G enc) L p :=
  failureFn_insert_of_null _ _ p hL fun P _ => isFailureSet_insert_const hw P

end Secure

end Failure

/-! ### A table of the wire values -/

section Table

/-- Two pairs of random variables have the same relation `SameDist` if each pair is a function of
the other pair. -/
private theorem sameDist_iff_of_comp {A B B' α β : Type*} [Fintype A] [Nonempty A] [Fintype B]
    [Fintype B'] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : A ≃ B)
    (e' : A ≃ B') {f : B → α} {f' : B' → α} {g g' : A → β} (u : β → α) (v : α → β)
    (hf : f ∘ e = u ∘ g) (hf' : f' ∘ e' = u ∘ g') (hg : v ∘ (f ∘ e) = g)
    (hg' : v ∘ (f' ∘ e') = g') :
    SameDist f f' ↔ SameDist g g' := by
  have : Nonempty B := e.nonempty_congr.mp inferInstance
  have : Nonempty B' := e'.nonempty_congr.mp inferInstance
  constructor
  · intro h
    have h := (((sameDist_comp_equiv e f).trans h).trans (sameDist_comp_equiv e' f').symm).comp v
    rwa [hg, hg'] at h
  · intro h
    have h := h.comp u
    rw [← hf, ← hf'] at h
    exact ((sameDist_comp_equiv e f).symm.trans h).trans (sameDist_comp_equiv e' f')

variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq W]

/-- Find the failure sets in a table of the wire values. The embedding `e` numbers the wires. The
bijections `φ s` give the sharings of the secrets `s` and the random values from a sample space
`A` that does not depend on the secrets. The table `val s a i` has the value of the wire `i`. -/
theorem isFailureSet_map_iff {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {I A : Type*}
    [Fintype A] [Nonempty A] [DecidableEq I] (e : I ↪ W)
    (φ : ∀ s : ι → V, A ≃ ((i : ι) → enc.Sharing (s i)) × R) (val : (ι → V) → A → I → V)
    (h : ∀ s a i, G.wire (e i) (fun j => ((φ s a).1 j).1) (φ s a).2 = val s a i)
    (P : Finset I) :
    IsFailureSet G enc (P.map e) ↔
      ∃ s s', ¬ SameDist (fun a (i : P) => val s a i.1) (fun a (i : P) => val s' a i.1) := by
  let extend (y : P → V) (w : P.map e) : V :=
    y ⟨(mem_map.mp w.2).choose, (mem_map.mp w.2).choose_spec.1⟩
  let back (y : P.map e → V) (i : P) : V := y ⟨e i.1, mem_map_of_mem _ i.2⟩
  have hextend (s : ι → V) :
      G.secretObs enc (P.map e) s ∘ φ s = extend ∘ fun a (i : P) => val s a i.1 := by
    funext a w
    have hw := (mem_map.mp w.2).choose_spec.2
    exact (congrArg (fun v => G.wire v _ _) hw.symm).trans (h _ _ _)
  have hback (s : ι → V) :
      back ∘ (G.secretObs enc (P.map e) s ∘ φ s) = fun a (i : P) => val s a i.1 := by
    funext a i
    exact h _ _ _
  exact exists_congr fun s => exists_congr fun s' => not_congr <|
    sameDist_iff_of_comp (φ s) (φ s') extend back (hextend s) (hextend s') (hback s) (hback s')

end Table

/-! ### The statistical distance between two leakages -/

section Distance

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {R' Ω : Type*}

/-- The statistical distance between two random variables with uniform sample spaces. The sample
spaces must not be empty. For an empty sample space, each quotient is a division by zero, and it
has the value zero. -/
def statDist (K : Type*) [Field K] [LinearOrder K] [Fintype R] [Fintype R'] [Fintype Ω]
    [DecidableEq Ω] (f : R → Ω) (g : R' → Ω) : K :=
  (∑ v, |(count f v : K) / Fintype.card R - (count g v : K) / Fintype.card R'|) / 2

/-- The statistical distance is not negative. -/
theorem statDist_nonneg [Fintype R] [Fintype R'] [Fintype Ω] [DecidableEq Ω] (f : R → Ω)
    (g : R' → Ω) : 0 ≤ statDist K f g :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

/-- Equal distributions have the distance zero. -/
theorem SameDist.statDist_eq_zero [Fintype R] [Fintype R'] [Nonempty R] [Nonempty R']
    [Fintype Ω] [DecidableEq Ω] {f : R → Ω} {g : R' → Ω} (h : SameDist f g) :
    statDist K f g = 0 := by
  have hR : (Fintype.card R : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hR' : (Fintype.card R' : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e (v : Ω) : (count f v : K) / Fintype.card R - (count g v : K) / Fintype.card R' = 0 := by
    rw [sub_eq_zero, div_eq_div_iff hR hR']
    exact_mod_cast h v
  simp [statDist, e]

private theorem sum_count_div_le_one [Fintype R] [Fintype Ω] [DecidableEq Ω] (h : R → Ω) :
    ∑ v, (count h v : K) / Fintype.card R ≤ 1 := by
  rw [← sum_div]
  have e : ∑ v, (count h v : K) = Fintype.card R := by exact_mod_cast sum_count h
  rw [e]
  exact div_self_le_one _

/-- The statistical distance is at most one. -/
theorem statDist_le_one [Fintype R] [Fintype R'] [Fintype Ω] [DecidableEq Ω] (f : R → Ω)
    (g : R' → Ω) : statDist K f g ≤ 1 := by
  have term (v : Ω) : |(count f v : K) / Fintype.card R - (count g v : K) / Fintype.card R'| ≤
      (count f v : K) / Fintype.card R + (count g v : K) / Fintype.card R' := by
    have a : (0 : K) ≤ (count f v : K) / Fintype.card R := by positivity
    have b : (0 : K) ≤ (count g v : K) / Fintype.card R' := by positivity
    rw [abs_le]
    constructor <;> linarith
  have h := sum_le_sum fun v (_ : v ∈ univ) => term v
  rw [sum_add_distrib] at h
  have hf := sum_count_div_le_one (K := K) f
  have hg := sum_count_div_le_one (K := K) g
  unfold statDist
  linarith

variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq W]

/-- The weighted mean of the statistical distances between the values for the secrets `s` and `s'`.
The mean is over the sets `P` of the leaking wires, with the weights `leakWeight L P p`. For
`0 ≤ p ≤ 1`, the mean is the statistical distance between the joint laws of the set `P` and of the
values on `P` (`Masking.leakageDist_eq`). -/
def leakageDist (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V) (L : Finset W) (p : K)
    (s s' : ι → V) : K :=
  ∑ P ∈ L.powerset, leakWeight L P p * statDist K (G.secretObs enc P s) (G.secretObs enc P s')

/-- `(p, ε)`-random probing security bounds the mean distance between the leakages of two secrets.
The decoder must be surjective, and the gadget must have a random value (a type `R` with one
element is sufficient). Without a sharing of a secret, the sample space is empty: then `SameDist`
is always true, but `statDist` can be `1 / 2`. -/
theorem IsRandomProbingSecure.leakageDist_le [Nonempty R] {G : Gadget ι κ nI nO V R W}
    {enc : Encoding nI V} (henc : enc.IsSurjective) {L : Finset W} {p ε : K} (h₀ : 0 ≤ p)
    (h₁ : p ≤ 1) (h : IsRandomProbingSecure G enc L p ε) (s s' : ι → V) :
    leakageDist G enc L p s s' ≤ ε := by
  have (a : ι → V) (i : ι) : Nonempty (enc.Sharing (a i)) :=
    let ⟨x, hx⟩ := henc (a i)
    ⟨⟨x, hx⟩⟩
  refine le_trans ?_ h
  rw [failureFn_eq_sum]
  refine sum_le_sum fun P _ => ?_
  split
  · exact mul_le_of_le_one_right (leakWeight_nonneg L P h₀ h₁) (statDist_le_one _ _)
  · next hP =>
    simp only [IsFailureSet, not_exists, not_not] at hP
    rw [(hP s s').statDist_eq_zero, mul_zero]

/-! ### The joint law of the leaking wires and of their values -/

/-- A leakage: the set of the leaking wires, with a value for each of these wires. -/
abbrev Leakage (W V : Type*) := (P : Finset W) × (P → V)

/-- The leakages that have only wires of `L`. -/
def leakages (V : Type*) [Fintype V] (L : Finset W) : Finset (Leakage W V) :=
  L.powerset.sigma fun _ => univ

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The joint law of the leaking wires and of their values for the secrets `s`: the probability of
the leakage `x`. The sample has two independent parts. The first part is the set `P` of the leaking
wires, with the probability `leakWeight L P p`. The second part is a uniform sharing of each secret
together with a uniform random value of the gadget. The leakage is the pair of `P` and of the
values on `P`. -/
def leakageLaw (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V) (L : Finset W) (p : K)
    (s : ι → V) (x : Leakage W V) : K :=
  ∑ P ∈ L.powerset, leakWeight L P p *
    ((count (fun q => (⟨P, G.secretObs enc P s q⟩ : Leakage W V)) x : K) /
      Fintype.card (((i : ι) → enc.Sharing (s i)) × R))

variable {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {L : Finset W} {p ε : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The probability of a leakage is the probability of its set of wires, multiplied by the
probability of its values on this set. -/
theorem leakageLaw_eq (s : ι → V) {P : Finset W} (hP : P ⊆ L) (v : P → V) :
    leakageLaw G enc L p s ⟨P, v⟩ = leakWeight L P p *
      ((count (G.secretObs enc P s) v : K) /
        Fintype.card (((i : ι) → enc.Sharing (s i)) × R)) := by
  have same : count (fun q => (⟨P, G.secretObs enc P s q⟩ : Leakage W V)) ⟨P, v⟩ =
      count (G.secretObs enc P s) v := by
    unfold count
    congr 1
    exact filter_congr fun q _ => by simp
  unfold leakageLaw
  rw [sum_eq_single_of_mem P (mem_powerset.mpr hP), same]
  intro Q _ hQ
  rw [(count_eq_zero_iff _ _).mpr fun q h => hQ (congrArg Sigma.fst h)]
  simp

/-- The probability of a leakage is not negative. -/
theorem leakageLaw_nonneg (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (s : ι → V) (x : Leakage W V) :
    0 ≤ leakageLaw G enc L p s x :=
  sum_nonneg fun P _ => mul_nonneg (leakWeight_nonneg L P h₀ h₁) (by positivity)

/-- The probabilities of all leakages add up to one, if each secret has a sharing. -/
theorem sum_leakageLaw [Nonempty R] (henc : enc.IsSurjective) (s : ι → V) :
    ∑ x ∈ leakages V L, leakageLaw G enc L p s x = 1 := by
  have (i : ι) : Nonempty (enc.Sharing (s i)) :=
    let ⟨x, hx⟩ := henc (s i)
    ⟨⟨x, hx⟩⟩
  have hc : (Fintype.card (((i : ι) → enc.Sharing (s i)) × R) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [leakages, sum_sigma, ← sum_leakWeight L p]
  refine sum_congr rfl fun P hP => ?_
  have hs : ∑ v, (count (G.secretObs enc P s) v : K) =
      Fintype.card (((i : ι) → enc.Sharing (s i)) × R) := by exact_mod_cast sum_count _
  rw [sum_congr rfl fun v _ => leakageLaw_eq s (mem_powerset.mp hP) v, ← mul_sum, ← sum_div, hs,
    div_self hc, mul_one]

/-- **The mean distance is the distance of the joint laws**, for `0 ≤ p ≤ 1`: `leakageDist` is the
statistical distance between the joint laws of the leaking wires and of their values. -/
theorem leakageDist_eq (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (s s' : ι → V) :
    leakageDist G enc L p s s' =
      (∑ x ∈ leakages V L, |leakageLaw G enc L p s x - leakageLaw G enc L p s' x|) / 2 := by
  rw [leakages, sum_sigma, sum_div]
  refine sum_congr rfl fun P hP => ?_
  rw [statDist, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [leakageLaw_eq s (mem_powerset.mp hP), leakageLaw_eq s' (mem_powerset.mp hP), ← mul_sub,
    abs_mul, abs_of_nonneg (leakWeight_nonneg L P h₀ h₁)]

/-- If `P` is not a failure set, the probability of each leakage with the wires `P` is the same for
all secrets. -/
theorem leakageLaw_eq_of_not_isFailureSet [Nonempty R] (henc : enc.IsSurjective) {P : Finset W}
    (hP : P ⊆ L) (h : ¬ IsFailureSet G enc P) (s s' : ι → V) (v : P → V) :
    leakageLaw G enc L p s ⟨P, v⟩ = leakageLaw G enc L p s' ⟨P, v⟩ := by
  have (a : ι → V) (i : ι) : Nonempty (enc.Sharing (a i)) :=
    let ⟨x, hx⟩ := henc (a i)
    ⟨⟨x, hx⟩⟩
  have hc (a : ι → V) : (Fintype.card (((i : ι) → enc.Sharing (a i)) × R) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [IsFailureSet, not_exists, not_not] at h
  rw [leakageLaw_eq s hP, leakageLaw_eq s' hP, (div_eq_div_iff (hc s) (hc s')).mpr]
  exact_mod_cast h s s' v

/-- **The simulator.** For a `(p, ε)`-random probing secure gadget, one law `q` of leakages exists
that does not depend on the secrets, and the leakage of each secret has a statistical distance of
at most `ε` from `q`. This is the form of Belaïd et al. (2020), Definition 5. The law `q` is the
leakage for a fixed secret. It is exact for each set of wires that is not a failure set. The
theorem says nothing about the time that a simulator uses. -/
theorem IsRandomProbingSecure.exists_simulator [Nonempty V] [Nonempty R] (henc : enc.IsSurjective)
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (h : IsRandomProbingSecure G enc L p ε) :
    ∃ q : Leakage W V → K, (∀ x, 0 ≤ q x) ∧ ∑ x ∈ leakages V L, q x = 1 ∧
      (∀ s, ∀ P ⊆ L, ¬ IsFailureSet G enc P → ∀ v : P → V,
        leakageLaw G enc L p s ⟨P, v⟩ = q ⟨P, v⟩) ∧
      ∀ s, (∑ x ∈ leakages V L, |leakageLaw G enc L p s x - q x|) / 2 ≤ ε := by
  obtain ⟨c⟩ := ‹Nonempty V›
  refine ⟨leakageLaw G enc L p fun _ => c, leakageLaw_nonneg h₀ h₁ _, sum_leakageLaw henc _,
    fun s P hP hn v => leakageLaw_eq_of_not_isFailureSet henc hP hn _ _ v, fun s => ?_⟩
  rw [← leakageDist_eq h₀ h₁]
  exact h.leakageDist_le henc h₀ h₁ s _

end Distance

/-! ### The amplification order of a probing secure gadget -/

section Amplification

variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq W]

/-- The wires of all shares of one input are a failure set. -/
theorem isFailureSet_of_inputs [Nontrivial V] [Nonempty R] {G : Gadget ι κ nI nO V R W}
    {enc : Encoding nI V} (henc : enc.IsSurjective) (i : ι) (a : Fin nI → W)
    (ha : ∀ j x r, G.wire (a j) x r = x i j) : IsFailureSet G enc (univ.image a) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨fun _ => u, fun _ => v, fun h => ?_⟩
  have h := h.comp fun y => enc.decode fun j => y ⟨a j, mem_image_of_mem a (mem_univ j)⟩
  have e (c : V) : (fun y => enc.decode fun j => y ⟨a j, mem_image_of_mem a (mem_univ j)⟩) ∘
      G.secretObs enc (univ.image a) (fun _ => c) = fun _ => c := by
    funext q
    simp only [Function.comp_apply, Gadget.secretObs, Gadget.obs, ha]
    exact (q.1 i).2
  rw [e, e] at h
  have (c : V) : Nonempty (enc.Sharing c) :=
    let ⟨x, hx⟩ := henc c
    ⟨⟨x, hx⟩⟩
  have h := h u
  rw [count_const, count_const, ite_eq_left rfl, ite_eq_right huv.symm, Nat.zero_mul] at h
  exact Nat.mul_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero h

/-- A gadget with `n + 1` input shares that is `n`-probing secure has the amplification order
`n + 1` when the wires `a j` of all shares of one input can leak. These wires give the secret. The
decoder must be surjective, the value type must have two or more values, and the type `R` of the
random values must not be empty. -/
theorem hasAmplificationOrder_of_isProbingSecure {n : ℕ} [Nontrivial V] [Nonempty R]
    {G : Gadget ι κ (n + 1) nO V R W} {enc : Encoding (n + 1) V} (henc : enc.IsSurjective)
    (h : IsProbingSecure G enc n) (i : ι) (a : Fin (n + 1) → W)
    (ha : ∀ j x r, G.wire (a j) x r = x i j) {L : Finset W} (hL : ∀ j, a j ∈ L) :
    HasAmplificationOrder (IsFailureSet G enc) L (n + 1) := by
  have hs := isProbingSecure_iff_failureSet.mp h
  have hf := isFailureSet_of_inputs henc i a ha
  have hc : (univ.image a).card ≤ n + 1 := card_image_le.trans (card_fin (n + 1)).le
  have hn : ¬ (univ.image a).card ≤ n := fun hc => hs _ hc hf
  refine hasAmplificationOrder_iff.mpr ⟨⟨univ.image a, ?_, by omega, hf⟩, ?_⟩
  · intro w hw
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    exact hL j
  · exact fun P _ hP => hs P (Nat.lt_succ_iff.mp hP)

end Amplification

/-! ### Masked circuits -/

namespace MaskedCircuit

open Cslib.Circuits

variable {σ : Signature.{0}}

/-- The wires of the program of a masked circuit: the circuit inputs and the gates. Each identifier
of the program is in the set one time, also if more than one gate reads its value. The constant
wire `none` of the gadget is not in the set. -/
def wires (c : MaskedCircuit σ ι κ nI nO) : Finset (Option (Wire c.inputCount c.size)) :=
  univ.map Function.Embedding.some

/-- The number `s` of the wires is the number of the circuit inputs plus the number of the
gates. -/
theorem card_wires (c : MaskedCircuit σ ι κ nI nO) :
    c.wires.card = c.inputCount + c.size := by
  rw [wires, card_map, card_univ]
  let e : Wire c.inputCount c.size ≃ Fin c.inputCount ⊕ Fin c.size :=
    { toFun := fun w => w.elim .inl .inr
      invFun := Sum.elim .input .gate
      left_inv := fun w => by cases w <;> rfl
      right_inv := fun w => by cases w <;> rfl }
  rw [Fintype.card_congr e]
  simp

/-- Each wire of the program is in `wires`. -/
theorem mem_wires (c : MaskedCircuit σ ι κ nI nO) (w : Wire c.inputCount c.size) :
    some w ∈ c.wires :=
  mem_map_of_mem _ (mem_univ w)

variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Inhabited V]

/-- The constant wire `none` does not change the failure function. -/
theorem failureFn_univ [CommRing K] (c : MaskedCircuit σ ι κ nI nO)
    (I : Interpretation σ V) (enc : Encoding nI V) (p : K) :
    failureFn (IsFailureSet (c.toGadget I) enc) univ p =
      failureFn (IsFailureSet (c.toGadget I) enc) c.wires p := by
  have hn : none ∉ c.wires := by simp [wires]
  have he : (univ : Finset (Option (Wire c.inputCount c.size))) = insert none c.wires := by
    ext w
    cases w with
    | none => simp
    | some w => simp [mem_wires]
  rw [he]
  exact failureFn_insert_of_null _ _ p hn fun P _ =>
    isFailureSet_insert_const (c := default) (fun _ _ => rfl) P

/-- **The amplification order of a complete circuit.** A circuit with `n + 1` input shares that
is `n`-probing secure has exactly the amplification order `n + 1`. The input wires of the shares
of one input give the secret. The circuit must have one or more inputs, the value type must have
two or more values, and the decoder must be surjective. -/
theorem hasAmplificationOrder {n : ℕ} [Nonempty ι] [Nontrivial V]
    {c : MaskedCircuit σ ι κ (n + 1) nO} (hc : c.Complete) {I : Interpretation σ V}
    {enc : Encoding (n + 1) V} (henc : enc.IsSurjective)
    (h : IsProbingSecure (c.toGadget I) enc n) :
    HasAmplificationOrder (IsFailureSet (c.toGadget I) enc) c.wires (n + 1) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  choose a ha using fun j => hc (.inl (i, j))
  exact hasAmplificationOrder_of_isProbingSecure henc h i (fun j => some (.input (a j)))
    (fun j x r => c.toGadget_wire_input_share I x r (a j) (i, j) (ha j)) fun j => c.mem_wires _

end MaskedCircuit

end Masking
