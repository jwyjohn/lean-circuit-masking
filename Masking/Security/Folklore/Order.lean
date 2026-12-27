/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Folklore.LooseNI

/-!
# The largest useful order of each notion

A gadget with `n` shares that is `(n - 1)`-PINI is `t`-PINI for each `t`. The tight form of
non-interference has the same property.

Strong non-interference and probing security do not have this property. The bounds in this file have
conditions:

* An SNI gadget has an order less than the number of output shares if its randomness is not empty,
  each input secret has a sharing, and it computes a function that has two different values at one
  output. A witness is `fullRefresh 2 1`: it is 1-SNI, and it is not 2-SNI.
* A probing secure gadget has an order less than the number of input shares if its input shares are
  wires, it has at least one input, its randomness is not empty, the value type has two different
  values, and each secret has a sharing. A witness is `Gadget.wiring Unit 2 (BitVec 1)` with Boolean
  masking: it is 1-probing secure, and it is not 2-probing secure.

The test module `MaskingTest.Security.Folklore.Checks` evaluates the two witnesses.

## Main statements

* `Masking.isPINI_iff_forall`: `(n - 1)`-PINI is equivalent to `t`-PINI for each `t`.
* `Masking.isNI_iff_forall`: `(n - 1)`-NI is equivalent to `t`-NI for each `t`.
* `Masking.IsSNI.lt_of_implements`: the bound on the order of an SNI gadget, under the conditions
  above.
* `Masking.IsProbingSecure.lt_of_inputsProbeable`: the bound on the order of a probing secure
  gadget, under the conditions above.
* `Masking.not_isProbingSecure_of_reach`: a method to prove that a gadget is not probing secure. It
  needs a probe set with at most `t` elements and a sharing of each secret.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {n nI nO : ℕ} {V R W : Type*}
variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- A gadget with `n` shares that is `(n - 1)`-PINI is `t`-PINI for each `t`.
If `|P| + |A| ≥ n`, the set `B` can contain each share index that is not in `A`. -/
theorem IsPINI.of_pred [Fintype κ] {G : Gadget ι κ n n V R W} (h : IsPINI G (n - 1)) (t : ℕ) :
    IsPINI G t := by
  intro P A _
  by_cases hc : P.card + A.card ≤ n - 1
  · exact h P A hc
  · refine ⟨Aᶜ, ?_, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin]
      omega
    · rw [Finset.union_compl]
      exact simulatable_univ _

/-- `(n - 1)`-PINI is equivalent to `t`-PINI for each `t`. -/
theorem isPINI_iff_forall [Fintype κ] {G : Gadget ι κ n n V R W} :
    IsPINI G (n - 1) ↔ ∀ t, IsPINI G t :=
  ⟨IsPINI.of_pred, fun h => h _⟩

omit [DecidableEq W] in
/-- A gadget with `nI` input shares that is `(nI - 1)`-NI is `t`-NI for each `t`. -/
theorem IsNI.of_pred {G : Gadget ι κ nI nO V R W} (h : IsNI G (nI - 1)) (t : ℕ) : IsNI G t := by
  intro P _
  by_cases hc : P.card ≤ nI - 1
  · exact h P hc
  · exact ⟨fun _ => Finset.univ, fun _ => by rw [Finset.card_univ, Fintype.card_fin]; omega,
      simulatable_univ _⟩

omit [DecidableEq W] in
/-- `(nI - 1)`-NI is equivalent to `t`-NI for each `t`. -/
theorem isNI_iff_forall {G : Gadget ι κ nI nO V R W} : IsNI G (nI - 1) ↔ ∀ t, IsNI G t :=
  ⟨IsNI.of_pred, fun h => h _⟩

/-- Strong non-interference has a largest order under three conditions: the randomness is not empty,
each input secret has a sharing, and the gadget computes a function `f` that has two different
values at one output `k`. Then the order is less than the number of output shares. The reason: all
shares of the output `k` together give its value, and the simulation of output shares uses no input
shares.

Without the second condition, the statement is false. If no sharing has the secret `true`, a gadget
with a constant output computes the identity on all secrets that have a sharing. The test module
`MaskingTest.Security.Folklore.Checks` evaluates this example. -/
theorem IsSNI.lt_of_implements [Nonempty R] {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsSNI G t)
    {encIn : Encoding nI V} {encOut : Encoding nO V} {f : (ι → V) → κ → V}
    (hf : Implements G encIn encOut f) (hsurj : encIn.IsSurjective) {s s' : ι → V} {k : κ}
    (hne : f s k ≠ f s' k) : t < nO := by
  by_contra ht
  choose x hx using fun i => hsurj (s i)
  choose x' hx' using fun i => hsurj (s' i)
  have hsim := h.simulatable_outputs ({k} ×ˢ Finset.univ) (by simp; omega)
  obtain ⟨e, he⟩ := (hsim x x' fun _ _ hj => by simp at hj).exists_equiv
  let r := Classical.arbitrary R
  have hout : G.output x' (e r) k = G.output x r k := by
    funext j
    exact congrFun (he r) ⟨G.out k j, Finset.mem_image.mpr ⟨(k, j), by simp, rfl⟩⟩
  have h₁ := hf x r k
  have h₂ := hf x' (e r) k
  rw [funext hx] at h₁
  rw [funext hx', hout] at h₂
  exact hne (h₁.symm.trans h₂)

/-! ### Probing security -/

omit [DecidableEq W] in
/-- To prove that a gadget is not `t`-probing secure, give a probe set `P` with at most `t`
elements, a sharing `x` of the secrets `s`, and a random value `r`, such that no sharing of the
secrets `s'` and no random value give the same values on `P`. Each secret in `s'` must have a
sharing. Without a sharing of `s'`, the definition of probing security compares with an empty sample
space, and the comparison is always true. -/
theorem not_isProbingSecure_of_reach [Fintype ι] [DecidableEq ι] [Fintype V]
    {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ} (P : Finset W) (hP : P.card ≤ t)
    {s s' : ι → V} (x : ι → Fin nI → V) (hx : ∀ i, enc.decode (x i) = s i) (r : R)
    (hs' : ∀ i, ∃ y, enc.decode y = s' i)
    (h : ∀ x' : ι → Fin nI → V, (∀ i, enc.decode (x' i) = s' i) → ∀ r',
      ¬ ∀ w ∈ P, G.wire w x' r' = G.wire w x r) : ¬ IsProbingSecure G enc t := by
  intro hsec
  have e := hsec P hP s s' (G.obs P x r)
  have h₀ : count (fun p : ((i : ι) → enc.Sharing (s' i)) × R =>
      G.obs P (fun i => (p.1 i).1) p.2) (G.obs P x r) = 0 := by
    rw [count_eq_zero_iff]
    intro p hp
    exact h (fun i => (p.1 i).1) (fun i => (p.1 i).2) p.2 fun w hw => congrFun hp ⟨w, hw⟩
  have h₁ : 0 < count (fun p : ((i : ι) → enc.Sharing (s i)) × R =>
      G.obs P (fun i => (p.1 i).1) p.2) (G.obs P x r) :=
    Finset.card_pos.mpr ⟨(fun i => ⟨x i, hx i⟩, r), by simp⟩
  have h₂ : 0 < Fintype.card (((i : ι) → enc.Sharing (s' i)) × R) := by
    choose y hy using hs'
    exact Fintype.card_pos_iff.mpr ⟨(fun i => ⟨y i, hy i⟩, r)⟩
  rw [h₀, Nat.zero_mul] at e
  exact (Nat.mul_pos h₁ h₂).ne' e

/-- Probing security has a largest order when the input shares are wires: the order is less than
the number of input shares. The probes on all shares of one input give its secret. The other
conditions are: the gadget has at least one input, the randomness is not empty, the value type has
two different values, and each secret has a sharing. -/
theorem IsProbingSecure.lt_of_inputsProbeable [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype V]
    [Nontrivial V] [Nonempty R] {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V} {t : ℕ}
    (h : IsProbingSecure G enc t) (hG : G.InputsProbeable) (hsurj : enc.IsSurjective) :
    t < nI := by
  by_contra ht
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let i := Classical.arbitrary ι
  obtain ⟨x, hx⟩ := hsurj a
  choose w hw using hG i
  refine not_isProbingSecure_of_reach (Finset.univ.image w) ?_ (s := fun _ => a)
    (s' := fun _ => b) (fun _ => x) (fun _ => hx) (Classical.arbitrary R) (fun _ => hsurj b)
    ?_ h
  · refine Finset.card_image_le.trans ?_
    simpa using ht
  · intro x' hx' r' he
    have : x' i = x := funext fun j => by
      simpa only [hw] using he (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j))
    exact hab (by rw [← hx, ← hx' i, this])

end Masking
