/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.Refresh.Uniformity
public import Masking.Complexity.LowerBound
public import Masking.Gadgets.Linear

/-!
# A lower bound for the randomness of an SNI refresh

A correct `(n - 1)`-SNI refresh of `n` shares on `k`-bit words with `k ≥ 1` needs at least `n - 1`
random words.

The proof uses the uniformity of `n - 1` output shares
(`Masking.OutputsSimulatable.isUniform_restrict`): a uniform random variable on a type with
`|V| ^ (n - 1)` elements needs a sample space whose size is a multiple of `|V| ^ (n - 1)`.

The bound holds for each gate basis and for each number of gates. It counts the random values
of the circuit, and it does not use the internal probes.

## The hypotheses

* The general statements use the hypotheses that the module
  `Masking.LowerBounds.Refresh.Uniformity` lists: correctness, simulation of each set of at most
  `nO - 1` output positions from no input shares, `encOut.IsShareBijective`, `encIn.IsSurjective`,
  and the surjectivity of `f` at one selected output `l`.
* The divisibility statements also need `Nonempty V`.
* The bounds for the number of random values also need `Nontrivial V`: the type `V` has two or more
  elements. For words this is `k ≥ 1`. If `V` has one element only, a random value gives no
  information. For `k = 0`, the circuit that gives its input shares as output shares is a correct
  SNI refresh with no random word.

## Main statements

* `Masking.OutputsSimulatable.card_pow_dvd`: `|V| ^ (nO - 1)` divides the size of the sample
  space.
* `Masking.MaskedCircuit.le_randCount_of_isSNI`: the general bound for an `(nO - 1)`-SNI circuit.
* `Masking.MaskedCircuit.le_randCount_of_isSNI_of_surjective`: the same bound without the hypothesis
  on the output encoding.
* `Masking.MaskedCircuit.one_le_randCount_of_isSNI`: for the order 1 and each number of shares, a
  circuit has at least one random value.
* `Masking.MaskedCircuit.le_randCount_of_xorRefresh`: the bound for a refresh with Boolean
  masking, for `k ≥ 1`.
* `Masking.MaskedCircuit.le_randCount_of_addRefresh`: the bound for a refresh with masking in a
  finite commutative group with two or more elements.
* `Masking.le_sniComplexity_xorRefresh`: the bound in the vocabulary of
  `Masking.Complexity.LowerBound`, for `k ≥ 1`.
* `Masking.minCost_outputsSimulatable_xorRefresh`: for `k ≥ 1`, the bound `n - 1` is exact for
  circuits that have the weaker property `Masking.OutputsSimulatable`. The circuit
  `Masking.refreshMasks` has this cost. Thus a larger bound for SNI must use the internal probes.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {ι κ : Type*} {nI nO : ℕ} {V R W : Type*}

/-! ### Divisibility -/

section Divisibility

variable [Fintype R] [Fintype V] [DecidableEq V] [DecidableEq W]
variable {G : Gadget ι κ nI nO V R W} {encIn : Encoding nI V} {encOut : Encoding nO V}
  {f : (ι → V) → κ → V}

/-- **Divisibility.** The number `|V| ^ (nO - 1)` divides the size of the sample space. The
hypotheses are `Nonempty V` and the hypotheses of `Masking.OutputsSimulatable.hasUniformOutput`: the
gadget is correct, each set of at most `nO - 1` output positions is simulatable from no input
shares, with all other shares fixed each share of `encOut` is a bijective function of the secret,
each secret has a sharing in `encIn`, and `f` is surjective at the output `l`. -/
theorem OutputsSimulatable.card_pow_dvd [Nonempty V] (hout : OutputsSimulatable G (nO - 1))
    (himp : Implements G encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) :
    Fintype.card V ^ (nO - 1) ∣ Fintype.card R := by
  cases nO with
  | zero => simp
  | succ n =>
    obtain ⟨v⟩ := ‹Nonempty V›
    let T : Finset (Fin (n + 1)) := Finset.univ.erase 0
    have hT : T.card = n := by simp [T]
    have h := (hout.isUniform_restrict himp henc hin l hf (fun _ _ => v) T (by omega)).card_dvd
    rwa [Fintype.card_fun, Fintype.card_coe, hT] at h

/-- **Divisibility for an `(nO - 1)`-SNI gadget.** The other hypotheses are the hypotheses of
`Masking.OutputsSimulatable.card_pow_dvd`. -/
theorem IsSNI.card_pow_dvd [Nonempty V] (hsni : IsSNI G (nO - 1))
    (himp : Implements G encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) :
    Fintype.card V ^ (nO - 1) ∣ Fintype.card R :=
  hsni.outputsSimulatable.card_pow_dvd himp henc hin l hf

end Divisibility

/-! ### The number of random values of a circuit -/

namespace MaskedCircuit

variable {σ : Signature.{0}} [Fintype V] [DecidableEq V] [Inhabited V] [Nontrivial V]

/-- **Randomness lower bound for the weaker property.** Let `V` have two or more elements. Assume
that each set of at most `nO - 1` output positions of the circuit is simulatable from no input
shares. Assume also that the circuit is correct, that `encOut.IsShareBijective` and
`encIn.IsSurjective` hold, and that `f` is surjective at the output `l`.
Then the circuit has at least `nO - 1` random values. -/
theorem le_randCount_of_outputsSimulatable (c : MaskedCircuit σ ι κ nI nO)
    (I : Interpretation σ V) {encIn : Encoding nI V} {encOut : Encoding nO V}
    {f : (ι → V) → κ → V} (hout : OutputsSimulatable (c.toGadget I) (nO - 1))
    (himp : Implements (c.toGadget I) encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) :
    nO - 1 ≤ c.randCount := by
  have h := hout.card_pow_dvd himp henc hin l hf
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.pow_dvd_pow_iff_le_right Fintype.one_lt_card).mp h

/-- **Randomness lower bound.** Let `V` have two or more elements. Assume that the circuit is
`(nO - 1)`-SNI and correct, that `encOut.IsShareBijective` and `encIn.IsSurjective` hold, and that
`f` is surjective at the output `l`. Then the circuit has at least `nO - 1` random values. Here `nO`
is the number of shares of one output sharing. -/
theorem le_randCount_of_isSNI (c : MaskedCircuit σ ι κ nI nO)
    (I : Interpretation σ V) {encIn : Encoding nI V} {encOut : Encoding nO V}
    {f : (ι → V) → κ → V} (hsni : IsSNI (c.toGadget I) (nO - 1))
    (himp : Implements (c.toGadget I) encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) :
    nO - 1 ≤ c.randCount :=
  c.le_randCount_of_outputsSimulatable I hsni.outputsSimulatable himp henc hin l hf

/-- **Randomness lower bound without a hypothesis on the output encoding.** The other hypotheses
are the hypotheses of `Masking.MaskedCircuit.le_randCount_of_isSNI`. The sample space of a circuit
is not empty. Thus `Masking.OutputsSimulatable.isShareBijective` gives the missing hypothesis. -/
theorem le_randCount_of_isSNI_of_surjective (c : MaskedCircuit σ ι κ nI nO)
    (I : Interpretation σ V) {encIn : Encoding nI V} {encOut : Encoding nO V}
    {f : (ι → V) → κ → V} (hsni : IsSNI (c.toGadget I) (nO - 1))
    (himp : Implements (c.toGadget I) encIn encOut f)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) :
    nO - 1 ≤ c.randCount :=
  c.le_randCount_of_isSNI I hsni himp
    (hsni.outputsSimulatable.isShareBijective himp hin l hf) hin l hf

/-- **The order 1.** Let `V` have two or more elements. Assume that the circuit is 1-SNI and
correct, that each secret has a sharing in `encIn`, and that `f` is surjective at the output `l`.
Then the circuit has at least one random value, for each number of shares.

Without a random value, each output share is a constant that does not depend on the input. Thus the
output secret is a constant also. -/
theorem one_le_randCount_of_isSNI (c : MaskedCircuit σ ι κ nI nO)
    (I : Interpretation σ V) {encIn : Encoding nI V} {encOut : Encoding nO V}
    {f : (ι → V) → κ → V} (hsni : IsSNI (c.toGadget I) 1)
    (himp : Implements (c.toGadget I) encIn encOut f)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) :
    1 ≤ c.randCount := by
  by_contra hr
  have : IsEmpty (Fin c.randCount) := Fin.isEmpty_iff.mpr (by omega)
  have hconst (x x' : ι → Fin nI → V) (r : Fin c.randCount → V) :
      (c.toGadget I).output x r l = (c.toGadget I).output x' r l := by
    funext j
    obtain ⟨e, he⟩ := (hsni.outputsSimulatable.sameDist_restrict l {j}
      (Finset.card_singleton j).le x x').exists_equiv
    have h := congrFun (he r) ⟨j, Finset.mem_singleton_self j⟩
    rw [Subsingleton.elim (e r) r] at h
    exact h.symm
  have hex (v : V) : ∃ z : ι → Fin nI → V, f (fun i => encIn.decode (z i)) l = v := by
    obtain ⟨s, hs⟩ := hf v
    choose z hz using fun i => hin (s i)
    exact ⟨z, by rw [funext hz]; exact hs⟩
  obtain ⟨v, v', hv⟩ := exists_pair_ne V
  obtain ⟨z, hz⟩ := hex v
  obtain ⟨z', hz'⟩ := hex v'
  apply hv
  rw [← hz, ← hz', ← himp z (fun _ => default) l, ← himp z' (fun _ => default) l, hconst z z']

/-- **Refresh with masking in a finite commutative group.** Let the group have two or more
elements. A correct `(n - 1)`-SNI refresh of `n` additive shares has at least `n - 1` random values,
for each gate basis. -/
theorem le_randCount_of_addRefresh {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [Inhabited V] [Nontrivial V] {n : ℕ} (c : MaskedCircuit σ (Fin 1) (Fin 1) n n)
    (I : Interpretation σ V) (hsni : IsSNI (c.toGadget I) (n - 1))
    (himp : Implements (c.toGadget I) (addEncoding n V) (addEncoding n V) (fun s => s)) :
    n - 1 ≤ c.randCount := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    exact c.le_randCount_of_isSNI I hsni himp (addEncoding_isShareBijective _ _)
      (addEncoding_isSurjective n V) 0 (fun v => ⟨fun _ => v, rfl⟩)

end MaskedCircuit

private theorem nontrivial_word {k : ℕ} (hk : 1 ≤ k) : Nontrivial (BitVec k) :=
  ⟨0, 1, fun h => Nat.ne_of_gt hk ((BitVec.zero_eq_one_iff k).mp h)⟩

/-- The bound for a correct refresh with Boolean masking, for each gate basis on `k`-bit words with
`k ≥ 1`. The security hypothesis is weaker than SNI: each set of at most `n - 1` output positions is
simulatable from no input shares. -/
theorem MaskedCircuit.le_randCount_of_outputsSimulatable_xorRefresh {σ : Signature.{0}}
    {n k : ℕ} (hk : 1 ≤ k)
    (c : MaskedCircuit σ (Fin 1) (Fin 1) n n) (I : Interpretation σ (BitVec k))
    (hout : OutputsSimulatable (c.toGadget I) (n - 1))
    (himp : Implements (c.toGadget I) (xorEncoding n k) (xorEncoding n k) (fun s => s)) :
    n - 1 ≤ c.randCount := by
  have := nontrivial_word hk
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    exact c.le_randCount_of_outputsSimulatable I hout himp (xorEncoding_isShareBijective _ _)
      (xorEncoding_isSurjective n k) 0 (fun v => ⟨fun _ => v, rfl⟩)

/-- **Refresh with Boolean masking.** A correct `(n - 1)`-SNI refresh of `n` shares on words with
one or more bits has at least `n - 1` random words. -/
theorem MaskedCircuit.le_randCount_of_xorRefresh {n k : ℕ} (hk : 1 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hsni : IsSNI (c.toGadget (wordInterp k)) (n - 1))
    (himp : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s)) :
    n - 1 ≤ c.randCount :=
  c.le_randCount_of_outputsSimulatable_xorRefresh hk (wordInterp k) hsni.outputsSimulatable himp

/-! ### The bound in the vocabulary for lower bounds -/

/-- For words with `k ≥ 1` bits, the SNI complexity of the refresh with `n` shares, for the number
of random words, is at least `n - 1`. The order is `n - 1`. -/
theorem le_sniComplexity_xorRefresh (n k : ℕ) (hk : 1 ≤ k) :
    ((n - 1 : ℕ) : ℕ∞) ≤
      sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding n k) (xorEncoding n k)
        (fun s => s) (n - 1) (fun c => c.randCount) :=
  le_minCost_iff.mpr fun c hc => by
    exact_mod_cast c.le_randCount_of_xorRefresh hk hc.2.2 hc.2.1

/-- The upper bound from the full refresh: `n * (n - 1) / 2` random words are sufficient, for each
word size. -/
theorem sniComplexity_xorRefresh_le (n k : ℕ) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding n k) (xorEncoding n k)
        (fun s => s) (n - 1) (fun c => c.randCount) ≤ ((n * (n - 1) / 2 : ℕ) : ℕ∞) :=
  sniComplexity_le (cost := fun c => c.randCount) (c := fullRefresh n k) _ _ _ _
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fullRefresh_buildOk n k),
      fullRefresh_implements n k, fullRefresh_isSNI n k⟩

/-- For two shares and words with `k ≥ 1` bits, the smallest number of random words of a 1-SNI
refresh is 1. -/
theorem sniComplexity_xorRefresh_two (k : ℕ) (hk : 1 ≤ k) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 2 k) (xorEncoding 2 k)
        (fun s => s) 1 (fun c => c.randCount) = 1 :=
  le_antisymm (sniComplexity_xorRefresh_le 2 k) (le_sniComplexity_xorRefresh 2 k hk)

/-- In `RefreshMasks` with `n` shares, each set of at most `n - 1` output positions is simulatable
from no input shares. -/
theorem refreshMasks_outputsSimulatable (n k : ℕ) :
    OutputsSimulatable ((refreshMasks n k).toGadget (wordInterp k)) (n - 1) :=
  fun O hO => refreshMasks_outputs_simulatable n k O hO

/-- **The bound is exact for the weaker property**, for words with `k ≥ 1` bits. Replace SNI by the
property that each set of at most `n - 1` output positions is simulatable from no input shares. Then
the smallest number of random words of a refresh of `n` shares is `n - 1`. `RefreshMasks` has this
number.

Thus a proof of a larger bound for an SNI refresh must use the internal probes. -/
theorem minCost_outputsSimulatable_xorRefresh (n k : ℕ) (hk : 1 ≤ k) :
    minCost (fun c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n =>
        c.WellFormed ∧
        Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k) (fun s => s) ∧
        OutputsSimulatable (c.toGadget (wordInterp k)) (n - 1))
      (fun c => c.randCount) = ((n - 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact minCost_le (a := refreshMasks n k)
      ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (refreshMasks_buildOk n k),
        refreshMasks_implements n k, refreshMasks_outputsSimulatable n k⟩
  · exact le_minCost_iff.mpr fun c hc => by
      exact_mod_cast c.le_randCount_of_outputsSimulatable_xorRefresh hk (wordInterp k) hc.2.2 hc.2.1

/-! ### Other gadgets

The general bound does not need the identity function. It needs a function that is surjective at one
output, and the hypotheses on the encodings. Thus, for words with `k ≥ 1` bits, it also holds for an
SNI multiplication and for an SNI conversion. -/

/-- Let `k ≥ 1`. An `(n - 1)`-SNI circuit for the bitwise AND of two Boolean sharings with `n`
shares has at least `n - 1` random words. `Masking.iswMul n k` satisfies the hypotheses. -/
theorem MaskedCircuit.le_randCount_of_xorAnd {n k : ℕ} (hk : 1 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n)
    (hsni : IsSNI (c.toGadget (wordInterp k)) (n - 1))
    (himp : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 &&& s 1)) :
    n - 1 ≤ c.randCount := by
  have := nontrivial_word hk
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    exact c.le_randCount_of_isSNI _ hsni himp (xorEncoding_isShareBijective _ _)
      (xorEncoding_isSurjective n k) 0 (fun v => ⟨fun _ => v, by simp⟩)

/-- Let `k ≥ 1`. An `(n - 1)`-SNI conversion from Boolean masking to arithmetic masking with `n`
shares has at least `n - 1` random words. `Masking.goubinSNI k` satisfies the hypotheses for two
shares. `Masking.bczB2A n k` satisfies them for `n ≥ 1`. -/
theorem MaskedCircuit.le_randCount_of_b2a {n k : ℕ} (hk : 1 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hsni : IsSNI (c.toGadget (wordInterp k)) (n - 1))
    (himp : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (addEncoding n (BitVec k))
      (fun s => s)) :
    n - 1 ≤ c.randCount := by
  have := nontrivial_word hk
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    exact c.le_randCount_of_isSNI _ hsni himp (addEncoding_isShareBijective _ _)
      (xorEncoding_isSurjective n k) 0 (fun v => ⟨fun _ => v, rfl⟩)

end Masking
