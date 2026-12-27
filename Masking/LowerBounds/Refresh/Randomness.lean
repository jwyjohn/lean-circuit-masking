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

A correct `(n - 1)`-SNI refresh of `n` shares needs at least `n - 1` random words.

The proof uses the uniformity of `n - 1` output shares
(`Masking.OutputsSimulatable.isUniform_restrict`): a uniform random variable on a type with
`|V| ^ (n - 1)` elements needs a sample space whose size is a multiple of `|V| ^ (n - 1)`.

The bound holds for each gate basis and for each number of gates. It counts the random values
of the circuit, and it does not use the internal probes.

## Main statements

* `Masking.OutputsSimulatable.card_pow_dvd`: `|V| ^ (nO - 1)` divides the size of the sample
  space.
* `Masking.MaskedCircuit.le_randCount_of_isSNI`: the bound for each `(nO - 1)`-SNI circuit that
  implements a function with all values.
* `Masking.MaskedCircuit.le_randCount_of_xorRefresh`: the bound for a refresh with Boolean
  masking.
* `Masking.MaskedCircuit.le_randCount_of_addRefresh`: the bound for a refresh with masking in a
  finite commutative group.
* `Masking.le_sniComplexity_xorRefresh`: the bound in the vocabulary of
  `Masking.Complexity.LowerBound`.
* `Masking.minCost_outputsSimulatable_xorRefresh`: the bound `n - 1` is exact for circuits that
  have the weaker property `Masking.OutputsSimulatable`. The circuit `Masking.refreshMasks` has
  this cost. Thus a larger bound for SNI must use the internal probes.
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

/-- If each `nO - 1` output shares are simulatable from no input shares, then
`|V| ^ (nO - 1)` divides the size of the sample space.
The gadget implements a function `f` that takes each value at the output `l`. -/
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

/-- The same statement for an `(nO - 1)`-SNI gadget. -/
theorem IsSNI.card_pow_dvd [Nonempty V] (hsni : IsSNI G (nO - 1))
    (himp : Implements G encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) :
    Fintype.card V ^ (nO - 1) ∣ Fintype.card R :=
  hsni.outputsSimulatable.card_pow_dvd himp henc hin l hf

end Divisibility

/-! ### The number of random values of a circuit -/

namespace MaskedCircuit

variable {σ : Signature.{0}} [Fintype V] [DecidableEq V] [Inhabited V] [Nontrivial V]

/-- A circuit in which each `nO - 1` output shares are simulatable from no input shares has at
least `nO - 1` random values. The circuit implements a function `f` that takes each value at the
output `l`. -/
theorem le_randCount_of_outputsSimulatable (c : MaskedCircuit σ ι κ nI nO)
    (I : Interpretation σ V) {encIn : Encoding nI V} {encOut : Encoding nO V}
    {f : (ι → V) → κ → V} (hout : OutputsSimulatable (c.toGadget I) (nO - 1))
    (himp : Implements (c.toGadget I) encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) :
    nO - 1 ≤ c.randCount := by
  have h := hout.card_pow_dvd himp henc hin l hf
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.pow_dvd_pow_iff_le_right Fintype.one_lt_card).mp h

/-- **Randomness lower bound.** An `(nO - 1)`-SNI circuit with `nO` output shares has at least
`nO - 1` random values. The circuit implements a function `f` that takes each value at the
output `l`. -/
theorem le_randCount_of_isSNI (c : MaskedCircuit σ ι κ nI nO)
    (I : Interpretation σ V) {encIn : Encoding nI V} {encOut : Encoding nO V}
    {f : (ι → V) → κ → V} (hsni : IsSNI (c.toGadget I) (nO - 1))
    (himp : Implements (c.toGadget I) encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) :
    nO - 1 ≤ c.randCount :=
  c.le_randCount_of_outputsSimulatable I hsni.outputsSimulatable himp henc hin l hf

/-- **Refresh with masking in a finite commutative group.** A correct `(n - 1)`-SNI refresh of
`n` additive shares has at least `n - 1` random values, for each gate basis. -/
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

private theorem nontrivial_word {k : ℕ} (hk : 1 ≤ k) : Nontrivial (BitVec k) := by
  refine ⟨0, 1, fun h => ?_⟩
  have h := congrArg BitVec.toNat h
  have hp : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  simp [Nat.mod_eq_of_lt hp] at h

/-- The bound for Boolean masking, for each gate basis on `k`-bit words with `k ≥ 1`. The
hypothesis is weaker than SNI: each `n - 1` output shares are simulatable from no input
shares. -/
theorem MaskedCircuit.le_randCount_of_xorRefresh' {σ : Signature.{0}} {n k : ℕ} (hk : 1 ≤ k)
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
  c.le_randCount_of_xorRefresh' hk (wordInterp k) hsni.outputsSimulatable himp

/-! ### The bound in the vocabulary for lower bounds -/

/-- The SNI complexity of the refresh with `n` shares, for the number of random words, is at
least `n - 1`. The order is `n - 1`. -/
theorem le_sniComplexity_xorRefresh (n k : ℕ) (hk : 1 ≤ k) :
    ((n - 1 : ℕ) : ℕ∞) ≤
      sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding n k) (xorEncoding n k)
        (fun s => s) (n - 1) (fun c => c.randCount) :=
  le_minCost_iff.mpr fun c hc => by
    exact_mod_cast c.le_randCount_of_xorRefresh hk hc.2.2 hc.2.1

/-- The upper bound from the full refresh: `n * (n - 1) / 2` random words are sufficient. -/
theorem sniComplexity_xorRefresh_le (n k : ℕ) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding n k) (xorEncoding n k)
        (fun s => s) (n - 1) (fun c => c.randCount) ≤ ((n * (n - 1) / 2 : ℕ) : ℕ∞) :=
  sniComplexity_le (cost := fun c => c.randCount) (c := fullRefresh n k) _ _ _ _
    ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fullRefresh_buildOk n k),
      fullRefresh_implements n k, fullRefresh_isSNI n k⟩

/-- For two shares, the smallest number of random words of a 1-SNI refresh is 1. -/
theorem sniComplexity_xorRefresh_two (k : ℕ) (hk : 1 ≤ k) :
    sniComplexity (ι := Fin 1) (κ := Fin 1) (wordInterp k) (xorEncoding 2 k) (xorEncoding 2 k)
        (fun s => s) 1 (fun c => c.randCount) = 1 :=
  le_antisymm (sniComplexity_xorRefresh_le 2 k) (le_sniComplexity_xorRefresh 2 k hk)

/-- The output shares of `RefreshMasks` satisfy the hypothesis of the lower bound. -/
theorem refreshMasks_outputsSimulatable (n k : ℕ) :
    OutputsSimulatable ((refreshMasks n k).toGadget (wordInterp k)) (n - 1) :=
  fun O hO => refreshMasks_outputs_simulatable n k O hO

/-- **The bound is exact for the weaker property.** Replace SNI by the property that each
`n - 1` output shares are simulatable from no input shares. Then the smallest number of random
words of a refresh of `n` shares is `n - 1`. `RefreshMasks` has this number.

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
      exact_mod_cast c.le_randCount_of_xorRefresh' hk (wordInterp k) hc.2.2 hc.2.1

/-! ### Other gadgets

The general bound does not need the identity function. Thus it holds for an SNI multiplication
and for an SNI conversion also. -/

/-- An `(n - 1)`-SNI circuit for the bitwise AND of two Boolean sharings with `n` shares has at
least `n - 1` random words. The hypotheses hold for `Masking.iswMul n k`. -/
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

/-- An `(n - 1)`-SNI conversion from Boolean masking to arithmetic masking with `n` shares has at
least `n - 1` random words. The hypotheses hold for `Masking.goubinSNI k` with two shares and for
`Masking.bczB2A n k`. -/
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
