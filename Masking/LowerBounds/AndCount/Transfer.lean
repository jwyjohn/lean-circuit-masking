/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.AndCount.Synthesis

/-!
# AND gates of a Boolean-masked circuit

A bit-level masked circuit implements a function `F` with Boolean masking when
`Masking.Implements` holds for the encoding `Masking.boolEncoding`: each input bit and each output
bit is the XOR of its shares.

This file proves that, for a positive number of input shares, such a circuit has at least as many
AND gates as the best circuit without masking for `F`.

## Main statements

The numbers of input shares and output shares are `nI` and `nO`.

* `Masking.exists_circuit_specialize`: set each share to an input bit or to zero, set the random
  bits to zero, and combine the shares of the selected outputs `o j` with XOR gates. The result is
  a circuit without masking. It has the same number of AND gates.
* `Masking.exists_circuit_of_implements`: for `nI > 0`, a Boolean-masked circuit for `F` gives a
  circuit without masking for the function `fun z j => F (fun i => z (e i)) (o j)` with the same
  number of AND gates. The maps `e` and `o` select the input bits and the output bits.
* `Masking.multiplicativeComplexity_le_andCount`: for `nI > 0`, the number of AND gates of a
  Boolean-masked circuit for `F` is at least the multiplicative complexity of `F`. The proof uses
  the identity maps for `e` and `o`.
* `Masking.minCost_andCount_implements`: for `nI > 0` and `nO > 0`, the smallest number of AND gates
  of a correct circuit is exactly the multiplicative complexity. Thus the bound is the best possible
  bound for the class of all correct circuits.

## Notes

The bound uses correctness only. It uses no security property and no property of the randomness.
The number of input shares must not be zero: a sharing with zero shares has the secret zero only.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {ι κ : Type*} {n m nI nO : ℕ}

/-! ### The decoding of a Boolean sharing -/

/-- If all shares but share `i` are zero, then the secret is share `i`. -/
theorem boolEncoding_decode_single (i : Fin n) (b : Bool) :
    (boolEncoding n).decode (fun j => if j = i then b else false) = b := by
  have zeros (n : ℕ) : (List.ofFn fun _ : Fin n => false).foldr Bool.xor false = false := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.ofFn_succ, List.foldr_cons, ih]; rfl
  change (List.ofFn fun j => if j = i then b else false).foldr Bool.xor false = b
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons]
    cases i using Fin.cases with
    | zero => simp only [Fin.succ_ne_zero, ↓reduceIte, zeros, Bool.xor_false]
    | succ i => simpa [(Fin.succ_ne_zero i).symm] using ih i

/-! ### From a masked circuit to a circuit without masking -/

/-- **Specialisation.** Set share `l` of input `i` to an input bit or to zero, as `s i l` says.
Set all random bits to zero. Combine the shares of the outputs `o j` with XOR gates. The result is a
circuit without masking that has the same number of AND gates. Its output `j` is the decoded output
`o j` of the masked circuit. The map `o` can repeat or omit outputs. -/
theorem exists_circuit_specialize (c : MaskedCircuit boolSignature ι κ nI nO)
    (s : ι → Fin nI → Option (Fin n)) (o : Fin m → κ) :
    ∃ C : Circuit boolSignature n m, andGates C.program = c.andCount ∧
      ∀ z j, C.eval boolInterp z j = (boolEncoding nO).decode
        ((c.toGadget boolInterp).output (fun i l => (s i l).elim false z) (fun _ => false)
          (o j)) := by
  have h₀ := (HasAndProgram.inputs n).const false
  -- The value of a circuit input after the specialisation.
  let feed (a : Fin c.inputCount) (z : Fin n → Bool) : Bool :=
    c.inputVec (fun i l => (s i l).elim false z) (fun _ => false) a
  have hfeed (a : Fin c.inputCount) : feed a ∈ insert (fun _ => false) (inputs n) := by
    unfold feed MaskedCircuit.inputVec
    cases c.src a with
    | inr q => exact Set.mem_insert _ _
    | inl p =>
      dsimp only
      cases s p.1 p.2 with
      | none => exact Set.mem_insert _ _
      | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
  have h₁ := h₀.substitute c.program feed hfeed
  let F (j : Fin m) : List ((Fin n → Bool) → Bool) := List.ofFn fun l => fun z =>
    (c.toGadget boolInterp).output (fun i l => (s i l).elim false z) (fun _ => false) (o j) l
  have h₂ := h₁.xorFamily F fun j f hf => by
    obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).mp hf
    cases hw : c.out (o j) l with
    | none =>
      refine Set.mem_union_left _ (Set.mem_insert_iff.mpr (.inl ?_))
      funext z
      simp [hw]
    | some w =>
      refine Set.mem_union_right _ ⟨w, ?_⟩
      funext z
      simp [hw, feed]
  rw [Nat.zero_add] at h₂
  obtain ⟨C, hC, h⟩ := h₂.exists_circuit
    (fun z j => (boolEncoding nO).decode ((c.toGadget boolInterp).output
      (fun i l => (s i l).elim false z) (fun _ => false) (o j)))
    fun j => Set.mem_union_right _ ⟨j, by
      funext z
      simp only [F, List.map_ofFn]
      rfl⟩
  exact ⟨C, hC, fun z j => congrFun (h z) j⟩

/-- **Transfer.** Let a masked circuit implement `F` with Boolean masking and a positive number of
input shares. Then a circuit without masking with the same number of AND gates computes the function
`fun z j => F (fun i => z (e i)) (o j)`.

The maps `e` and `o` select the bits: input bit `i` of `F` is circuit input `e i`, and circuit
output `j` is output bit `o j` of `F`. The maps can repeat or omit indices. Thus the function can be
different from `F`. With bijections `e` and `o` it is `F` in a different layout. -/
theorem exists_circuit_of_implements (c : MaskedCircuit boolSignature ι κ nI nO) (hI : 0 < nI)
    {F : (ι → Bool) → κ → Bool}
    (h : Implements (c.toGadget boolInterp) (boolEncoding nI) (boolEncoding nO) F)
    (e : ι → Fin n) (o : Fin m → κ) :
    ∃ C : Circuit boolSignature n m, andGates C.program = c.andCount ∧
      C.Computes boolInterp fun z j => F (fun i => z (e i)) (o j) := by
  obtain ⟨C, hC, hv⟩ := exists_circuit_specialize c
    (fun i l => if l = ⟨0, hI⟩ then some (e i) else none) o
  refine ⟨C, hC, fun z => funext fun j => ?_⟩
  rw [hv, h]
  congr 1
  funext i
  refine Eq.trans ?_ (boolEncoding_decode_single ⟨0, hI⟩ (z (e i)))
  congr 1
  funext l
  split <;> rfl

/-- **The number of AND gates of a Boolean-masked circuit is at least the multiplicative complexity
of the function**, for a positive number of input shares. -/
theorem multiplicativeComplexity_le_andCount (c : MaskedCircuit boolSignature (Fin n) (Fin m) nI nO)
    (hI : 0 < nI) {F : (Fin n → Bool) → Fin m → Bool}
    (h : Implements (c.toGadget boolInterp) (boolEncoding nI) (boolEncoding nO) F) :
    multiplicativeComplexity F ≤ c.andCount := by
  obtain ⟨C, hC, hF⟩ := exists_circuit_of_implements c hI h id id
  exact hC ▸ multiplicativeComplexity_le hF

/-- The same bound in the vocabulary of `Masking.probingComplexity`: the smallest number of AND
gates of a `t`-probing secure circuit is at least the multiplicative complexity. The security
property is not necessary for the proof.

The inequality does not give a secure circuit. If no correct and `t`-probing secure circuit exists,
then the right side is `⊤`. This occurs for a function `F` that is not constant, for `nO > 0` and
`t ≥ min nI nO`: the probes can observe all shares of an output bit or of an input bit. -/
theorem multiplicativeComplexity_le_probingComplexity (hI : 0 < nI)
    (F : (Fin n → Bool) → Fin m → Bool) (t : ℕ) :
    multiplicativeComplexity F ≤ probingComplexity boolInterp (boolEncoding nI) (boolEncoding nO)
      F t (fun c : MaskedCircuit boolSignature (Fin n) (Fin m) nI nO => c.andCount) :=
  le_minCost_iff.mpr fun c hc => multiplicativeComplexity_le_andCount c hI hc.2.1

/-! ### From a circuit without masking to a masked circuit -/

/-- **The opposite direction, without security.** Each input bit of `C` is the XOR of a list of
input shares. Each output share is an output of `C` or zero. The result is a masked circuit
without random bits that has the same number of AND gates. -/
theorem exists_maskedCircuit [Fintype ι] (C : Circuit boolSignature n m)
    (feed : Fin n → List (ι × Fin nI)) (outs : κ → Fin nO → Option (Fin m)) :
    ∃ c : MaskedCircuit boolSignature ι κ nI nO, c.WellFormed ∧ c.Complete ∧ c.randCount = 0 ∧
      c.andCount = andGates C.program ∧
      ∀ x r k j, (c.toGadget boolInterp).output x r k j = (outs k j).elim false
        (C.eval boolInterp fun i => ((feed i).map fun p => x p.1 p.2).foldr Bool.xor false) := by
  classical
  let e := Fintype.equivFin (ι × Fin nI)
  have h := (((HasAndProgram.inputs (Fintype.card (ι × Fin nI))).const false).xorFamily
    (fun i => (feed i).map fun p z => z (e p)) fun i f hf => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
      exact Set.mem_insert_of_mem _ ⟨e p, rfl⟩).substitute C.program _
    fun i => Set.mem_union_right _ ⟨i, rfl⟩
  obtain ⟨g, p, hp, hS⟩ := h
  have ho (k : κ) (j : Fin nO) : ∃ w, ∀ z, p.trace boolInterp z w =
      (outs k j).elim false (C.eval boolInterp fun i =>
        ((feed i).map fun q => z (e q)).foldr Bool.xor false) := by
    cases outs k j with
    | none =>
      exact mem_available.mp (hS (Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_insert _ _))))
    | some b =>
      obtain ⟨w, hw⟩ := mem_available.mp (hS (Set.mem_union_right _ ⟨C.outputs b, rfl⟩))
      refine ⟨w, fun z => (hw z).trans ?_⟩
      simp only [List.map_map]
      rfl
  choose w hw using ho
  let c : MaskedCircuit boolSignature ι κ nI nO :=
    { inputCount := Fintype.card (ι × Fin nI)
      randCount := 0
      size := g
      program := p
      src := fun a => .inl (e.symm a)
      out := fun k j => some (w k j) }
  refine ⟨c, fun _ _ => rfl, ?_, rfl, hp.trans (Nat.zero_add _), fun x r k j => ?_⟩
  · rintro (q | q)
    · exact ⟨e q, congrArg Sum.inl (e.symm_apply_apply q)⟩
    · exact q.elim0
  · refine (hw k j _).trans ?_
    have hv (q : ι × Fin nI) : c.inputVec x r (e q) = x q.1 q.2 := by
      change x (e.symm (e q)).1 (e.symm (e q)).2 = _
      rw [e.symm_apply_apply]
    simp only [hv]

/-- A circuit without masking for `F` gives a masked circuit for `F` with the same number of AND
gates, for each number of input shares and each positive number of output shares. The construction
recombines the input shares. The theorem establishes functional correctness. -/
theorem exists_implements_of_computes [Fintype ι] (hO : 0 < nO) {F : (ι → Bool) → κ → Bool}
    (e : ι ≃ Fin n) (o : κ ≃ Fin m) {C : Circuit boolSignature n m}
    (h : C.Computes boolInterp fun z j => F (fun i => z (e i)) (o.symm j)) :
    ∃ c : MaskedCircuit boolSignature ι κ nI nO, c.WellFormed ∧ c.Complete ∧
      c.andCount = andGates C.program ∧
      Implements (c.toGadget boolInterp) (boolEncoding nI) (boolEncoding nO) F := by
  obtain ⟨c, hw, hc, _, ha, ho⟩ := exists_maskedCircuit (nI := nI) (nO := nO) C
    (fun i => List.ofFn fun l => (e.symm i, l))
    (fun k j => if j = ⟨0, hO⟩ then some (o k) else none)
  refine ⟨c, hw, hc, ha, fun x r k => ?_⟩
  refine Eq.trans ?_ (boolEncoding_decode_single ⟨0, hO⟩ _)
  congr 1
  funext j
  rw [ho]
  split
  · rw [Option.elim_some, h]
    simp only [List.map_ofFn, Equiv.symm_apply_apply]
    rfl
  · rfl

/-- **The bound is the best bound from correctness.** For Boolean masking with positive numbers of
input shares and output shares, the smallest number of AND gates of a correct masked circuit for `F`
is the multiplicative complexity of `F`. A stronger bound requires an additional hypothesis, such as
probing security. -/
theorem minCost_andCount_implements (hI : 0 < nI) (hO : 0 < nO)
    (F : (Fin n → Bool) → Fin m → Bool) :
    minCost (fun c : MaskedCircuit boolSignature (Fin n) (Fin m) nI nO =>
      c.WellFormed ∧ Implements (c.toGadget boolInterp) (boolEncoding nI) (boolEncoding nO) F)
      (fun c => c.andCount) = multiplicativeComplexity F := by
  apply le_antisymm
  · refine le_multiplicativeComplexity_iff.mpr fun C hC => ?_
    obtain ⟨c, hw, _, ha, hc⟩ := exists_implements_of_computes (nI := nI) hO
      (Equiv.refl (Fin n)) (Equiv.refl (Fin m)) hC
    rw [← ha]
    exact minCost_le (cost := fun c : MaskedCircuit boolSignature (Fin n) (Fin m) nI nO =>
      c.andCount) ⟨hw, hc⟩
  · exact le_minCost_iff.mpr fun c hc => multiplicativeComplexity_le_andCount c hI hc.2

end Masking
