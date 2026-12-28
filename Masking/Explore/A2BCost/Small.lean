/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Model
import Masking.Circuit.Execution

/-!
# Small first-order A2B circuits for two-bit words

The kernel checks two witnesses found by the search. One random word suffices for four
gates (`a2bTwoBit`). Six gates suffice without randomness (`a2bTwoBitNoRand`).
Goubin's A2B has 15 gates at width two.

`a2bGateComplexity_two_le` proves an upper bound. The exclusion through three gates uses
the evaluation with five random words and a reduction on paper in the B3 report.
The four-gate text fails correctness at every width of at least three bits.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Four gates and one random word -/

/-- A first-order secure A2B for `k = 2` with four gates and one random word `ρ`:
`g₀ = A ⊕ ρ`, `g₁ = A + ρ`, `g₂ = r ⊕ g₀`, `g₃ = g₂ - A`. The output shares are `g₃` and `g₁`.
The wire identifiers are those of `Masking.UniformA2B`: `0` is `A`, `1` is `r`, `2` is `ρ`. -/
def a2bTwoBit : UniformA2B where
  randCount := 1
  gates := [(.xor, [0, 2]), (.add, [0, 2]), (.xor, [1, 3]), (.sub, [5, 0])]
  out := (6, 4)

/-- The program of `a2bTwoBit` passes the check of the builder. -/
theorem a2bTwoBit_buildOk :
    MaskedCircuit.buildOk 1 2 2 1 a2bTwoBit.randCount (a2bTwoBit.body 2) = true := by
  decide

/-- The circuit `a2bTwoBit` for `k = 2` has four gates. -/
theorem a2bTwoBit_size : (a2bTwoBit.circuit 2).size = 4 := by
  decide

/-- The circuit `a2bTwoBit` converts arithmetic shares of two-bit words to Boolean shares. -/
theorem a2bTwoBit_implements :
    Implements ((a2bTwoBit.circuit 2).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2))
      (xorEncoding 2 2) (fun s => s) := by
  decide

/-- The circuit `a2bTwoBit` for `k = 2` is first-order probing secure. -/
theorem a2bTwoBit_isProbingSecure :
    IsProbingSecure ((a2bTwoBit.circuit 2).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) 1 :=
  isProbingSecure_one_of_wire _ _ (by decide)

/-- The circuit `a2bTwoBit` is a first-order secure A2B for `k = 2`. -/
theorem isSecureA2B_a2bTwoBit : IsSecureA2B (a2bTwoBit.circuit 2) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ a2bTwoBit_buildOk, a2bTwoBit_implements,
    a2bTwoBit_isProbingSecure⟩

/-- For `k = 2` a first-order secure A2B with four gates exists. -/
theorem a2bGateComplexity_two_le : a2bGateComplexity 2 ≤ 4 :=
  (a2bGateComplexity_le_iff 2 4).mpr ⟨_, isSecureA2B_a2bTwoBit, a2bTwoBit_size.le⟩

/-- At width two the linear part of addition by `A` is an involution.
It fixes the low bit and adds the product of the two low bits to the high bit. -/
theorem a2bTwoBit_linearPart (A x : BitVec 2) :
    let L := fun y => (A + y) ^^^ A
    IsXorLinear L ∧ (L x).getLsbD 0 = x.getLsbD 0 ∧
      (L x).getLsbD 1 = (x.getLsbD 1 ^^ (A.getLsbD 0 && x.getLsbD 0)) ∧ L (L x) = x := by
  revert A x
  decide +kernel

/-- The A2B analogue of Goubin's affine function is XOR-affine for every first
share exactly at widths zero, one and two. -/
theorem isXorAffine_add_xor_iff (k : ℕ) :
    (∀ A : BitVec k, IsXorAffine (fun r => (A + r) ^^^ r)) ↔ k ≤ 2 := by
  constructor
  · intro h
    by_contra hk
    apply not_isXorAffine_add_one (by omega : 3 ≤ k)
    simpa [BitVec.xor_assoc, add_comm] using (h 1).xor isXorLinear_id.isXorAffine
  · intro hk A
    simpa [add_comm] using (isXorAffine_add_const_of_le_two hk A).xor isXorLinear_id.isXorAffine

private theorem twoBit_outputs (k : ℕ) :
    ((a2bTwoBit.circuit k).toGadget (wordInterp k)).output (fun _ => ![1, 1]) (fun _ => 0) 0 =
      ![-1, 1] := by
  let s := (freshRands 2 1 (BuildState.empty (wordSignature k) (1 * 2 + 1))).2
  let x : Fin 1 → Fin 2 → BitVec k := fun _ => ![1, 1]
  let ρ : Fin 1 → BitVec k := fun _ => 0
  let z := Word.inputs x ρ
  have a : Word.valAt s z 0 = 1 := Word.valAt_share s x ρ 0 0
  have b : Word.valAt s z 1 = 1 := Word.valAt_share s x ρ 0 1
  have r : Word.valAt s z 2 = 0 := Word.valAt_rand s x ρ 0
  have sz : s.size = 0 := rfl
  obtain ⟨u, eu, hu, vu⟩ := Word.run_xor s (a := 0) (b := 2) (by rw [sz]; decide) (by rw [sz]; decide)
  obtain ⟨v, ev, hv, vv⟩ := Word.run_add u (a := 0) (b := 2)
    (hu.valid (by rw [sz]; decide)) (hu.valid (by rw [sz]; decide))
  obtain ⟨w, ew, hw, vw⟩ := Word.run_xor v (a := 1) ((hu.trans hv).valid (by rw [sz]; decide))
    (hv.valid hu.last)
  obtain ⟨t, et, ht, vt⟩ := Word.run_sub w hw.last (b := 0)
    (((hu.trans hv).trans hw).valid (by rw [sz]; decide))
  have e : (a2bTwoBit.body k).run' = ([[3 + w.size, 3 + u.size]], t) := by
    simp only [hu.size, hv.size, hw.size, sz, Nat.reduceAdd] at eu ev ew et ⊢
    have ht' : (Word.sub 5 0 (Word.xor 1 3 (Word.add 0 2 (Word.xor 0 2 s).2).2).2).2 = t := by
      simp only [eu, ev, ew, et]
    rw [← ht']
    rfl
  apply List.ofFn_injective
  refine (Word.output_list (o := 2) e rfl x ρ 0).trans ?_
  change [Word.valAt t z (3 + w.size), Word.valAt t z (3 + u.size)] = [-1, 1]
  rw [vt, vw, (hu.trans hv).old _ 1 (by rw [sz]; decide), b, hv.old _ _ hu.last, vu, a, r,
    ((hu.trans hv).trans hw).old _ 0 (by rw [sz]; decide), a,
    (hw.trans ht).old _ _ hv.last, vv, hu.old _ 0 (by rw [sz]; decide),
    hu.old _ 2 (by rw [sz]; decide), a, r]
  simp

/-- With both shares equal to one and the random word zero, the low three bits
of the output XOR give six and the input sum gives two. -/
theorem a2bTwoBit_not_implements {k : ℕ} (hk : 3 ≤ k) :
    ¬ Implements ((a2bTwoBit.circuit k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s) := by
  intro h
  have e := h (fun _ => ![1, 1]) (fun _ => 0) 0
  rw [twoBit_outputs] at e
  simp only [xorEncoding, xorSum_two, addEncoding, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e
  have he := congrArg (BitVec.setWidth 3) e
  have h1 : (1 : BitVec k).setWidth 3 = 1 := BitVec.setWidth_ofNat_of_le hk 1
  have hn : (-1 : BitVec k).setWidth 3 = -1 := by
    apply add_right_cancel (b := (1 : BitVec 3))
    rw [← h1, ← BitVec.setWidth_add _ _ hk, neg_add_cancel, h1, neg_add_cancel]
    exact BitVec.setWidth_ofNat_of_le hk 0
  rw [BitVec.setWidth_xor, BitVec.setWidth_add _ _ hk, hn, h1] at he
  exact absurd he (by decide)

/-- The four-gate text fails the conversion specification for every `k ≥ 3`. -/
theorem not_isSecureA2B_a2bTwoBit {k : ℕ} (hk : 3 ≤ k) : ¬ IsSecureA2B (a2bTwoBit.circuit k) :=
  fun h => a2bTwoBit_not_implements hk h.2.1

/-- The program text of `a2bTwoBit` does not give a correct A2B for `k = 3`. A counterexample is
`A = 1`, `r = 1`, `ρ = 0`: the outputs are `7` and `1`, and `7 ⊕ 1 = 6 ≠ 2`. -/
theorem a2bTwoBit_not_implements_three :
    ¬ Implements ((a2bTwoBit.circuit 3).toGadget (wordInterp 3)) (addEncoding 2 (BitVec 3))
      (xorEncoding 2 3) (fun s => s) :=
  a2bTwoBit_not_implements le_rfl

/-- The program text of `a2bTwoBit` is not a secure A2B for `k = 3`. -/
theorem not_isSecureA2B_a2bTwoBit_three : ¬ IsSecureA2B (a2bTwoBit.circuit 3) :=
  fun h => a2bTwoBit_not_implements_three h.2.1

/-! ### Six gates without random words -/

/-- A two-bit conversion with six gates. It retains the second share and uses no coins. -/
def a2bTwoBitNoRand : UniformA2B where
  randCount := 0
  gates := [(.shl 1, [0]), (.or, [0, 2]), (.shl 1, [1]), (.xor, [0, 4]), (.and, [2, 5]),
    (.sub, [6, 3])]
  out := (7, 1)

/-- The six instructions pass the builder check. -/
theorem a2bTwoBitNoRand_buildOk :
    MaskedCircuit.buildOk 1 2 2 1 0 (a2bTwoBitNoRand.body 2) = true := by
  decide +kernel

/-- The deterministic conversion has six gates. -/
theorem a2bTwoBitNoRand_size : (a2bTwoBitNoRand.circuit 2).size = 6 :=
  a2bTwoBitNoRand.size_circuit_eq 2 a2bTwoBitNoRand_buildOk

/-- The six-gate circuit is correct and first-order probing secure at width two. -/
theorem isSecureA2B_a2bTwoBitNoRand : IsSecureA2B (a2bTwoBitNoRand.circuit 2) := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ a2bTwoBitNoRand_buildOk,
    ?_, isProbingSecure_one_of_wire _ _ ?_⟩
  · decide +kernel
  · decide +kernel

end Masking
