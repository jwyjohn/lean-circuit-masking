/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2A.Model
public import Masking.Explore.RandomFreeB2A.WordTrace

/-!
# A word-level conversion without randomness

This file gives a first-order probing-secure conversion from Boolean masking to arithmetic
masking modulo `2 ^ k` in the word model, for each `k`. A probe reads a full word.
The conversion uses no random word. It has 20 gates for each `k`.

## The construction

Let `a` and `r` be the two Boolean shares. The arithmetic shares are `A = (a ⊕ r) - r` and `r`.

1. Set bit 0 of the two shares to 0: `a' = a ∧ ¬1`, `r' = r ∧ ¬1`.
2. Do the steps of Goubin's conversion for `a'` and `r'` with the mask `γ = a <<< 1` in place of a
   random word, with one change. After the first subtraction, the conversion of Goubin has an XOR with
   its input, here `a'`. This circuit has an XOR with the original share `a` at that position. Thus
   the result has bit 0 of `a`. The result is `W = a - 2 * (a ∧ r')`. With `a'` in place of `a`,
   bit 0 of the result is 0.
3. Bit 0 needs the correction `-2 * (a_0 ∧ r_0)`. Compute `V = W - 2 * r_0`. Then select `V` if
   bit 0 of `a` is 1, and `W` if bit 0 of `a` is 0.

## The reason for the security

* For `0 < i < k`, bit `i` of the wire `γ ⊕ r'` is `r_i ⊕ a_(i-1)`, and bit `i` of the wire
  `a' ⊕ γ ⊕ r'` is `s_i ⊕ a_(i-1)`, where `s` is the secret. For `0 < k`, bit 0 of these two wires
  and of their difference is 0. The two words are uniform on the words with bit 0 equal to 0.
  This is the reason for step 1: without it, bit 0 of the second word is the secret bit `s_0`.
* The borrow into the position `i` uses the positions below `i` only. Thus the bit `a_i` masks
  bit `i` of the subtraction, of `W`, and of the result.
* The selector of step 3 is bit 0 of `V` and bit 0 of `W`. Thus each selected branch is a function
  of one safe word.

## Main statements

* `Masking.RandomFreeB2A.wordB2A_isRandomFree`: correctness and first-order probing security with
  no random word, for each `k`.
* `Masking.RandomFreeB2A.wordB2A_size`: the circuit has 20 gates for each `k`.
* `Masking.RandomFreeB2A.probingComplexity_randCount_eq_zero`: the smallest number of random words
  of a first-order probing-secure conversion is 0.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

open Cslib.Circuits

variable {k : ℕ}

/-! ### Cost -/

/-- The program is well-formed. -/
theorem wordB2A_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 0 (wordB2ABody k) = true := by
  rfl

/-- The cost is 20 gates for each word size. -/
theorem wordB2A_size (k : ℕ) : (wordB2A k).size = 20 := by
  rfl

/-- The conversion uses no random word. -/
theorem wordB2A_randCount (k : ℕ) : (wordB2A k).randCount = 0 := by
  rfl

/-- The cost measure `xorNonlinearCount` counts four AND gates, three subtractions, and one negation,
for a total of eight.

The measure counts operation symbols with `WordOp.IsXorAffine`. It does not examine the functions of
the wires. For example, the two AND gates of `clearLowM` have a constant argument, and thus they are
linear in the data. For `k = 1`, a subtraction is an XOR and a negation is the identity. -/
theorem wordB2A_xorNonlinearCount (k : ℕ) : (wordB2A k).xorNonlinearCount = 8 := by
  rfl

/-! ### Correctness -/

/-- The output shares: `A = (a ⊕ r) - r` and `r`. These are the output shares of Goubin's
conversion. -/
theorem wordB2A_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 0 → BitVec k) :
    ((wordB2A k).toGadget (wordInterp k)).output x ρ 0 = ![goubinPhi (x 0 0) (x 0 1), x 0 1] := by
  obtain rfl : ρ = Fin.elim0 := Subsingleton.elim _ _
  obtain ⟨t, e, h⟩ := wordB2A_run x
  have out (j : Fin 2) {b : WireId} (hb : [21, 1][j.val]? = some b) :
      ((wordB2A k).toGadget (wordInterp k)).output x Fin.elim0 0 j =
        val (wordInterp k) t (wordInputs x) b := by
    have o := output_build (o := 2) (l := 1) (wordInterp k) (wordB2ABody k) x Fin.elim0 0 j
      (ys := [21, 1]) (by rw [e]; rfl) hb
    rw [e] at o
    exact o
  funext j
  match j with
  | 0 => exact (out 0 rfl).trans (h.get 21 _ rfl)
  | 1 => exact (out 1 rfl).trans (h.get 1 _ rfl)

/-- Correctness of the word-level conversion. -/
theorem wordB2A_implements (k : ℕ) : Implements ((wordB2A k).toGadget (wordInterp k))
    (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x ρ i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [wordB2A_output k x ρ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, goubinPhi_add]

/-! ### Security -/

/-- Each function that a wire computes is safe. -/
theorem wordFns_safe (k : ℕ) : ∀ f ∈ wordFns k, SafeWord f := by
  intro f hf
  simp only [wordFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact safeWord_first fun a => a
  · exact safeWord_second fun r => r
  · exact safeWord_first fun _ => ~~~1#k
  · exact safeWord_first clearLow
  · exact safeWord_second clearLow
  · exact safeWord_first (· <<< 1)
  · exact safeWord_first fun a => clearLow a ^^^ a <<< 1
  · exact safeWord_first fun a => goubinPhi (clearLow a) (a <<< 1)
  · exact safeWord_first fun a => goubinPhi (clearLow a) (a <<< 1) ^^^ a
  · exact safeWord_masked
  · exact safeWord_unmasked
  · exact safeWord_phi
  · exact safeWord_wordW fun w => w
  · exact safeWord_first lowBit
  · exact safeWord_first fun a => -lowBit a
  · exact safeWord_second lowBit
  · exact safeWord_second fun r => lowBit r <<< 1
  · exact safeWord_wordV fun v => v
  · exact safeWord_selectV
  · exact safeWord_first fun a => ~~~(-lowBit a)
  · exact safeWord_selectW
  · exact safeWord_result

theorem xor_xor_cancel_left (a b : BitVec k) : a ^^^ (a ^^^ b) = b := by
  simp [← BitVec.xor_assoc]

/-- One sample space for the sharings of all secrets: the first share. -/
def wordSamples (s : Fin 1 → BitVec k) :
    BitVec k ≃ (((i : Fin 1) → (xorEncoding 2 k).Sharing (s i)) × (Fin 0 → BitVec k)) where
  toFun a := (fun i => ⟨![a, a ^^^ s i], (xorSum_two _).trans (xor_xor_cancel_left a (s i))⟩,
    Fin.elim0)
  invFun p := (p.1 0).1 0
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (Subsingleton.elim _ _)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h : (p.1 0).1 0 ^^^ (p.1 0).1 1 = s 0 := (xorSum_two _).symm.trans (p.1 0).2
    funext j
    match j with
    | 0 => rfl
    | 1 => exact (congrArg ((p.1 0).1 0 ^^^ ·) h.symm).trans (xor_xor_cancel_left _ _)

/-- First-order probing security from a trace. The wires of the program have the values of the
functions `fns`, and each of these functions is safe. The program has one input sharing with two
shares and no random word. -/
theorem isProbingSecure_of_values (body : BuildM (wordSignature k) (1 * 2 + 0) (List (List WireId)))
    (fns : List (BitVec k → BitVec k → BitVec k))
    (hv : ∀ x : Fin 1 → Fin 2 → BitVec k,
      Values body.run'.2 (wordInputs x) (fns.map fun f => f (x 0 0) (x 0 1)))
    (hs : ∀ f ∈ fns, SafeWord f) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 0 body).toGadget (wordInterp k))
      (xorEncoding 2 k) 1 := by
  apply isProbingSecure_one_of_equiv _ _ wordSamples
  intro w s s'
  rcases wire_build_cases (o := 2) (l := 1) (wordInterp k) body w with h | ⟨i, hi, h⟩
  · have e (s : Fin 1 → BitVec k) :
        (fun z => ((MaskedCircuit.build 1 2 2 1 0 body).toGadget (wordInterp k)).wire w
          (fun i => ((wordSamples s z).1 i).1) (wordSamples s z).2) = fun _ => default :=
      funext fun z => h _ _
    rw [e, e]
  · have hl : i < fns.length := by
      have := (hv fun _ _ => 0).len
      rw [List.length_map] at this
      exact this ▸ hi
    have e (s : Fin 1 → BitVec k) :
        (fun z => ((MaskedCircuit.build 1 2 2 1 0 body).toGadget (wordInterp k)).wire w
          (fun i => ((wordSamples s z).1 i).1) (wordSamples s z).2) =
        fun a => fns[i] a (a ^^^ s 0) := by
      funext a
      have v := (hv fun i => ((wordSamples s a).1 i).1).get i
        (fns[i] a (a ^^^ s 0)) (by rw [List.getElem?_map, List.getElem?_eq_getElem hl]; rfl)
      exact (h _ _).trans v
    rw [e, e]
    exact hs _ (List.getElem_mem hl) (s 0) (s' 0)

/-- **Security of the word-level conversion.** The conversion is first-order probing secure for
each word size. A probe reads a full word. -/
theorem wordB2A_isProbingSecure (k : ℕ) :
    IsProbingSecure ((wordB2A k).toGadget (wordInterp k)) (xorEncoding 2 k) 1 :=
  isProbingSecure_of_values _ _ wordB2A_values (wordFns_safe k)

/-- **A word-level conversion without randomness exists for each `k`.** -/
theorem wordB2A_isRandomFree (k : ℕ) : IsRandomFreeB2A (wordB2A k) :=
  ⟨rfl, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (wordB2A_buildOk k), wordB2A_implements k,
    wordB2A_isProbingSecure k⟩

/-- The smallest number of random words of a first-order probing-secure conversion from Boolean
masking to arithmetic masking with two shares is 0, for each word size. -/
theorem probingComplexity_randCount_eq_zero (k : ℕ) :
    probingComplexity (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) 1
      (fun c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 => c.randCount) = 0 :=
  le_antisymm (minCost_le (wordB2A_isRandomFree k).2) bot_le

end Masking.RandomFreeB2A
