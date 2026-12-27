/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2A.Word

/-!
# A word-level conversion with 6 gates for `k = 2`

The conversion `Masking.RandomFreeB2A.wordB2A` has 20 gates for each word size. For `k = 2` a
smaller conversion exists. The exhaustive search in `MaskingTest/Explore/RandomFreeB2A` found it.
This file proves its correctness and its security.

Let `a` and `r` be the Boolean shares. The conversion computes

`d = 2 * a`, `t = a ⊕ 2 * r`, `u = t ∧ d`, `o = d ∨ a`, `A = u - o`

and the arithmetic shares are `A` and `r`. Modulo 4, `u = 2 * a_0 * (a_1 ⊕ r_0)`. The bit `a_1` is
the mask of `r_0`. This is the same idea as in the bit-level conversion. The proof is for `k = 2`
only.

The search found no solution with 5 gates or fewer. That result is an evaluation and not a
theorem.

## Main statements

* `Masking.RandomFreeB2A.wordB2ATwo_isRandomFree`: correctness and first-order probing security
  with no random word.
* `Masking.RandomFreeB2A.wordB2ATwo_size`: the circuit has 6 gates.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

open Cslib.Circuits

/-- The program of the conversion with 6 gates for words of 2 bits. -/
def wordB2ATwoBody : BuildM (wordSignature 2) (1 * 2 + 0) (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let d ← Word.shl a 1
  let e ← Word.shl r 1
  let t ← Word.xor a e
  let u ← Word.and t d
  let o ← Word.or d a
  let b ← Word.sub u o
  pure [[b, r]]

/-- The conversion with 6 gates for words of 2 bits. -/
def wordB2ATwo : MaskedCircuit (wordSignature 2) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 0 wordB2ATwoBody

/-- The program is well-formed. -/
theorem wordB2ATwo_buildOk : MaskedCircuit.buildOk 1 2 2 1 0 wordB2ATwoBody = true := by
  rfl

/-- The conversion for words of 2 bits has 6 gates. -/
theorem wordB2ATwo_size : wordB2ATwo.size = 6 := by
  rfl

/-- The functions that the wires compute, in the sequence of the identifiers. -/
def wordTwoFns : List (BitVec 2 → BitVec 2 → BitVec 2) :=
  [fun a _ => a,
   fun _ r => r,
   fun a _ => a <<< 1,
   fun _ r => r <<< 1,
   fun a r => a ^^^ r <<< 1,
   fun a r => (a ^^^ r <<< 1) &&& a <<< 1,
   fun a _ => a <<< 1 ||| a,
   fun a r => ((a ^^^ r <<< 1) &&& a <<< 1) - (a <<< 1 ||| a)]

/-- The run of the program: the wires of the output shares and the value of each wire. -/
theorem wordB2ATwo_run (x : Fin 1 → Fin 2 → BitVec 2) :
    ∃ t, wordB2ATwoBody.run' = ([[7, 1]], t) ∧
      Values t (wordInputs x) (wordTwoFns.map fun f => f (x 0 0) (x 0 1)) := by
  have h := wordB2A_init x
  obtain ⟨_, e₁, h⟩ := h.shl 2 0 1 rfl rfl
  obtain ⟨_, e₂, h⟩ := h.shl 3 1 1 rfl rfl
  obtain ⟨_, e₃, h⟩ := h.xor 4 0 3 rfl rfl rfl
  obtain ⟨_, e₄, h⟩ := h.and 5 4 2 rfl rfl rfl
  obtain ⟨_, e₅, h⟩ := h.or 6 2 0 rfl rfl rfl
  obtain ⟨t, e₆, h⟩ := h.sub 7 5 6 rfl rfl rfl
  refine ⟨t, ?_, h⟩
  have i₀ : shareId 2 0 0 = 0 := rfl
  have i₁ : shareId 2 0 1 = 1 := rfl
  simp only [BuildM.run', wordB2ATwoBody, BuildM.bind_apply, BuildM.pure_apply, i₀, i₁, e₁, e₂, e₃,
    e₄, e₅, e₆]

/-- The last wire is the first arithmetic share of Goubin's conversion. -/
theorem wordTwo_eq_goubinPhi : ∀ a r : BitVec 2,
    ((a ^^^ r <<< 1) &&& a <<< 1) - (a <<< 1 ||| a) = goubinPhi a r := by
  decide

/-- The output shares: `A = (a ⊕ r) - r` and `r`. -/
theorem wordB2ATwo_output (x : Fin 1 → Fin 2 → BitVec 2) (ρ : Fin 0 → BitVec 2) :
    (wordB2ATwo.toGadget (wordInterp 2)).output x ρ 0 = ![goubinPhi (x 0 0) (x 0 1), x 0 1] := by
  obtain rfl : ρ = Fin.elim0 := Subsingleton.elim _ _
  obtain ⟨t, e, h⟩ := wordB2ATwo_run x
  have out (j : Fin 2) {b : WireId} (hb : [7, 1][j.val]? = some b) :
      (wordB2ATwo.toGadget (wordInterp 2)).output x Fin.elim0 0 j =
        val (wordInterp 2) t (wordInputs x) b := by
    have o := output_build (o := 2) (l := 1) (wordInterp 2) wordB2ATwoBody x Fin.elim0 0 j
      (ys := [7, 1]) (by rw [e]; rfl) hb
    rw [e] at o
    exact o
  funext j
  match j with
  | 0 => exact (out 0 rfl).trans ((h.get 7 _ rfl).trans (wordTwo_eq_goubinPhi _ _))
  | 1 => exact (out 1 rfl).trans (h.get 1 _ rfl)

/-- Correctness of the conversion for words of 2 bits. -/
theorem wordB2ATwo_implements : Implements (wordB2ATwo.toGadget (wordInterp 2))
    (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) (fun s => s) := by
  intro x ρ i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [wordB2ATwo_output x ρ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, goubinPhi_add]

/-- For a fixed secret, the wire `t = a ⊕ 2 * r` is an injective function of the first share. -/
theorem wordTwo_injective : ∀ s : BitVec 2,
    Function.Injective fun a : BitVec 2 => a ^^^ (a ^^^ s) <<< 1 := by
  unfold Function.Injective
  decide

/-- The wire `u = t ∧ d` is a function of the wire `t`, because the two words `t` and `a` have the
same bit 0. -/
theorem wordTwo_and : ∀ a r : BitVec 2,
    (a ^^^ r <<< 1) &&& a <<< 1 = (a ^^^ r <<< 1) &&& (a ^^^ r <<< 1) <<< 1 := by
  decide

/-- Each function that a wire computes is safe. -/
theorem wordTwoFns_safe : ∀ f ∈ wordTwoFns, SafeWord f := by
  intro f hf
  simp only [wordTwoFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact safeWord_first fun a => a
  · exact safeWord_second fun r => r
  · exact safeWord_first (· <<< 1)
  · exact safeWord_second (· <<< 1)
  · exact safeWord_of_injective _ wordTwo_injective (fun t => t) fun _ _ => rfl
  · exact safeWord_of_injective _ wordTwo_injective (fun t => t &&& t <<< 1)
      fun s a => wordTwo_and a (a ^^^ s)
  · exact safeWord_first fun a => a <<< 1 ||| a
  · have e : (fun a r : BitVec 2 => ((a ^^^ r <<< 1) &&& a <<< 1) - (a <<< 1 ||| a)) = goubinPhi :=
      funext fun a => funext (wordTwo_eq_goubinPhi a)
    rw [e]
    exact safeWord_result

/-- The conversion for words of 2 bits is first-order probing secure. A probe reads a full
word. -/
theorem wordB2ATwo_isProbingSecure :
    IsProbingSecure (wordB2ATwo.toGadget (wordInterp 2)) (xorEncoding 2 2) 1 := by
  apply isProbingSecure_one_of_equiv _ _ wordSamples
  intro w s s'
  rcases wire_build_cases (o := 2) (l := 1) (wordInterp 2) wordB2ATwoBody w with h | ⟨i, hi, h⟩
  · have e (s : Fin 1 → BitVec 2) : (fun z => (wordB2ATwo.toGadget (wordInterp 2)).wire w
        (fun i => ((wordSamples s z).1 i).1) (wordSamples s z).2) = fun _ => default :=
      funext fun z => h _ _
    rw [e, e]
  · have hl : i < wordTwoFns.length := hi
    have e (s : Fin 1 → BitVec 2) : (fun z => (wordB2ATwo.toGadget (wordInterp 2)).wire w
        (fun i => ((wordSamples s z).1 i).1) (wordSamples s z).2) =
        fun a => wordTwoFns[i] a (a ^^^ s 0) := by
      funext a
      obtain ⟨t, et, ht⟩ := wordB2ATwo_run fun i => ((wordSamples s a).1 i).1
      have v := ht.get i (wordTwoFns[i] a (a ^^^ s 0))
        (by rw [List.getElem?_map, List.getElem?_eq_getElem hl]; rfl)
      have h' := h (fun i => ((wordSamples s a).1 i).1) (wordSamples s a).2
      rw [et] at h'
      exact h'.trans v
    rw [e, e]
    exact wordTwoFns_safe _ (List.getElem_mem hl) (s 0) (s' 0)

/-- **A word-level conversion with 6 gates and without randomness exists for `k = 2`.** -/
theorem wordB2ATwo_isRandomFree : IsRandomFreeB2A wordB2ATwo :=
  ⟨rfl, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ wordB2ATwo_buildOk, wordB2ATwo_implements,
    wordB2ATwo_isProbingSecure⟩

end Masking.RandomFreeB2A
