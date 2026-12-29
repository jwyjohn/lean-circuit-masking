/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.TwoShare
public import Masking.Explore.PINIConv.LogA2B
public import Masking.Gadgets.Goubin

/-!
# Two-share 1-PINI B2A with mask `r <<< 1`

A 1-SNI conversion with two shares needs a uniform word of `k` bits
(`Masking.MixedPINI.two_pow_dvd_card_of_isSNI_b2a`). For 1-PINI the output share `j` can depend
on the input share `j`. Thus the lowest bit of the mask is not necessary: the lowest bit of the
second Boolean share can stay in the second arithmetic share.

The circuit `Masking.PINIConv.evenB2A k` has 22 gates and one random word `r`. The first gate is
`γ = r <<< 1`. At positive width the gates depend on exactly `k - 1` random bits.
The first gate records all these bits. Input wire 2 exposes the entire
word to a probe. The outputs are
`(a ^^^ b) - (b ^^^ γ)` and `b ^^^ γ`. These are the outputs of `Masking.goubinB2AOneRand` with the
even mask `γ`.

The tape contains one full word. The list `evenB2AFns` and the theorem `evenB2A_values`
identify the random input and the gates. At positive width the highest random bit has
no effect on gate values. The indexed statement is `evenB2A_except_input` in
`Contracts.lean`. This project derived the shifted circuit from Goubin's method.
The project did not compare the full wire list with published implementations.

The evaluations of `goubinB2AOneRand` with an even mask at widths 2 and 3 fail 1-PINI.
At positive width the wire `(a ^^^ γ) ^^^ b` has the lowest bit of the secret.
The circuit here computes the term for the lowest bit of `b` separately.

## Main statements

* `evenB2A_implements`: correctness.
* `evenB2A_isPINI_one`, `evenB2A_isPINI`: 1-PINI, and PINI for each order.
* `evenB2A_not_isSNI`: not 1-SNI for `1 ≤ k`.
* `evenB2A_size`, `evenB2A_randCount`: 22 gates and 1 random word.
* `evenB2A_valAt_of_shl`: for equal shifts each wire either returns both raw inputs
  on the respective runs or has the same value in both runs.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits
open Word (valAt inputs)

variable {k : ℕ}

/-- Normal form for the XOR of words: shifts go inside, equal words cancel. -/
local macro "xor_norm" : tactic => `(tactic|
  simp only [low, BitVec.shiftLeft_xor_distrib, BitVec.xor_assoc, BitVec.xor_comm,
    Masking.PINIConv.xor_left_comm, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor,
    Masking.PINIConv.xor_cancel_left])

/-! ### The program -/

/-- The program of the conversion. The inputs are the Boolean shares `a`, `b`. The mask is
`γ = r <<< 1`. The outputs are `(a ^^^ b) - (b ^^^ γ)` and `b ^^^ γ`. -/
def evenB2ABody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 0 1
  let r ← freshRand (randId 1 2 0)
  let g ← Word.shl r 1
  let a' ← Word.xor a g
  let B ← Word.xor b g
  let t ← Word.shr b 1
  let bt ← Word.shl t 1
  let v ← Word.xor a' bt
  let w ← Word.sub v bt
  let s1 ← Word.xor w a'
  let d ← Word.sub a g
  let b1 ← Word.shl b 1
  let bt1 ← Word.shl bt 1
  let e2 ← Word.xor b1 bt1
  let f ← Word.sub d e2
  let t ← Word.shr a 1
  let ah ← Word.shl t 1
  let a0 ← Word.xor a ah
  let ma ← Word.neg a0
  let fm ← Word.and f ma
  let nma ← Word.not ma
  let dm ← Word.and d nma
  let u ← Word.xor fm dm
  let A ← Word.xor s1 u
  pure [[A, B]]

/-- **The two-share B2A with an even mask.** -/
def evenB2A (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 1 (evenB2ABody k)

/-- The program obeys the conditions of the builder. -/
theorem evenB2A_buildOk (k : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (evenB2ABody k) = true := by
  rfl

/-- **The exact number of gates**: 22 for each word size. -/
theorem evenB2A_size (k : ℕ) : (evenB2A k).size = 22 := by
  rfl

/-- **The exact number of random words**: 1. -/
theorem evenB2A_randCount (k : ℕ) : (evenB2A k).randCount = 1 := by
  rfl

/-! ### The functions of the wires -/

/-- The wire `v = (a ^^^ γ) ^^^ b̃`, where `b̃ = (b >>> 1) <<< 1` is `b` without its lowest
bit. -/
def evV (a b r : BitVec k) : BitVec k := (a ^^^ r <<< 1) ^^^ (b >>> 1) <<< 1

/-- The wire `w = v - b̃`. -/
def evW (a b r : BitVec k) : BitVec k := evV a b r - (b >>> 1) <<< 1

/-- The wire `s₁ = w ^^^ (a ^^^ γ)`. -/
def evS (a b r : BitVec k) : BitVec k := evW a b r ^^^ (a ^^^ r <<< 1)

/-- The wire `e₂`: two times the lowest bit of `b`. -/
def evE (b : BitVec k) : BitVec k := b <<< 1 ^^^ ((b >>> 1) <<< 1) <<< 1

/-- The wire `f = (a - γ) - e₂`. -/
def evF (a b r : BitVec k) : BitVec k := (a - r <<< 1) - evE b

/-- The wire `u`: the word `f` if the lowest bit of `a` is one, and `a - γ` otherwise. -/
def evU (a b r : BitVec k) : BitVec k :=
  (evF a b r &&& -low a) ^^^ ((a - r <<< 1) &&& ~~~(-low a))

/-- The first output wire `A = s₁ ^^^ u`. -/
def evA (a b r : BitVec k) : BitVec k := evS a b r ^^^ evU a b r

/-- The functions of all wires, in the sequence of the wire identifiers. -/
def evenB2AFns (k : ℕ) : List (Ternary k) :=
  [fun a _ _ => a, fun _ b _ => b, fun _ _ r => r, fun _ _ r => r <<< 1,
   fun a _ r => a ^^^ r <<< 1, fun _ b r => b ^^^ r <<< 1, fun _ b _ => b >>> 1,
   fun _ b _ => (b >>> 1) <<< 1, evV, evW, evS, fun a _ r => a - r <<< 1,
   fun _ b _ => b <<< 1, fun _ b _ => ((b >>> 1) <<< 1) <<< 1, fun _ b _ => evE b, evF,
   fun a _ _ => a >>> 1, fun a _ _ => (a >>> 1) <<< 1, fun a _ _ => low a,
   fun a _ _ => -low a, fun a b r => evF a b r &&& -low a, fun a _ _ => ~~~(-low a),
   fun a _ r => (a - r <<< 1) &&& ~~~(-low a), evU, evA]

/-- The state of the builder after the program: one step for each gate. -/
def evenB2AState (k : ℕ) : Word.State k 3 :=
  let s : Word.State k 3 := (freshRand 2 (BuildState.empty _ 3)).2
  let s := (emitL (σ := wordSignature k) (.shl 1) [2] s).2
  let s := (emitL (σ := wordSignature k) .xor [0, 3] s).2
  let s := (emitL (σ := wordSignature k) .xor [1, 3] s).2
  let s := (emitL (σ := wordSignature k) (.shr 1) [1] s).2
  let s := (emitL (σ := wordSignature k) (.shl 1) [6] s).2
  let s := (emitL (σ := wordSignature k) .xor [4, 7] s).2
  let s := (emitL (σ := wordSignature k) .sub [8, 7] s).2
  let s := (emitL (σ := wordSignature k) .xor [9, 4] s).2
  let s := (emitL (σ := wordSignature k) .sub [0, 3] s).2
  let s := (emitL (σ := wordSignature k) (.shl 1) [1] s).2
  let s := (emitL (σ := wordSignature k) (.shl 1) [7] s).2
  let s := (emitL (σ := wordSignature k) .xor [12, 13] s).2
  let s := (emitL (σ := wordSignature k) .sub [11, 14] s).2
  let s := (emitL (σ := wordSignature k) (.shr 1) [0] s).2
  let s := (emitL (σ := wordSignature k) (.shl 1) [16] s).2
  let s := (emitL (σ := wordSignature k) .xor [0, 17] s).2
  let s := (emitL (σ := wordSignature k) .neg [18] s).2
  let s := (emitL (σ := wordSignature k) .and [15, 19] s).2
  let s := (emitL (σ := wordSignature k) .not [19] s).2
  let s := (emitL (σ := wordSignature k) .and [11, 21] s).2
  let s := (emitL (σ := wordSignature k) .xor [20, 22] s).2
  (emitL (σ := wordSignature k) .xor [10, 23] s).2

/-- **The run of the program**: the output wires have the identifiers 24 and 5, and the state is
`evenB2AState k`. The proof takes one step for each gate. -/
theorem evenB2A_run (k : ℕ) : (evenB2ABody k).run' = ([[24, 5]], evenB2AState k) := by
  let s₀ : Word.State k 3 := (freshRand 2 (BuildState.empty _ 3)).2
  let s₁ := (emitL (σ := wordSignature k) (.shl 1) [2] s₀).2
  let s₂ := (emitL (σ := wordSignature k) .xor [0, 3] s₁).2
  let s₃ := (emitL (σ := wordSignature k) .xor [1, 3] s₂).2
  let s₄ := (emitL (σ := wordSignature k) (.shr 1) [1] s₃).2
  let s₅ := (emitL (σ := wordSignature k) (.shl 1) [6] s₄).2
  let s₆ := (emitL (σ := wordSignature k) .xor [4, 7] s₅).2
  let s₇ := (emitL (σ := wordSignature k) .sub [8, 7] s₆).2
  let s₈ := (emitL (σ := wordSignature k) .xor [9, 4] s₇).2
  let s₉ := (emitL (σ := wordSignature k) .sub [0, 3] s₈).2
  let s₁₀ := (emitL (σ := wordSignature k) (.shl 1) [1] s₉).2
  let s₁₁ := (emitL (σ := wordSignature k) (.shl 1) [7] s₁₀).2
  let s₁₂ := (emitL (σ := wordSignature k) .xor [12, 13] s₁₁).2
  let s₁₃ := (emitL (σ := wordSignature k) .sub [11, 14] s₁₂).2
  let s₁₄ := (emitL (σ := wordSignature k) (.shr 1) [0] s₁₃).2
  let s₁₅ := (emitL (σ := wordSignature k) (.shl 1) [16] s₁₄).2
  let s₁₆ := (emitL (σ := wordSignature k) .xor [0, 17] s₁₅).2
  let s₁₇ := (emitL (σ := wordSignature k) .neg [18] s₁₆).2
  let s₁₈ := (emitL (σ := wordSignature k) .and [15, 19] s₁₇).2
  let s₁₉ := (emitL (σ := wordSignature k) .not [19] s₁₈).2
  let s₂₀ := (emitL (σ := wordSignature k) .and [11, 21] s₁₉).2
  let s₂₁ := (emitL (σ := wordSignature k) .xor [20, 22] s₂₀).2
  have h₀ : freshRand 2 (BuildState.empty (wordSignature k) (1 * 2 + 1)) = (2, s₀) := rfl
  have q₁ := emitL_run s₀ (.shl 1) [2] 0 rfl rfl (by decide)
  have h₁ : Word.shl 2 1 s₀ = (3, s₁) := q₁.1
  have q₂ := emitL_run s₁ .xor [0, 3] 1 q₁.2 rfl (by decide)
  have h₂ : Word.xor 0 3 s₁ = (4, s₂) := q₂.1
  have q₃ := emitL_run s₂ .xor [1, 3] 2 q₂.2 rfl (by decide)
  have h₃ : Word.xor 1 3 s₂ = (5, s₃) := q₃.1
  have q₄ := emitL_run s₃ (.shr 1) [1] 3 q₃.2 rfl (by decide)
  have h₄ : Word.shr 1 1 s₃ = (6, s₄) := q₄.1
  have q₅ := emitL_run s₄ (.shl 1) [6] 4 q₄.2 rfl (by decide)
  have h₅ : Word.shl 6 1 s₄ = (7, s₅) := q₅.1
  have q₆ := emitL_run s₅ .xor [4, 7] 5 q₅.2 rfl (by decide)
  have h₆ : Word.xor 4 7 s₅ = (8, s₆) := q₆.1
  have q₇ := emitL_run s₆ .sub [8, 7] 6 q₆.2 rfl (by decide)
  have h₇ : Word.sub 8 7 s₆ = (9, s₇) := q₇.1
  have q₈ := emitL_run s₇ .xor [9, 4] 7 q₇.2 rfl (by decide)
  have h₈ : Word.xor 9 4 s₇ = (10, s₈) := q₈.1
  have q₉ := emitL_run s₈ .sub [0, 3] 8 q₈.2 rfl (by decide)
  have h₉ : Word.sub 0 3 s₈ = (11, s₉) := q₉.1
  have q₁₀ := emitL_run s₉ (.shl 1) [1] 9 q₉.2 rfl (by decide)
  have h₁₀ : Word.shl 1 1 s₉ = (12, s₁₀) := q₁₀.1
  have q₁₁ := emitL_run s₁₀ (.shl 1) [7] 10 q₁₀.2 rfl (by decide)
  have h₁₁ : Word.shl 7 1 s₁₀ = (13, s₁₁) := q₁₁.1
  have q₁₂ := emitL_run s₁₁ .xor [12, 13] 11 q₁₁.2 rfl (by decide)
  have h₁₂ : Word.xor 12 13 s₁₁ = (14, s₁₂) := q₁₂.1
  have q₁₃ := emitL_run s₁₂ .sub [11, 14] 12 q₁₂.2 rfl (by decide)
  have h₁₃ : Word.sub 11 14 s₁₂ = (15, s₁₃) := q₁₃.1
  have q₁₄ := emitL_run s₁₃ (.shr 1) [0] 13 q₁₃.2 rfl (by decide)
  have h₁₄ : Word.shr 0 1 s₁₃ = (16, s₁₄) := q₁₄.1
  have q₁₅ := emitL_run s₁₄ (.shl 1) [16] 14 q₁₄.2 rfl (by decide)
  have h₁₅ : Word.shl 16 1 s₁₄ = (17, s₁₅) := q₁₅.1
  have q₁₆ := emitL_run s₁₅ .xor [0, 17] 15 q₁₅.2 rfl (by decide)
  have h₁₆ : Word.xor 0 17 s₁₅ = (18, s₁₆) := q₁₆.1
  have q₁₇ := emitL_run s₁₆ .neg [18] 16 q₁₆.2 rfl (by decide)
  have h₁₇ : Word.neg 18 s₁₆ = (19, s₁₇) := q₁₇.1
  have q₁₈ := emitL_run s₁₇ .and [15, 19] 17 q₁₇.2 rfl (by decide)
  have h₁₈ : Word.and 15 19 s₁₇ = (20, s₁₈) := q₁₈.1
  have q₁₉ := emitL_run s₁₈ .not [19] 18 q₁₈.2 rfl (by decide)
  have h₁₉ : Word.not 19 s₁₈ = (21, s₁₉) := q₁₉.1
  have q₂₀ := emitL_run s₁₉ .and [11, 21] 19 q₁₉.2 rfl (by decide)
  have h₂₀ : Word.and 11 21 s₁₉ = (22, s₂₀) := q₂₀.1
  have q₂₁ := emitL_run s₂₀ .xor [20, 22] 20 q₂₀.2 rfl (by decide)
  have h₂₁ : Word.xor 20 22 s₂₀ = (23, s₂₁) := q₂₁.1
  have q₂₂ := emitL_run s₂₁ .xor [10, 23] 21 q₂₁.2 rfl (by decide)
  have h₂₂ : Word.xor 10 23 s₂₁ = (24, evenB2AState k) := q₂₂.1
  have key : ((do
      let r ← freshRand 2
      let g ← Word.shl r 1
      let a' ← Word.xor 0 g
      let B ← Word.xor 1 g
      let t ← Word.shr 1 1
      let bt ← Word.shl t 1
      let v ← Word.xor a' bt
      let w ← Word.sub v bt
      let s1 ← Word.xor w a'
      let d ← Word.sub 0 g
      let b1 ← Word.shl 1 1
      let bt1 ← Word.shl bt 1
      let e2 ← Word.xor b1 bt1
      let f ← Word.sub d e2
      let t ← Word.shr 0 1
      let ah ← Word.shl t 1
      let a0 ← Word.xor 0 ah
      let ma ← Word.neg a0
      let fm ← Word.and f ma
      let nma ← Word.not ma
      let dm ← Word.and d nma
      let u ← Word.xor fm dm
      let A ← Word.xor s1 u
      pure [[A, B]]) : BuildM (wordSignature k) (1 * 2 + 1) (List (List WireId))).run' =
        ([[24, 5]], evenB2AState k) := by
    simp only [BuildM.run', BuildM.bind_apply, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁,
      h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, h₂₁, h₂₂]
    rfl
  exact key

/-- The list `evenB2AFns` has the values of all wires of the program. -/
theorem evenB2A_values (a b r : BitVec k) :
    Values (evenB2AState k) (triple a b r) ((evenB2AFns k).map fun f => f a b r) := by
  let s := (freshRand (σ := wordSignature k) 2 (BuildState.empty _ 3)).2
  have h := start_values s rfl a b r
  have h := h.gate' (.shl 1) [2] rfl (by simp) (r <<< 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .xor [0, 3] rfl (by simp) (a ^^^ r <<< 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .xor [1, 3] rfl (by simp) (b ^^^ r <<< 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' (.shr 1) [1] rfl (by simp) (b >>> 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' (.shl 1) [6] rfl (by simp) ((b >>> 1) <<< 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .xor [4, 7] rfl (by simp) (evV a b r) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .sub [8, 7] rfl (by simp) (evW a b r) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .xor [9, 4] rfl (by simp) (evS a b r) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .sub [0, 3] rfl (by simp) (a - r <<< 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' (.shl 1) [1] rfl (by simp) (b <<< 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' (.shl 1) [7] rfl (by simp) (((b >>> 1) <<< 1) <<< 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .xor [12, 13] rfl (by simp) (evE b) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .sub [11, 14] rfl (by simp) (evF a b r) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' (.shr 1) [0] rfl (by simp) (a >>> 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' (.shl 1) [16] rfl (by simp) ((a >>> 1) <<< 1) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .xor [0, 17] rfl (by simp) (low a) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .neg [18] rfl (by simp) (-low a) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .and [15, 19] rfl (by simp) (evF a b r &&& -low a) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .not [19] rfl (by simp) (~~~(-low a)) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .and [11, 21] rfl (by simp) ((a - r <<< 1) &&& ~~~(-low a)) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .xor [20, 22] rfl (by simp) (evU a b r) rfl
  simp only [List.cons_append, List.nil_append] at h
  have h := h.gate' .xor [10, 23] rfl (by simp) (evA a b r) rfl
  simp only [List.cons_append, List.nil_append] at h
  simp only [evenB2AFns, List.map_cons, List.map_nil]
  exact h

/-! ### Identities for the wires -/

/-- A word is the sum of its lowest bit and its other bits. -/
theorem split_low (a : BitVec k) : a = low a + (a >>> 1) <<< 1 := by
  rw [← bit_xor_shl (low_cases a), low_xor]

/-- The wire `v` is `a` with a mask on all bits except the lowest bit. -/
theorem evV_eq (a b r : BitVec k) : evV a b r = a ^^^ (r ^^^ b >>> 1) <<< 1 := by
  rw [evV, BitVec.shiftLeft_xor_distrib, BitVec.xor_assoc]

/-- The wire `v`, split into the lowest bit and the other bits. -/
theorem evV_eq' (a b r : BitVec k) :
    evV a b r = low a + ((a >>> 1 ^^^ r) ^^^ b >>> 1) <<< 1 := by
  rw [← bit_xor_shl (low_cases a), evV]
  xor_norm

/-- The wire `w`, split into the lowest bit and the other bits. -/
theorem evW_eq (a b r : BitVec k) :
    evW a b r = low a + (((a >>> 1 ^^^ r) ^^^ b >>> 1) - b >>> 1) <<< 1 := by
  rw [evW, evV_eq']
  simp only [shl_one_eq_two_mul]
  ring

/-- The wire `s₁` is a function of `b` and of the masked word `a >>> 1 ^^^ r`. -/
theorem evS_eq (a b r : BitVec k) :
    evS a b r = ((((a >>> 1 ^^^ r) ^^^ b >>> 1) - b >>> 1) ^^^ (a >>> 1 ^^^ r)) <<< 1 := by
  rw [evS, evW_eq, ← bit_xor_shl (low_cases a)]
  xor_norm

/-- The wire `f` is `a` minus two times a masked word. -/
theorem evF_eq (a b r : BitVec k) : evF a b r = a - (r + low b) <<< 1 := by
  rw [evF, evE, ← BitVec.shiftLeft_xor_distrib]
  simp only [shl_one_eq_two_mul, low]
  ring

/-- The wire `u` is `a` minus two times a masked word. -/
theorem evU_eq (a b r : BitVec k) : evU a b r = a - (r + (low b &&& -low a)) <<< 1 := by
  rw [evU, evF_eq]
  rcases low_cases a with h | h
  · simp [h]
  · simp [h, BitVec.neg_one_eq_allOnes]

/-- The wire `u` is the function `goubinPhi (a ^^^ γ)` at the word `γ ^^^ low b`. -/
theorem evU_eq' (a b r : BitVec k) : evU a b r = (a ^^^ low b) - (r <<< 1 ^^^ low b) := by
  rw [evU_eq, BitVec.xor_comm (r <<< 1), bit_xor_shl (low_cases b)]
  have z₁ : (1 : BitVec k) &&& -0 = 0 := by simp
  have z₂ : (1 : BitVec k) &&& -1 = 1 := by simp [BitVec.neg_one_eq_allOnes]
  rcases low_cases b with h | h
  · simp [h]
  · rw [h]
    rcases low_cases a with g | g
    · have e : a ^^^ (1 : BitVec k) = (1 : BitVec k) + (a >>> 1) <<< 1 := by
        rw [← bit_xor_shl (Or.inr rfl : (1 : BitVec k) = 0 ∨ (1 : BitVec k) = 1)]
        conv_lhs => rw [← low_xor a, g]
        simp [BitVec.xor_comm]
      rw [e, g, z₁]
      conv_lhs => rw [split_low a, g]
      simp only [shl_one_eq_two_mul]
      ring
    · have e : a ^^^ (1 : BitVec k) = (a >>> 1) <<< 1 := by
        conv_lhs => rw [← low_xor a, g]
        rw [BitVec.xor_comm]
        exact xor_cancel_left _ _
      rw [e, g, z₂]
      conv_lhs => rw [split_low a, g]
      simp only [shl_one_eq_two_mul]
      ring

/-- **The first output share** is `(a ^^^ b) - (b ^^^ γ)`. The proof uses that `goubinPhi` is
affine in its second argument (`Masking.goubinPhi_xor`). -/
theorem evA_eq (a b r : BitVec k) : evA a b r = (a ^^^ b) - (b ^^^ r <<< 1) := by
  have h := goubinPhi_xor (a ^^^ r <<< 1) ((b >>> 1) <<< 1) (r <<< 1 ^^^ low b)
  have e₁ : (b >>> 1) <<< 1 ^^^ (r <<< 1 ^^^ low b) = b ^^^ r <<< 1 := by
    conv_rhs => rw [← low_xor b]
    simp only [BitVec.xor_comm, Masking.PINIConv.xor_left_comm]
  have e₂ : a ^^^ r <<< 1 ^^^ (b ^^^ r <<< 1) = a ^^^ b := by xor_norm
  have e₃ : a ^^^ r <<< 1 ^^^ (r <<< 1 ^^^ low b) = a ^^^ low b := by
    simp only [BitVec.xor_assoc, xor_cancel_left]
  rw [e₁] at h
  simp only [goubinPhi, e₂, e₃] at h
  rw [h, evA, evS, evW, evV, evU_eq']
  simp only [BitVec.xor_assoc, BitVec.xor_comm, Masking.PINIConv.xor_left_comm]

/-- The first output share, split into the lowest bit and the other bits. The lowest bit is the
lowest bit of `a`. The other bits have a mask. -/
theorem evA_eq' (a b r : BitVec k) :
    evA a b r =
      low a + (((a >>> 1 ^^^ b >>> 1) - (b >>> 1 ^^^ r)) - (low a &&& low b)) <<< 1 := by
  rw [evA_eq]
  have ha : a ^^^ b = (low a ^^^ low b) ^^^ (a >>> 1 ^^^ b >>> 1) <<< 1 := by xor_norm
  have hb : b ^^^ r <<< 1 = low b + (b >>> 1 ^^^ r) <<< 1 := by
    rw [← bit_xor_shl (low_cases b)]
    xor_norm
  have z₁ : (0 : BitVec k) &&& 1 = 0 := by simp
  have z₂ : (1 : BitVec k) &&& 0 = 0 := by simp
  have z₃ : (0 : BitVec k) &&& 0 = 0 := by simp
  have z₄ : (1 : BitVec k) &&& 1 = 1 := by simp
  rw [ha, hb]
  rcases low_cases a with g | g <;> rcases low_cases b with h | h
  all_goals
    rw [g, h]
    first
      | rw [show (0 : BitVec k) ^^^ 0 = 0 by simp, bit_xor_shl (Or.inl rfl)]
      | rw [show (0 : BitVec k) ^^^ 1 = 1 by simp, bit_xor_shl (Or.inr rfl)]
      | rw [show (1 : BitVec k) ^^^ 0 = 1 by simp, bit_xor_shl (Or.inr rfl)]
      | rw [show (1 : BitVec k) ^^^ 1 = 0 by simp, bit_xor_shl (Or.inl rfl)]
    simp only [shl_one_eq_two_mul, z₁, z₂, z₃, z₄]
    ring

/-! ### Each wire distribution depends on at most one share -/

/-- Equal wire functions have the same distribution for each input. -/
theorem Loc.of_eq {S : Finset (Fin 2)} {f g : Ternary k} (h : Loc S g)
    (e : ∀ a b r, f a b r = g a b r) : Loc S f := by
  rw [show f = g from funext fun a => funext fun b => funext fun r => e a b r]
  exact h

/-- The first input share determines the distribution of the first output share. -/
theorem evA_loc : Loc {0} (evA : Ternary k) :=
  (loc_first (fun a q => low a + q <<< 1)
    (fun a b r => ((a >>> 1 ^^^ b >>> 1) - (b >>> 1 ^^^ r)) - (low a &&& low b))
    fun a b => (sub_right_bijective _).comp
      ((sub_left_bijective (a >>> 1 ^^^ b >>> 1)).comp (xor_left_bijective (b >>> 1)))).of_eq
    evA_eq'

/-- Each wire distribution depends on at most one share. -/
theorem evenB2A_wireLoc (k : ℕ) : WireLoc (evenB2AState k) := by
  refine wireLoc_of_list (evenB2AFns k) evenB2A_values fun f hf => ?_
  simp only [evenB2AFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{0}, by simp, loc_fst fun a _ => a⟩
  · exact ⟨{1}, by simp, loc_snd fun b _ => b⟩
  · exact ⟨{0}, by simp, loc_fst fun _ r => r⟩
  · exact ⟨{0}, by simp, loc_fst fun _ r => r <<< 1⟩
  · exact ⟨{0}, by simp, loc_fst fun a r => a ^^^ r <<< 1⟩
  · exact ⟨{1}, by simp, loc_snd fun b r => b ^^^ r <<< 1⟩
  · exact ⟨{1}, by simp, loc_snd fun b _ => b >>> 1⟩
  · exact ⟨{1}, by simp, loc_snd fun b _ => (b >>> 1) <<< 1⟩
  · exact ⟨{0}, by simp, (loc_first (fun a q => a ^^^ q <<< 1) (fun _ b r => r ^^^ b >>> 1)
      fun _ b => xor_right_bijective _).of_eq evV_eq⟩
  · exact ⟨{0}, by simp, (loc_first (fun a q => low a + q <<< 1)
      (fun a b r => ((a >>> 1 ^^^ r) ^^^ b >>> 1) - b >>> 1)
      fun a b => (sub_right_bijective _).comp
        ((xor_right_bijective _).comp (xor_left_bijective (a >>> 1)))).of_eq evW_eq⟩
  · exact ⟨{1}, by simp, (loc_second
      (fun b q => (((q ^^^ b >>> 1) - b >>> 1) ^^^ q) <<< 1) (fun a _ r => a >>> 1 ^^^ r)
      fun a _ => xor_left_bijective _).of_eq evS_eq⟩
  · exact ⟨{0}, by simp, loc_fst fun a r => a - r <<< 1⟩
  · exact ⟨{1}, by simp, loc_snd fun b _ => b <<< 1⟩
  · exact ⟨{1}, by simp, loc_snd fun b _ => ((b >>> 1) <<< 1) <<< 1⟩
  · exact ⟨{1}, by simp, loc_snd fun b _ => evE b⟩
  · exact ⟨{0}, by simp, (loc_first (fun a q => a - q <<< 1) (fun _ b r => r + low b)
      fun _ b => add_right_bijective _).of_eq evF_eq⟩
  · exact ⟨{0}, by simp, loc_fst fun a _ => a >>> 1⟩
  · exact ⟨{0}, by simp, loc_fst fun a _ => (a >>> 1) <<< 1⟩
  · exact ⟨{0}, by simp, loc_fst fun a _ => low a⟩
  · exact ⟨{0}, by simp, loc_fst fun a _ => -low a⟩
  · exact ⟨{0}, by simp, (loc_first (fun a q => (a - q <<< 1) &&& -low a)
      (fun _ b r => r + low b) fun _ b => add_right_bijective _).of_eq
      fun a b r => by rw [evF_eq]⟩
  · exact ⟨{0}, by simp, loc_fst fun a _ => ~~~(-low a)⟩
  · exact ⟨{0}, by simp, loc_fst fun a r => (a - r <<< 1) &&& ~~~(-low a)⟩
  · exact ⟨{0}, by simp, (loc_first (fun a q => a - q <<< 1)
      (fun a b r => r + (low b &&& -low a)) fun _ _ => add_right_bijective _).of_eq evU_eq⟩
  · exact ⟨{0}, by simp, evA_loc⟩

/-! ### The gadget -/

/-- The value of the wire 24, the first output share. -/
theorem evenB2A_valAt_first (a b r : BitVec k) :
    valAt (evenB2AState k) (triple a b r) 24 = evA a b r :=
  (evenB2A_values a b r).get 24 (by simp [evenB2AFns])

/-- The value of the wire 5, the second output share. -/
theorem evenB2A_valAt_second (a b r : BitVec k) :
    valAt (evenB2AState k) (triple a b r) 5 = b ^^^ r <<< 1 :=
  (evenB2A_values a b r).get 5 (by simp [evenB2AFns])

/-- **The values of the output shares**: `(a ^^^ b) - (b ^^^ γ)` and `b ^^^ γ` with
`γ = r <<< 1`. -/
theorem evenB2A_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 1 → BitVec k) :
    ((evenB2A k).toGadget (wordInterp k)).output x ρ 0 =
      ![(x 0 0 ^^^ x 0 1) - (x 0 1 ^^^ ρ 0 <<< 1), x 0 1 ^^^ ρ 0 <<< 1] := by
  refine (output_eq_valAt (evenB2ABody k) (evenB2A_run k) x ρ).trans ?_
  exact congrArg₂ (fun u v => (![u, v] : Fin 2 → BitVec k))
    ((evenB2A_valAt_first _ _ _).trans (evA_eq _ _ _)) (evenB2A_valAt_second _ _ _)

/-- **Correctness**: the sum of the output shares is the XOR of the input shares. -/
theorem evenB2A_implements (k : ℕ) :
    Implements ((evenB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x ρ i
  rw [Subsingleton.elim i 0, evenB2A_output k x ρ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two]

/-- **Security: the conversion is 1-PINI** for each word size. -/
theorem evenB2A_isPINI_one (k : ℕ) : IsPINI ((evenB2A k).toGadget (wordInterp k)) 1 := by
  refine isPINI_one_of_loc (evenB2ABody k) (evenB2A_run k) (evenB2A_wireLoc k) ?_ ?_
  · exact evA_loc.of_eq evenB2A_valAt_first
  · exact (loc_snd fun b r => b ^^^ r <<< 1).of_eq evenB2A_valAt_second

/-- The conversion is PINI for each order. -/
theorem evenB2A_isPINI (k t : ℕ) : IsPINI ((evenB2A k).toGadget (wordInterp k)) t :=
  IsPINI.each_order (n := 2) (evenB2A_isPINI_one k) t

/-- The conversion is a 1-PINI B2A in the sense of `IsPINIB2A`. -/
theorem isPINIB2A_evenB2A (k : ℕ) : IsPINIB2A (evenB2A k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (evenB2A_buildOk k),
    evenB2A_implements k, evenB2A_isPINI_one k⟩

/-- **The conversion is not 1-SNI** for words of at least one bit. The second output share
`b ^^^ γ` has the lowest bit of the second input share. -/
theorem evenB2A_not_isSNI (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((evenB2A k).toGadget (wordInterp k)) 1 := by
  refine not_isSNI_one_of_out (evenB2ABody k) (evenB2A_run k) 0 0 0 1 fun γ γ' h => ?_
  rw [evenB2A_valAt_second, evenB2A_valAt_second] at h
  have h := congrArg (fun v : BitVec k => v.getLsbD 0) h
  simp at h
  omega

/-- Each wire function is the random word itself, or it depends on the random word `r` only
through `r <<< 1`. -/
theorem evenB2AFns_of_shl (f : Ternary k) (hf : f ∈ evenB2AFns k) :
    f = (fun _ _ r => r) ∨
      ∀ a b r r' : BitVec k, r <<< 1 = r' <<< 1 → f a b r = f a b r' := by
  simp only [evenB2AFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inl => exact Or.inl rfl
  all_goals
    right
    intro a b r r' h
    first
      | rfl
      | simp only [evV, evW, evS, evF, evU, evA, h]

/-- For equal shifts the wire returns the random words themselves or gives equal values. -/
theorem evenB2A_valAt_of_shl (a b r r' : BitVec k) (h : r <<< 1 = r' <<< 1) (i : ℕ)
    (hi : i < 25) :
    (valAt (evenB2AState k) (triple a b r) i = r ∧
        valAt (evenB2AState k) (triple a b r') i = r') ∨
      valAt (evenB2AState k) (triple a b r) i = valAt (evenB2AState k) (triple a b r') i := by
  have hl : (evenB2AFns k).length = 25 := rfl
  rw [(evenB2A_values a b r).get i (by simpa [hl] using hi),
    (evenB2A_values a b r').get i (by simpa [hl] using hi), List.getElem_map, List.getElem_map]
  rcases evenB2AFns_of_shl _ (List.getElem_mem (hl ▸ hi)) with e | e
  · rw [e]
    exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (e a b r r' h)

end Masking.PINIConv
