/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Coron17.Program

/-!
# The conversion of Coron (CHES 2017): the case of two shares

* `Masking.Coron.run_goubinSNI`: the conversion of two shares on two given wires.
-/

@[expose] public section

namespace Masking.Coron

open Cslib.Circuits Word

variable {k N base n : ℕ}

/-! ### The conversion of two shares -/

/-- The values of the nine gates of the conversion of two shares.
The arguments are the refreshed shares `a` and `b`, and the second random value `r`. -/
def goubinWires (a b r : BitVec k) : List (BitVec k) :=
  [a, b, r ^^^ b, a ^^^ (r ^^^ b), goubinPhi a (r ^^^ b), a ^^^ goubinPhi a (r ^^^ b),
    a ^^^ r, goubinPhi a r, a ^^^ goubinPhi a (r ^^^ b) ^^^ goubinPhi a r]

/-- The first output share of the conversion of two shares. -/
theorem goubinWires_out (a b r : BitVec k) :
    a ^^^ goubinPhi a (r ^^^ b) ^^^ goubinPhi a r = (a ^^^ b) - b := by
  rw [show a ^^^ goubinPhi a (r ^^^ b) ^^^ goubinPhi a r = goubinB2AFn a b r by
    unfold goubinB2AFn
    ac_rfl]
  exact goubinB2AFn_eq _ _ _

/-- Run the conversion of two shares. -/
theorem run_goubinSNI (s : Word.State k N) (x₁ x₂ : WireId) (h₁ : x₁ < N + s.size)
    (h₂ : x₂ < N + s.size) (hr : base + s.nextRand + 2 ≤ N) :
    ∃ t, goubinSNIM base x₁ x₂ s = ([N + s.size + 8, N + s.size + 1], t) ∧
      Step s t 9 2 2 ∧ ∀ x (i : Fin 9), valAt t x (N + s.size + i.val) =
        (goubinWires (valAt s x x₁ ^^^ valAt s x (base + s.nextRand))
          (valAt s x x₂ ^^^ valAt s x (base + s.nextRand))
          (valAt s x (base + s.nextRand + 1)))[i.val]'(i.isLt) := by
  have r₁ : base + s.nextRand < N + s.size := by omega
  have r₂ : base + s.nextRand + 1 < N + s.size := by omega
  obtain ⟨s₁, e₁, t₁⟩ := run_rand s base
  obtain ⟨s₂, e₂, t₂, v₂⟩ := run_xor s₁ (t₁.valid h₁) (t₁.valid r₁)
  have c₂ := t₁.trans t₂
  obtain ⟨s₃, e₃, t₃, v₃⟩ := run_xor s₂ (c₂.valid h₂) (c₂.valid r₁)
  have c₃ := c₂.trans t₃
  obtain ⟨s₄, e₄, t₄⟩ := run_rand s₃ base
  have c₄ := c₃.trans t₄
  have er : base + s₃.nextRand = base + s.nextRand + 1 := by
    rw [c₃.rand]
    omega
  rw [er] at e₄
  have ha₂ := t₂.last
  have hb₃ := t₃.last
  have ha₄ := t₄.valid (t₃.valid ha₂)
  have hb₄ := t₄.valid hb₃
  obtain ⟨s₅, e₅, t₅, v₅⟩ := run_xor s₄ (c₄.valid r₂) hb₄
  obtain ⟨s₆, e₆, t₆, v₆⟩ := run_xor s₅ (t₅.valid ha₄) t₅.last
  obtain ⟨s₇, e₇, t₇, v₇⟩ := run_sub s₆ t₆.last (t₆.valid t₅.last)
  have c₇ := (t₅.trans t₆).trans t₇
  obtain ⟨s₈, e₈, t₈, v₈⟩ := run_xor s₇ (c₇.valid ha₄) t₇.last
  have c₈ := c₇.trans t₈
  have d₈ := c₄.trans c₈
  obtain ⟨s₉, e₉, t₉, v₉⟩ := run_xor s₈ (c₈.valid ha₄) (d₈.valid r₂)
  have d₉ := d₈.trans t₉
  obtain ⟨s₁₀, e₁₀, t₁₀, v₁₀⟩ := run_sub s₉ t₉.last (d₉.valid r₂)
  have c₁₀ := t₉.trans t₁₀
  obtain ⟨t, et, ht, vt⟩ := run_xor s₁₀ (c₁₀.valid t₈.last) t₁₀.last
  have z₁ : s₁.size = s.size := t₁.size
  have z₂ : s₂.size = s.size + 1 := c₂.size
  have z₃ : s₃.size = s.size + 2 := c₃.size
  have z₄ : s₄.size = s.size + 2 := c₄.size
  have z₅ : s₅.size = s.size + 3 := (c₄.trans t₅).size
  have z₆ : s₆.size = s.size + 4 := ((c₄.trans t₅).trans t₆).size
  have z₇ : s₇.size = s.size + 5 := (c₄.trans c₇).size
  have z₈ : s₈.size = s.size + 6 := d₈.size
  have z₉ : s₉.size = s.size + 7 := d₉.size
  have z₁₀ : s₁₀.size = s.size + 8 := (d₉.trans t₁₀).size
  refine ⟨t, ?_, ((d₉.trans t₁₀).trans ht).cast rfl rfl rfl, fun x => ?_⟩
  · simp only [goubinSNIM, Word.psi, BuildM.bind_apply, BuildM.pure_apply, e₁, e₂, e₃, e₄, e₅,
      e₆, e₇, e₈, e₉, e₁₀, et]
    simp only [z₂, z₁₀, Nat.add_assoc]
  · let a := valAt s x x₁ ^^^ valAt s x (base + s.nextRand)
    let b := valAt s x x₂ ^^^ valAt s x (base + s.nextRand)
    let r := valAt s x (base + s.nextRand + 1)
    have w₂ : valAt s₂ x (N + s₁.size) = a := by
      rw [v₂, t₁.old _ _ h₁, t₁.old _ _ r₁]
    have w₃ : valAt s₃ x (N + s₂.size) = b := by
      rw [v₃, c₂.old _ _ h₂, c₂.old _ _ r₁]
    have a₄ : valAt s₄ x (N + s₁.size) = a := by
      rw [t₄.old _ _ (t₃.valid ha₂), t₃.old _ _ ha₂, w₂]
    have b₄ : valAt s₄ x (N + s₂.size) = b := by rw [t₄.old _ _ hb₃, w₃]
    have w₅ : valAt s₅ x (N + s₄.size) = r ^^^ b := by rw [v₅, b₄, c₄.old _ _ r₂]
    have w₆ : valAt s₆ x (N + s₅.size) = a ^^^ (r ^^^ b) := by
      rw [v₆, w₅, t₅.old _ _ ha₄, a₄]
    have w₇ : valAt s₇ x (N + s₆.size) = goubinPhi a (r ^^^ b) := by
      rw [v₇, w₆, t₆.old _ _ t₅.last, w₅]
      rfl
    have w₈ : valAt s₈ x (N + s₇.size) = a ^^^ goubinPhi a (r ^^^ b) := by
      rw [v₈, w₇, c₇.old _ _ ha₄, a₄]
    have w₉ : valAt s₉ x (N + s₈.size) = a ^^^ r := by
      rw [v₉, c₈.old _ _ ha₄, a₄, d₈.old _ _ r₂]
    have w₁₀ : valAt s₁₀ x (N + s₉.size) = goubinPhi a r := by
      rw [v₁₀, w₉, d₉.old _ _ r₂]
      rfl
    have w₁₁ : valAt t x (N + s₁₀.size) =
        a ^^^ goubinPhi a (r ^^^ b) ^^^ goubinPhi a r := by
      rw [vt, w₁₀, c₁₀.old _ _ t₈.last, w₈]
    have f₁₀ := ht
    have f₉ := t₁₀.trans f₁₀
    have f₈ := t₉.trans f₉
    have f₇ := t₈.trans f₈
    have f₆ := t₇.trans f₇
    have f₅ := t₆.trans f₆
    have f₄ := t₅.trans f₅
    have f₃ := t₄.trans f₄
    have f₂ := t₃.trans f₃
    have g₀ : valAt t x (N + s.size + 0) = a := by
      rw [show N + s.size + 0 = N + s₁.size by omega, f₂.old _ _ ha₂, w₂]
    have g₁ : valAt t x (N + s.size + 1) = b := by
      rw [show N + s.size + 1 = N + s₂.size by omega, f₃.old _ _ hb₃, w₃]
    have g₂ : valAt t x (N + s.size + 2) = r ^^^ b := by
      rw [show N + s.size + 2 = N + s₄.size by omega, f₅.old _ _ t₅.last, w₅]
    have g₃ : valAt t x (N + s.size + 3) = a ^^^ (r ^^^ b) := by
      rw [show N + s.size + 3 = N + s₅.size by omega, f₆.old _ _ t₆.last, w₆]
    have g₄ : valAt t x (N + s.size + 4) = goubinPhi a (r ^^^ b) := by
      rw [show N + s.size + 4 = N + s₆.size by omega, f₇.old _ _ t₇.last, w₇]
    have g₅ : valAt t x (N + s.size + 5) = a ^^^ goubinPhi a (r ^^^ b) := by
      rw [show N + s.size + 5 = N + s₇.size by omega, f₈.old _ _ t₈.last, w₈]
    have g₆ : valAt t x (N + s.size + 6) = a ^^^ r := by
      rw [show N + s.size + 6 = N + s₈.size by omega, f₉.old _ _ t₉.last, w₉]
    have g₇ : valAt t x (N + s.size + 7) = goubinPhi a r := by
      rw [show N + s.size + 7 = N + s₉.size by omega, f₁₀.old _ _ t₁₀.last, w₁₀]
    have g₈ : valAt t x (N + s.size + 8) =
        a ^^^ goubinPhi a (r ^^^ b) ^^^ goubinPhi a r := by
      rw [show N + s.size + 8 = N + s₁₀.size by omega, w₁₁]
    intro i
    match i with
    | ⟨0, _⟩ => exact g₀
    | ⟨1, _⟩ => exact g₁
    | ⟨2, _⟩ => exact g₂
    | ⟨3, _⟩ => exact g₃
    | ⟨4, _⟩ => exact g₄
    | ⟨5, _⟩ => exact g₅
    | ⟨6, _⟩ => exact g₆
    | ⟨7, _⟩ => exact g₇
    | ⟨8, _⟩ => exact g₈

end Masking.Coron
