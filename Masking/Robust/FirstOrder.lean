/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Robust.Relations

/-!
# A finite check for gadgets with two shares and one random bit

This file is for gadgets on bits with two inputs, two shares, and one random bit. The first-order
AND gadgets of `Masking.Robust.MultDefs` have this form.

For such a gadget, a simulation is a shift of the random bit. Thus "the observation is
simulatable from the shares in `S`" is equivalent to a small finite condition on the formulas of
the wires. The kernel evaluates this condition fast.

## Main definitions

* `Masking.FirstOrder.Val W`: a formula for each wire. The arguments are the shares `a₀`, `a₁` of
  the input 0, the shares `b₀`, `b₁` of the input 1, and the random bit.
* `Masking.FirstOrder.IsVal G val`: the formulas give the values of the wires of `G`.
* `Masking.FirstOrder.ShiftCheck val Q S`: for each input, a shift of the random bit changes the
  observation on `Q` into the observation for the input that has zeros outside `S`.

## Main statements

* `Masking.FirstOrder.simulatable_iff`: the check is equivalent to `Masking.Simulatable`.
-/

@[expose] public section

namespace Masking.FirstOrder

variable {κ : Type*} {nO : ℕ} {W : Type*}

/-- The input shares `a₀`, `a₁` of the input 0 and `b₀`, `b₁` of the input 1. -/
def bits (a₀ a₁ b₀ b₁ : Bool) : Fin 2 → Fin 2 → Bool := fun i j =>
  if i = 0 then (if j = 0 then a₀ else a₁) else (if j = 0 then b₀ else b₁)

theorem bits_eta (x : Fin 2 → Fin 2 → Bool) : bits (x 0 0) (x 0 1) (x 1 0) (x 1 1) = x := by
  funext i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl

/-- A formula for each wire. The arguments are `a₀`, `a₁`, `b₀`, `b₁`, and the random bit. -/
abbrev Val (W : Type*) := W → Bool → Bool → Bool → Bool → Bool → Bool

/-- The formulas `val` give the values of the wires of `G`. The order of the quantifiers lets the
kernel evaluate the gadget one time for each input. -/
def IsVal (G : Gadget (Fin 2) κ 2 nO Bool (Fin 1 → Bool) W) (val : Val W) : Prop :=
  ∀ a₀ a₁ b₀ b₁ z : Bool, ∀ w, G.wire w (bits a₀ a₁ b₀ b₁) (fun _ => z) = val w a₀ a₁ b₀ b₁ z

instance IsVal.decidable [Fintype W] (G : Gadget (Fin 2) κ 2 nO Bool (Fin 1 → Bool) W)
    (val : Val W) : Decidable (IsVal G val) := by
  unfold IsVal
  infer_instance

/-- For each input, a shift of the random bit changes the observation on `Q` into the observation
for the input that has zeros outside `S`. -/
def ShiftCheck (val : Val W) (Q : Finset W) (S : Fin 2 → Finset (Fin 2)) : Prop :=
  ∀ a₀ a₁ b₀ b₁ : Bool, ∃ d : Bool, ∀ z : Bool, ∀ w ∈ Q,
    val w a₀ a₁ b₀ b₁ z =
      val w (a₀ && decide (0 ∈ S 0)) (a₁ && decide (1 ∈ S 0)) (b₀ && decide (0 ∈ S 1))
        (b₁ && decide (1 ∈ S 1)) (z ^^ d)

instance ShiftCheck.decidable (val : Val W) (Q : Finset W) (S : Fin 2 → Finset (Fin 2)) :
    Decidable (ShiftCheck val Q S) := by
  unfold ShiftCheck
  infer_instance

/-- The input that has zeros outside `S`. -/
private def mask (S : Fin 2 → Finset (Fin 2)) (x : Fin 2 → Fin 2 → Bool) :
    Fin 2 → Fin 2 → Bool := fun i j => x i j && decide (j ∈ S i)

/-- The value of a wire is the value of its formula. -/
theorem IsVal.wire_eq {G : Gadget (Fin 2) κ 2 nO Bool (Fin 1 → Bool) W} {val : Val W}
    (h : IsVal G val) (w : W) (x : Fin 2 → Fin 2 → Bool) (r : Fin 1 → Bool) :
    G.wire w x r = val w (x 0 0) (x 0 1) (x 1 0) (x 1 1) (r 0) := by
  have e := h (x 0 0) (x 0 1) (x 1 0) (x 1 1) (r 0) w
  rwa [bits_eta, show (fun _ : Fin 1 => r 0) = r from
    funext fun i => congrArg r (Subsingleton.elim 0 i)] at e

/-- The shift of the random bit. -/
private def shiftEquiv (d : Bool) : (Fin 1 → Bool) ≃ (Fin 1 → Bool) :=
  Function.Involutive.toPerm (fun r i => r i ^^ d) fun r => funext fun i => by simp

/-- Each permutation of the values of one random bit is a shift. -/
private theorem equiv_eq_shift (e : (Fin 1 → Bool) ≃ (Fin 1 → Bool)) (r : Fin 1 → Bool) :
    e r 0 = (r 0 ^^ e (fun _ => false) 0) := by
  have hr : r = fun _ => r 0 := funext fun i => congrArg r (Subsingleton.elim i 0)
  have hne : e (fun _ => true) 0 ≠ e (fun _ => false) 0 := by
    intro h
    have h' : e (fun _ => true) = e fun _ => false :=
      funext fun i => by rw [Subsingleton.elim i 0]; exact h
    exact Bool.noConfusion (congrFun (e.injective h') 0)
  rw [hr]
  cases r 0 with
  | false => simp
  | true =>
    cases h₁ : e (fun _ => true) 0 <;> cases h₀ : e (fun _ => false) 0 <;>
      simp [h₁, h₀] at hne ⊢

/-- For two shares and one random bit, a simulation from the shares in `S` is equivalent to the
finite check. -/
theorem simulatable_iff {G : Gadget (Fin 2) κ 2 nO Bool (Fin 1 → Bool) W} {val : Val W}
    (h : IsVal G val) (Q : Finset W) (S : Fin 2 → Finset (Fin 2)) :
    Simulatable (G.obs Q) S ↔ ShiftCheck val Q S := by
  constructor
  · intro hs a₀ a₁ b₀ b₁
    have ha : AgreeOn S (bits a₀ a₁ b₀ b₁) (mask S (bits a₀ a₁ b₀ b₁)) := by
      intro i j hj
      simp [mask, hj]
    obtain ⟨e, he⟩ := (hs _ _ ha).exists_equiv
    refine ⟨e (fun _ => false) 0, fun z w hw => ?_⟩
    have hz := congrFun (he fun _ => z) ⟨w, hw⟩
    simp only [Gadget.obs_apply, h.wire_eq, equiv_eq_shift e fun _ => z] at hz
    exact hz.symm
  · intro hc
    have key (x : Fin 2 → Fin 2 → Bool) : SameDist (G.obs Q x) (G.obs Q (mask S x)) := by
      obtain ⟨d, hd⟩ := hc (x 0 0) (x 0 1) (x 1 0) (x 1 1)
      refine sameDist_of_equiv (shiftEquiv d) fun r => funext fun w => ?_
      simp only [Gadget.obs_apply, h.wire_eq]
      exact (hd (r 0) w.1 w.2).symm
    intro x x' hx
    have hm : mask S x = mask S x' := by
      funext i j
      by_cases hj : j ∈ S i
      · simp [mask, hx i j hj]
      · simp [mask, hj]
    exact (key x).trans (hm ▸ (key x').symm)

/-- A gadget with two output shares computes the AND of the secrets if the formulas of the output
shares have this property. -/
theorem implements_and {G : Gadget (Fin 2) (Fin 1) 2 2 Bool (Fin 1 → Bool) W} {val : Val W}
    (h : IsVal G val)
    (hc : ∀ a₀ a₁ b₀ b₁ z, (val (G.out 0 0) a₀ a₁ b₀ b₁ z ^^ val (G.out 0 1) a₀ a₁ b₀ b₁ z) =
      ((a₀ ^^ a₁) && (b₀ ^^ b₁))) :
    Implements G (boolEncoding 2) (boolEncoding 2) (fun s _ => s 0 && s 1) := by
  intro x r k
  have e := hc (x 0 0) (x 0 1) (x 1 0) (x 1 1) (r 0)
  rw [← h.wire_eq, ← h.wire_eq] at e
  rw [Subsingleton.elim k 0]
  simpa [boolEncoding, Gadget.output] using e

end Masking.FirstOrder
