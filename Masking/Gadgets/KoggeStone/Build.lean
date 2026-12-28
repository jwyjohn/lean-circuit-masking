/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution

/-!
# Lemmas about builder programs for each signature

The conversions with the Kogge-Stone recursion and the conversions with tables use these lemmas.

## Main definitions

* `Masking.BuildM.OpCount pred f m`: when the builder `f` ends without an error, it adds exactly `m`
  gates whose operation satisfies `pred`.

## Main statements

* `Masking.BuildM.bind_eq`: run the first part of a program, then the rest.
* `Masking.BuildM.OpCount.build`: the number of these gates in the circuit.
* `Masking.weightedSize_add_countOps`: the cost of a program when one kind of gate has the price `L`
  and each other gate has the price 1.

## Implementation notes

A builder that ends with the flag `ok = true` added each gate of the program. Thus a count of the
gates of one kind does not need the values of the wires.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

namespace BuildM

variable {σ : Signature.{0}} {N : ℕ} {α β : Type}

/-- Run the first part of a program, then the rest. In contrast to `BuildM.bind_apply`, this form
does not duplicate the first part. Thus the check of a long sequence stays fast. -/
theorem bind_eq {f : BuildM σ N α} {g : α → BuildM σ N β} {s t : BuildState σ N} {a : α}
    {r : β × BuildState σ N} (h : f s = (a, t)) (h' : g a t = r) : (f >>= g) s = r := by
  rw [bind_apply, h]
  exact h'

/-- When the builder `f` ends without an error, there was no error before, and `f` adds exactly `m`
gates whose operation satisfies `pred`. -/
def OpCount (pred : σ.Op → Bool) (f : BuildM σ N α) (m : ℕ) : Prop :=
  ∀ s, (f s).2.ok = true → s.ok = true ∧
    countOps (f s).2.program pred = countOps s.program pred + m

namespace OpCount

variable {pred : σ.Op → Bool} {f : BuildM σ N α} {m m' : ℕ}

/-- Change the form of the count. -/
theorem cast (h : OpCount pred f m) (e : m = m') : OpCount pred f m' := e ▸ h

/-- A program without gates. -/
theorem pure (a : α) : OpCount pred (Pure.pure a : BuildM σ N α) 0 := fun _ h => ⟨h, rfl⟩

/-- Two parts of a program: the sum of the counts. -/
theorem bind {g : α → BuildM σ N β} (h : OpCount pred f m) (h' : ∀ a, OpCount pred (g a) m') :
    OpCount pred (f >>= g) (m + m') := by
  intro s hs
  obtain ⟨h₁, e₁⟩ := h' (f s).1 (f s).2 hs
  obtain ⟨h₂, e₂⟩ := h s h₁
  exact ⟨h₂, by rw [bind_apply, e₁, e₂, Nat.add_assoc]⟩

/-- The declaration of a random input adds no gate. -/
theorem freshRand (base : ℕ) : OpCount pred (Masking.freshRand (σ := σ) (inputCount := N) base) 0 :=
  fun _ h => ⟨h, rfl⟩

/-- One gate. -/
theorem emitL (op : σ.Op) (args : List WireId) :
    OpCount pred (Masking.emitL (inputCount := N) op args) (if pred op then 1 else 0) := by
  intro s hs
  unfold Masking.emitL at hs ⊢
  by_cases hl : args.length = σ.Arity op
  · rw [ite_eq_left hl] at hs ⊢
    unfold emit at hs ⊢
    by_cases hv : ∀ i : Fin (σ.Arity op), (resolve N s.size (args.getD i.val 0)).isSome
    · rw [dite_eq_left hv] at hs ⊢
      exact ⟨hs, countOps_gate _ _ _⟩
    · rw [dite_eq_right hv] at hs
      exact absurd hs (by simp)
  · rw [ite_eq_right hl] at hs
    exact absurd hs (by simp)

/-- The same program for each element of a list. -/
theorem mapM {g : α → BuildM σ N β} (h : ∀ a, OpCount pred (g a) m) (xs : List α) :
    OpCount pred (xs.mapM g) (xs.length * m) := by
  induction xs with
  | nil => exact (pure []).cast (Nat.zero_mul m).symm
  | cons a xs ih =>
    rw [List.mapM_cons]
    refine ((h a).bind fun b => ih.bind fun bs => pure (b :: bs)).cast ?_
    rw [List.length_cons, Nat.succ_mul, Nat.add_zero, Nat.add_comm]

/-- The number of the gates in the circuit. -/
theorem build {p q nI nO r : ℕ} {body : BuildM σ (p * nI + r) (List (List WireId))}
    (h : OpCount pred body m) (hok : body.run'.2.ok = true) :
    (MaskedCircuit.build p nI nO q r body).countOps pred = m :=
  (h _ hok).2.trans (Nat.zero_add m)

end OpCount

end BuildM

/-- The cost of a program when the gates that satisfy `pred` have the price `L` and all other gates
have the price 1. The statement has no subtraction. -/
theorem weightedSize_add_countOps {σ : Signature.{0}} {n g : ℕ} (p : Program σ n g)
    (pred : σ.Op → Bool) (L : ℕ) :
    weightedSize p (fun op => if pred op then L else 1) + countOps p pred =
      g + L * countOps p pred := by
  induction p with
  | empty => rfl
  | gate q line ih =>
    rw [weightedSize_gate, countOps_gate]
    by_cases h : pred line.op = true
    · rw [ite_eq_left h, ite_eq_left h, Nat.mul_succ]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
      simp only [Nat.add_zero]
      omega

end Masking
