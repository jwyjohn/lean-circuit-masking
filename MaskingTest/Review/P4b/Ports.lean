/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.CompactProof

/-! # Input coverage for both prefix compositions -/

open Masking Masking.PINIConv Masking.PINIJoined

namespace MaskingTest.Review.P4b

private def unused : MaskedCircuit (wordSignature 2) (Fin 1) (Fin 1) 1 1 where
  inputCount := 1
  randCount := 1
  size := 0
  program := .empty
  src _ := .inl (0, 0)
  out _ _ := some (.input 0)

private theorem unused_ok : unused.WellFormed := fun _ _ => rfl

example : ¬ (prefixAfter unused unused_ok).Complete := by
  intro hc
  obtain ⟨i, hi⟩ := hc (.inr ⟨0, by decide⟩)
  change Fin 2 at i
  fin_cases i <;> cases hi

private theorem first_complete {n k : ℕ}
    {c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n}
    (h : (onFirst c).Complete) : c.Complete := by
  rintro (⟨i,j⟩ | q)
  · obtain ⟨a, ha⟩ := h (.inl (0, j))
    change Fin (c.inputCount + n) at a
    induction a using Fin.addCases with
    | left a =>
      refine ⟨a, ?_⟩
      rcases e : c.src a with ⟨l, b⟩ | b
      · simp [onFirst, e] at ha
        rw [Subsingleton.elim l i, ha]
      · simp [onFirst, e] at ha
    | right a => simp [onFirst] at ha
  · obtain ⟨a, ha⟩ := h (.inr q)
    change Fin (c.inputCount + n) at a
    induction a using Fin.addCases with
    | left a =>
      refine ⟨a, ?_⟩
      cases e : c.src a <;> simp [onFirst, e] at ha ⊢
      exact ha
    | right a => simp [onFirst] at ha

private theorem seq_complete {n k : ℕ}
    (d : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n)
    (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 2) n n) (w : c.WellFormed)
    (h : (seqCircuit d c w).Complete) : c.Complete := by
  change Function.Surjective (seqSrc d c) at h
  rintro (p | q)
  · obtain ⟨a, ha⟩ := h (.inl p)
    induction a using Fin.addCases with
    | left a =>
      refine ⟨a, ?_⟩
      cases e : c.src a <;> simp [seqSrc, e] at ha ⊢
      exact ha
    | right a => simp [seqSrc] at ha
  · obtain ⟨a, ha⟩ := h (.inr (Fin.castAdd d.randCount q))
    induction a using Fin.addCases with
    | left a =>
      refine ⟨a, ?_⟩
      cases e : c.src a <;> simp [seqSrc, e] at ha ⊢
      exact ha
    | right a =>
      simp only [seqSrc, Fin.addCases_right, Sum.inr.injEq] at ha
      have hv := congrArg Fin.val ha
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega

/-- The two compositions cover exactly the sources supplied by the unary circuit
and all newly added sources. -/
theorem complete_after_iff {n k : ℕ}
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (h : c.WellFormed) :
    ((prefixAfter c h).Complete ↔ c.Complete) ∧
    ((compactAfter c h).Complete ↔ c.Complete) := by
  have both (d : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n) :
      (seqCircuit d (onFirst c) (onFirst_wellFormed h)).Complete ↔ c.Complete :=
    ⟨fun hc => first_complete (seq_complete d _ _ hc),
      fun hc => seqCircuit_complete _ _ _ (onFirst_complete hc)⟩
  exact ⟨both (ksSecAdd n k), both (compactCore n k)⟩

end MaskingTest.Review.P4b
