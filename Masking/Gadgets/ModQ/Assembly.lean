/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.Execution
public import Masking.Gadgets.ModQ.Transfer
public import Masking.Gadgets.ModQ.MaskedMatrix
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.NodupEquivFin

/-!
# From programs to semantic gadgets

This file has the common tools for the circuits over `ZMod q`.

## Main definitions

* `Masking.ModQ.tabulateM`: compute one wire for each index of a list.
* `Masking.ModQ.pairList n`: the pairs `i < j`, in the sequence of the loops of the algorithms.
* `Masking.ModQ.randEquiv`: the bijection between the random values of a circuit and the random
  values of a semantic gadget, for an injective numbering.
* `Masking.ModQ.Carried G ε f`: the function `f` is the value of a wire of the gadget `G`.

## Main statements

* `Masking.ModQ.card_pair`: the number of pairs is `n * (n - 1) / 2`.
* `Masking.ModQ.refines_of_run`: a program that computes only wires of a semantic gadget gives a
  circuit that refines this gadget. There are two more conditions. The semantic gadget has a wire
  with the value zero. The output shares of the program are the output shares of the semantic
  gadget, in the same sequence and for the same bijection of the random values.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits MaskedMatrix

namespace ModQ

variable {q N n : ℕ}

/-! ### Loops -/

/-- Compute one wire for each index of the list `l`. -/
def tabulateM (f : Fin n → BuildM (modSignature q) N WireId) :
    List (Fin n) → BuildM (modSignature q) N (Fin n → WireId)
  | [] => pure fun _ => 0
  | i :: l => do
      let w ← f i
      let ys ← tabulateM f l
      pure (Function.update ys i w)

theorem run_tabulate (Φ : Fn q N → Prop) (f : Fin n → BuildM (modSignature q) N WireId)
    (F : Fin n → Fn q N) (g d : ℕ) (l : List (Fin n)) (s : State q N)
    (hf : ∀ i u g' d', Step Φ s u g' 0 d' →
      ∃ c t, f i u = (c, t) ∧ Step Φ u t g 0 d ∧ Has t c (F i)) :
    ∃ ys t, tabulateM f l s = (ys, t) ∧ Step Φ s t (l.length * g) 0 (l.length * d) ∧
      ∀ i ∈ l, Has t (ys i) (F i) := by
  induction l generalizing s with
  | nil => exact ⟨_, s, rfl, (Step.refl s).cast (by simp) rfl (by simp), by simp⟩
  | cons i l ih =>
    obtain ⟨c, u, eu, hu, hc⟩ := hf i s 0 0 (.refl s)
    obtain ⟨ys, t, et, ht, hy⟩ := ih u fun j v g' d' hv => hf j v _ _ (hu.trans hv)
    refine ⟨Function.update ys i c, t, ?_, (hu.trans ht).cast ?_ rfl ?_, ?_⟩
    · simp only [tabulateM, BuildM.bind_apply, BuildM.pure_apply, eu, et]
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    · intro j hj
      by_cases h : j = i
      · subst j
        rw [Function.update_self]
        exact hc.keep ht
      · rw [Function.update_of_ne h]
        exact hy j ((List.mem_cons.mp hj).resolve_left h)

/-! ### The numbering of the pairs -/

/-- The pairs `(i, j)` with `i < j`, in the sequence of the algorithms:
`i` is the index of the outer loop and `j` is the index of the inner loop. -/
def pairList (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter (i < ·)).map fun j => (i, j)

theorem mem_pairList {p : Fin n × Fin n} : p ∈ pairList n ↔ p.1 < p.2 := by
  obtain ⟨i, j⟩ := p
  simp [pairList]

theorem nodup_pairList (n : ℕ) : (pairList n).Nodup := by
  rw [pairList, List.nodup_flatMap]
  constructor
  · intro i _
    exact ((List.nodup_finRange n).filter _).map fun _ _ h => congrArg Prod.snd h
  · refine (List.nodup_finRange n).imp ?_
    intro i j hij p hi hj
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, _, h⟩ := List.mem_map.mp hj
    exact hij (congrArg Prod.fst h).symm

/-- The number of pairs, without a division. -/
theorem two_mul_card_pair (n : ℕ) : 2 * Fintype.card (Pair n) + n = n * n := by
  have hs : Fintype.card (Pair n) = Fintype.card {p : Fin n × Fin n // p.2 < p.1} :=
    Fintype.card_congr ((Equiv.prodComm _ _).subtypeEquiv fun _ => Iff.rfl)
  have hd : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n := by
    rw [Fintype.card_congr (β := Fin n)
      ⟨fun p => p.1.1, fun i => ⟨(i, i), rfl⟩,
        fun p => Subtype.ext (Prod.ext rfl p.2), fun _ => rfl⟩]
    exact Fintype.card_fin n
  have h₁ := Fintype.card_subtype_compl fun p : Fin n × Fin n => p.1 < p.2
  have h₂ : Fintype.card {p : Fin n × Fin n // ¬ p.1 < p.2} =
      Fintype.card {p : Fin n × Fin n // p.1 = p.2} +
        Fintype.card {p : Fin n × Fin n // p.2 < p.1} := by
    rw [← Fintype.card_subtype_or_disjoint]
    · exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => by
        rw [not_lt, le_iff_eq_or_lt, eq_comm])
    · rw [Pi.disjoint_iff]
      intro p
      rw [Prop.disjoint_iff]
      by_contra h
      have h := not_not.mp (by simpa using h)
      exact absurd h.1 (ne_of_gt h.2)
  have h₃ := Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 < p.2
  rw [Fintype.card_prod, Fintype.card_fin] at h₁ h₃
  rw [h₂, hd, ← hs] at h₁
  change Fintype.card (Pair n) ≤ n * n at h₃
  change n + Fintype.card (Pair n) = n * n - Fintype.card (Pair n) at h₁
  omega

theorem card_pair (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) / 2 := by
  have h := two_mul_card_pair n
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel]
    rw [Nat.mul_succ (n + 1) n] at h
    omega

theorem length_pairList (n : ℕ) : (pairList n).length = Fintype.card (Pair n) := by
  rw [← Fintype.card_fin (pairList n).length]
  refine Fintype.card_congr (((nodup_pairList n).getEquiv _).trans ?_)
  exact Equiv.subtypeEquivRight fun _ => mem_pairList

/-- The position of a pair. -/
def pairIdx (i j : Fin n) : ℕ := (pairList n).idxOf (i, j)

theorem pairIdx_lt {i j : Fin n} (h : i < j) : pairIdx i j < n * (n - 1) / 2 := by
  rw [← card_pair, ← length_pairList]
  exact List.idxOf_lt_length_of_mem (mem_pairList.mpr h)

theorem pairIdx_inj {p p' : Pair n} (h : pairIdx p.1.1 p.1.2 = pairIdx p'.1.1 p'.1.2) : p = p' :=
  Subtype.ext ((List.idxOf_inj (mem_pairList.mpr p.2)).mp h)

/-- Move the random values along an injective numbering. -/
noncomputable def randEquiv {I : Type} [Fintype I] {r : ℕ} (V : Type*) (idx : I → ℕ)
    (hlt : ∀ i, idx i < r) (hinj : Function.Injective idx) (hc : Fintype.card I = r) :
    (Fin r → V) ≃ (I → V) :=
  (Equiv.arrowCongr (Equiv.ofBijective (fun i => (⟨idx i, hlt i⟩ : Fin r))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hinj (congrArg Fin.val h), by rw [hc, Fintype.card_fin]⟩))
    (Equiv.refl V)).symm

section RandEquiv

variable {I : Type} [Fintype I] {r : ℕ} {V : Type*} {idx : I → ℕ}
  {hlt : ∀ i, idx i < r} {hinj : Function.Injective idx} {hc : Fintype.card I = r}

theorem randEquiv_apply (ρ : Fin r → V) (i : I) :
    randEquiv V idx hlt hinj hc ρ i = ρ ⟨idx i, hlt i⟩ := rfl

theorem exists_randEquiv (idx : I → ℕ) (hlt : ∀ i, idx i < r) (hinj : Function.Injective idx)
    (hc : Fintype.card I = r) (u : Fin r) : ∃ i, idx i = u.val := by
  have h := ((Fintype.bijective_iff_injective_and_card fun i => (⟨idx i, hlt i⟩ : Fin r)).mpr
    ⟨fun _ _ h => hinj (congrArg Fin.val h), by rw [hc, Fintype.card_fin]⟩).surjective u
  exact ⟨h.choose, congrArg Fin.val h.choose_spec⟩

end RandEquiv

/-! ### The refinement of a semantic gadget -/

section Refines

variable {m o r : ℕ} {R W : Type*}

/-- The function `f` is the value of a wire of the gadget `G`, after the bijection `ε` of the
random values. -/
def Carried (G : Gadget (Fin m) (Fin 1) n o (ZMod q) R W) (ε : (Fin r → ZMod q) ≃ R)
    (f : Fn q (m * n + r)) : Prop :=
  ∃ w, ∀ x ρ, f (inputs x ρ) = G.wire w x (ε ρ)

/-- Each circuit input is a wire of the semantic gadget. -/
theorem covered_inputs {G : Gadget (Fin m) (Fin 1) n o (ZMod q) R W}
    {ε : (Fin r → ZMod q) ≃ R} (hs : ∀ i j, ∃ w, ∀ x ρ, G.wire w x ρ = x i j)
    (hr : ∀ u, ∃ w, ∀ x ρ, G.wire w x (ε ρ) = ρ u) :
    Covered (BuildState.empty (modSignature q) (m * n + r)) (Carried G ε) := by
  refine covered_empty fun a ha => ?_
  rcases input_cases (q := q) ha with ⟨i, j, h⟩ | ⟨u, h⟩
  · obtain ⟨w, hw⟩ := hs i j
    exact ⟨w, fun x ρ => (h x ρ).trans (hw x (ε ρ)).symm⟩
  · obtain ⟨w, hw⟩ := hr u
    exact ⟨w, fun x ρ => (h x ρ).trans (hw x ρ).symm⟩

/-- Let a program compute only wires of a semantic gadget (`hcov`), and let this gadget have a wire
with the value zero (`h0`). Let output share `j` of the program be output share `j` of the gadget,
for the same bijection of the random values (`hout`). Then the circuit refines the gadget. -/
theorem refines_of_run {body : BuildM (modSignature q) (m * n + r) (List (List WireId))}
    {ys : Fin o → WireId} {t : State q (m * n + r)} (e : body.run' = ([List.ofFn ys], t))
    (G : Gadget (Fin m) (Fin 1) n o (ZMod q) R W) (ε : (Fin r → ZMod q) ≃ R)
    (h0 : ∃ w, ∀ x ρ, G.wire w x ρ = 0) (hcov : Covered t (Carried G ε))
    (hout : ∀ x ρ j, valAt t (inputs x ρ) (ys j) = G.output x (ε ρ) 0 j) :
    ((MaskedCircuit.build m n o 1 r body).toGadget (modInterp q)).Refines G ε where
  wire w := by
    rcases wire_cases e w with rfl | ⟨a, ha, h⟩
    · obtain ⟨w, hw⟩ := h0
      exact ⟨w, fun x ρ => (hw x (ε ρ)).symm⟩
    · obtain ⟨w, hw⟩ := hcov a ha
      exact ⟨w, fun x ρ => (h x ρ).trans (hw x ρ)⟩
  out i j x ρ := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (output_val e x ρ 0 j).trans (hout x ρ j)

end Refines

end ModQ

end Masking
