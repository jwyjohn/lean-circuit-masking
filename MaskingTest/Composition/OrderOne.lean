/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Exhaustive checks of the networks for the order one

This file is not a part of the default build. Use `lake build MaskingTest.Composition.OrderOne`.
Each `#guard` is an evaluation by the compiler. It is not a proof.

The decision procedure of `IsNI` goes through all sets of wires. This is too slow for a network with
more than 20 wires. For the order one, a set with one wire is sufficient. The conditions `NI1` and
`PINI1` examine these sets only. The theorems `isNI_one_of_ni1` and `ni1_of_isNI_one` show that
`NI1` is equivalent to NI for the order one. The theorems `isPINI_one_of_pini1` and
`pini1_of_isPINI_one` show that `PINI1` is equivalent to PINI for the order one. Thus a negative
check of `NI1` or `PINI1` is also a check that the network does not have the notion.

The checks of the network with three inputs are in `MaskingTest.Composition.OrderOneSumNI` and
`MaskingTest.Composition.OrderOneSumPINI`.
-/

namespace MaskingTest.Composition

open Masking Masking.Network

variable {ι κ V R W : Type} {n : ℕ}

/-- Each wire is simulatable from at most one share of each input. -/
def NI1 [Fintype R] [DecidableEq V] (G : Gadget ι κ n n V R W) : Prop :=
  ∀ w, ∃ s : ι → Option (Fin n), Simulatable (G.wire w) fun i => (s i).toFinset

/-- Each wire is simulatable from at most one share index. The output shares with the index `j` are
simulatable from the input shares with the index `j`. -/
def PINI1 [Fintype κ] [Fintype R] [DecidableEq V] [DecidableEq W]
    (G : Gadget ι κ n n V R W) : Prop :=
  (∀ w, ∃ b : Option (Fin n), Simulatable (G.wire w) fun _ => b.toFinset) ∧
    ∀ j, Simulatable (G.obs (G.outWiresAt {j})) fun _ => {j}

/-- Keep the shares in `S` and replace the other shares with a default value. -/
def maskOutside [Inhabited V] (S : ι → Finset (Fin n)) (x : ι → Fin n → V) : ι → Fin n → V :=
  fun i j => if j ∈ S i then x i j else default

/-- A faster test for simulation. The definition of `Simulatable` compares all pairs of inputs.
It is sufficient to compare each input `x` with `maskOutside S x`. -/
theorem simulatable_iff_maskOutside {Ω : Type} [Inhabited V] [Fintype R] [DecidableEq Ω]
    (obs : (ι → Fin n → V) → R → Ω) (S : ι → Finset (Fin n)) :
    Simulatable obs S ↔ ∀ x, SameDist (obs x) (obs (maskOutside S x)) := by
  constructor
  · intro h x
    exact h _ _ fun i j hj => by simp [maskOutside, hj]
  · intro h x x' hx v
    have he : maskOutside S x = maskOutside S x' := by
      funext i j
      by_cases hj : j ∈ S i
      · simp [maskOutside, hj, hx i j hj]
      · simp [maskOutside, hj]
    rw [(h x).count_eq v, (h x').count_eq v, he]

section

variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Inhabited V]
variable [Fintype R] [Fintype W]

/-- The decision procedure uses the faster test. -/
instance (G : Gadget ι κ n n V R W) : Decidable (NI1 G) :=
  decidable_of_iff (∀ w, ∃ s : ι → Option (Fin n), ∀ x,
      SameDist (G.wire w x) (G.wire w (maskOutside (fun i => (s i).toFinset) x)))
    (forall_congr' fun _ => exists_congr fun _ => (simulatable_iff_maskOutside _ _).symm)

/-- The decision procedure uses the faster test. -/
instance [Fintype κ] [DecidableEq W] (G : Gadget ι κ n n V R W) : Decidable (PINI1 G) :=
  decidable_of_iff ((∀ w, ∃ b : Option (Fin n), ∀ x,
      SameDist (G.wire w x) (G.wire w (maskOutside (fun _ => b.toFinset) x))) ∧
      ∀ j, ∀ x, SameDist (G.obs (G.outWiresAt {j}) x)
        (G.obs (G.outWiresAt {j}) (maskOutside (fun _ => {j}) x)))
    (and_congr
      (forall_congr' fun _ => exists_congr fun _ => (simulatable_iff_maskOutside _ _).symm)
      (forall_congr' fun _ => (simulatable_iff_maskOutside _ _).symm))

end

theorem card_toFinset_le_one {α : Type} (o : Option α) : o.toFinset.card ≤ 1 := by
  cases o <;> simp

/-- The observation of one wire. -/
theorem simulatable_obs_singleton [Fintype R] [DecidableEq V] {G : Gadget ι κ n n V R W} {w : W}
    {S : ι → Finset (Fin n)} (h : Simulatable (G.wire w) S) : Simulatable (G.obs {w}) S := by
  have he : G.obs {w} = fun x r (_ : ({w} : Finset W)) => G.wire w x r := by
    funext x r v
    exact congrArg (fun z => G.wire z x r) (Finset.mem_singleton.mp v.property)
  rw [he]
  exact h.comp fun y _ => y

/-- The check of single wires gives NI for the order one. -/
theorem isNI_one_of_ni1 [Fintype R] [DecidableEq V] [DecidableEq W] {G : Gadget ι κ n n V R W}
    (h : NI1 G) : IsNI G 1 := by
  intro P hP
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hP with hc | hc
  · exact isNI_zero G P hc.le
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
    obtain ⟨s, hs⟩ := h w
    exact ⟨_, fun i => by simpa using card_toFinset_le_one (s i), simulatable_obs_singleton hs⟩

/-- A set with at most one element is a part of the set of an `Option`. -/
theorem exists_subset_toFinset {α : Type} {S : Finset α} (hc : S.card ≤ 1) :
    ∃ o : Option α, S ⊆ o.toFinset := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · exact ⟨none, by rw [Finset.card_eq_zero.mp h0]; simp⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    exact ⟨some a, by rw [ha]; simp⟩

/-- NI for the order one gives the check of single wires. -/
theorem ni1_of_isNI_one [Fintype R] [DecidableEq V] {G : Gadget ι κ n n V R W}
    (h : IsNI G 1) : NI1 G := by
  intro w
  obtain ⟨S, hS, hs⟩ := h {w} (by simp)
  choose o ho using fun i => exists_subset_toFinset ((hS i).trans (by simp))
  exact ⟨o, (hs.comp fun y => y ⟨w, Finset.mem_singleton_self w⟩).mono ho⟩

/-- The check of single wires and of single share indices gives PINI for the order one. -/
theorem isPINI_one_of_pini1 [Fintype κ] [Fintype R] [DecidableEq V] [DecidableEq W]
    {G : Gadget ι κ n n V R W} (h : PINI1 G) : IsPINI G 1 := by
  intro P A hP
  rcases Nat.eq_zero_or_pos A.card with hA | hA
  · have hA := Finset.card_eq_zero.mp hA
    subst hA
    have he : P ∪ G.outWiresAt ∅ ⊆ P := by simp [Gadget.outWiresAt, Gadget.outWires]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((Nat.le_add_right _ _).trans hP) with hc | hc
    · obtain ⟨S, hS, hs⟩ := isNI_zero G P hc.le
      refine ⟨∅, by simp, (hs.mono fun i => ?_).restrict_obs he⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp ((hS i).trans hc.le))]
      exact Finset.empty_subset _
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
      obtain ⟨b, hb⟩ := h.1 w
      exact ⟨b.toFinset, by simpa using card_toFinset_le_one b,
        ((simulatable_obs_singleton hb).mono fun _ =>
          Finset.subset_union_right).restrict_obs he⟩
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
    have hp : P = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hp
    exact ⟨∅, by simp, ((h.2 j).mono fun _ => Finset.subset_union_left).restrict_obs
      (Finset.union_subset (Finset.empty_subset _) (Finset.Subset.refl _))⟩

/-- PINI for the order one gives the check of single wires and of single share indices. -/
theorem pini1_of_isPINI_one [Fintype κ] [Fintype R] [DecidableEq V] [DecidableEq W]
    {G : Gadget ι κ n n V R W} (h : IsPINI G 1) : PINI1 G := by
  refine ⟨fun w => ?_, fun j => ?_⟩
  · obtain ⟨B, hB, hs⟩ := h {w} ∅ (by simp)
    obtain ⟨o, ho⟩ := exists_subset_toFinset (hB.trans (by simp))
    exact ⟨o, (hs.comp fun y =>
      y ⟨w, Finset.mem_union_left _ (Finset.mem_singleton_self w)⟩).mono fun _ =>
        Finset.union_subset (Finset.empty_subset _) ho⟩
  · obtain ⟨B, hB, hs⟩ := h ∅ {j} (by simp)
    have hB : B = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hB)
    subst hB
    exact (hs.mono fun _ => Finset.union_subset (Finset.Subset.refl _)
      (Finset.empty_subset _)).restrict_obs Finset.subset_union_right

/-! ### Networks that have the notion -/

#guard decide (NI1 (squareRefresh 2 1).toGadget)
-- This is a separate check. The theorem `IsSNI.refresh_mul_isPINI` does not apply directly:
-- `squareRefresh` refreshes the second operand, and this check examines all outputs of the network.
#guard decide (PINI1 (squareRefresh 2 1).toGadget)

/-! ### Networks that do not have the notion -/

-- The ISW multiplication of a sharing with itself is not NI. Its cell is NI.
#guard !decide (NI1 (squareIsw 2 1).toGadget)
#guard decide (NI1 (wordCell (iswMul 2 1)).gadget)
-- The network with the two outputs of `swapCell` is not NI. Its cells are NI.
#guard !decide (NI1 swapXor.toGadget)
#guard decide (NI1 swapCell.gadget) && decide (NI1 xorCell.gadget)
-- The ISW cell is not PINI, and its product of a sharing with itself is not PINI. The library also
-- has proofs: `iswMul_not_isPINI`, and `squareIsw_not_isNI` with `IsPINI.isNI`.
#guard !decide (PINI1 (wordCell (iswMul 2 1)).gadget)
#guard !decide (PINI1 (squareIsw 2 1).toGadget)

end MaskingTest.Composition
