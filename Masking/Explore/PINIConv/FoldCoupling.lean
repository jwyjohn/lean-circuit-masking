/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectB2AProgram

/-!
# Matching one row of the final refresh

Charge a probe of the accumulating row to the last share. In its presence
keep the tape fixed. Otherwise translate the masks to match the complete
prefix. Any directly observed mask has zero translation.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open Word BCZ Coron CGV

variable {k N base n : ℕ} {s u : Word.State k N} {xs ys : List WireId}

/-- The first n shares of a refreshed list of length n + 1. -/
def front (x : Words (n + 1) k) (ρ : Words n k) : Words n k :=
  fun i => x i.castSucc ^^^ ρ i

/-- Conditions for one observed row. Its last index denotes the accumulator. -/
def Match (i : Fin (n + 1)) (x y : Words (n + 1) k) (ρ σ : Words n k) : Prop :=
  x i = y i ∧ (i = Fin.last n → ρ = σ) ∧ ∀ j : Fin n, i = j.castSucc → ρ j = σ j

/-- Equality on a selected set of shares and on the XOR. -/
def Agree (S : Finset (Fin n)) (x y : Words n k) : Prop :=
  xorSum x = xorSum y ∧ ∀ i ∈ S, x i = y i

/-- Each gate or random port of one row has a sufficient matching condition. -/
theorem label (hu : Step s u (2 * n) n 0) (hr : base + s.nextRand + n ≤ N)
    (tr : LastTrace s u base n xs ys) (j : WireId) :
    ∃ i : Fin (n + 1), Region base s u j → ∀ x y,
      Match i (ports (n + 1) s xs x) (ports (n + 1) s xs y)
        (masks n base s x) (masks n base s y) → valAt u x j = valAt u y j := by
  by_cases hj : Region base s u j
  · rcases region_cases hu hj with ⟨lo, hi⟩ | ⟨i, rfl⟩
    · rcases tr.gate j lo hi with ⟨i, e⟩ | e
      · refine ⟨i.castSucc, fun _ x y h => ?_⟩
        rw [e, e]
        exact congrArg₂ (· ^^^ ·) h.1 (h.2.2 i rfl)
      · exact ⟨Fin.last n, fun _ x y h => e x y h.1 (h.2.1 rfl)⟩
    · have hi : base + s.nextRand + i.val < N + s.size := by omega
      exact ⟨i.castSucc, fun _ x y h => (hu.old _ _ hi).trans
        ((h.2.2 i rfl).trans (hu.old _ _ hi).symm)⟩
  exact ⟨0, fun h => (hj h).elim⟩

/-- A probe of the accumulator requires the last share. All other probes
permit a translation that makes the two remaining prefixes identical. -/
theorem match_front (A : Finset (Fin (n + 1))) (S : Finset (Fin n)) (k : ℕ) :
    ∃ T : Finset (Fin (n + 1)), T.card ≤ A.card + S.card ∧
      ∀ x y : Words (n + 1) k, Agree T x y → ∃ d : Equiv.Perm (Words n k), ∀ ρ,
        (∀ i ∈ A, Match i x y ρ (d ρ)) ∧ Agree S (front x ρ) (front y (d ρ)) := by
  by_cases h : Fin.last n ∈ A
  · refine ⟨A ∪ S.image Fin.castSucc, (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _), fun x y e => ⟨Equiv.refl _, fun ρ =>
      ⟨fun i hi => ⟨e.2 _ (Finset.mem_union_left _ hi), fun _ => rfl, fun _ _ => rfl⟩,
        ?_, fun i hi => ?_⟩⟩⟩
    · have t := e.1
      rw [xorSum_castSucc, xorSum_castSucc y, e.2 _ (Finset.mem_union_left _ h)] at t
      have q : xorSum (fun i : Fin n => x i.castSucc) = xorSum (fun i : Fin n => y i.castSucc) := by
        simpa using congrArg (· ^^^ y (Fin.last n)) t
      unfold front
      rw [xorSum_xor, xorSum_xor, q]
      rfl
    exact congrArg (· ^^^ ρ i) (e.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  refine ⟨A, Nat.le_add_right _ _, fun x y e =>
    ⟨shift (fun i : Fin n => x i.castSucc ^^^ y i.castSucc), fun ρ => ⟨?_, ?_⟩⟩⟩
  · intro i hi
    refine ⟨e.2 _ hi, fun he => (h (he ▸ hi)).elim, fun j hj => ?_⟩
    rw [shift_apply, e.2 _ (hj ▸ hi)]
    simp
  · have eq : front x ρ = front y (shift (fun i : Fin n => x i.castSucc ^^^ y i.castSucc) ρ) := by
      funext i
      simp only [front, shift_apply]
      rw [BitVec.xor_comm (x i.castSucc) (y i.castSucc),
        BitVec.xor_comm (ρ i) (y i.castSucc ^^^ x i.castSucc)]
      simp [← BitVec.xor_assoc]
    rw [eq]
    exact ⟨rfl, fun _ _ => rfl⟩

/-- Reading the prefix after the last-row update gives the pointwise masked words. -/
theorem read_front (tr : LastTrace s u base n xs ys) (ly : ys.length = n + 1) (x : Words N k) :
    ports n u (ys.take n) x = front (ports (n + 1) s xs x) (masks n base s x) := by
  funext i
  have hl : i.val < (ys.take n).length := by rw [List.length_take]; omega
  change valAt u x ((ys.take n).getD i.val 0) = _
  rw [← List.getElem_eq_getD (h := hl), List.getElem_take, List.getElem_eq_getD]
  exact tr.item x i

end Masking.PINIConv.Direct
