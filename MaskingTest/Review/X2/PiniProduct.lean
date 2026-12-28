/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Review.X2.Uniform

/-!
# Uniformity from PINI for an additive product

Change the inputs at two different positions. Return to the initial input in two more
steps. The second difference of the product gives an arbitrary shift in one tail position.
-/

namespace MaskingTest.Review.X2

open Masking

variable {d : ℕ} {F R W : Type} [CommRing F] [DecidableEq F] [Fintype R] [DecidableEq W]

private abbrev Args (d : ℕ) (F : Type) := Fin 2 → Fin (d+1) → F

private def total (x : Args d F) := (∑ i, x 0 i) * ∑ i, x 1 i

variable (G : Gadget (Fin 2) (Fin 1) (d+1) (d+1) F R W)
    (ok : Implements G (addEncoding (d+1) F) (addEncoding (d+1) F) (fun s _ => s 0 * s 1))
    (pini : IsPINI G d)

include ok pini

private theorem move_one (x y : Args d F) (i : Fin (d+1))
    (h : ∀ u j, j ≠ i → x u j = y u j) :
    ∃ e : R ≃ R, ∀ r j, G.output y (e r) 0 j = G.output x r 0 j +
      (if j = i then total y - total x else 0) := by
  let A := Finset.univ.erase i
  obtain ⟨B, hb, hs⟩ := pini ∅ A (by simp [A, Finset.card_erase_of_mem])
  have eb : B = ∅ := Finset.card_eq_zero.mp (by simpa using hb)
  rw [eb, Finset.union_empty, Finset.empty_union] at hs
  obtain ⟨e, he⟩ := (hs x y (fun u j hj => h u j (Finset.mem_erase.mp hj).1)).exists_equiv
  refine ⟨e, ?_⟩
  intro r
  have off (j : Fin (d+1)) (hj : j ≠ i) : G.output y (e r) 0 j = G.output x r 0 j := by
    have hout : G.out 0 j ∈ G.outWiresAt A := Finset.mem_image.mpr
      ⟨(0,j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
        ⟨hj, Finset.mem_univ _⟩⟩, rfl⟩
    exact congrFun (he r) ⟨_, hout⟩
  intro j
  by_cases hj : j = i
  · subst j
    have rest : (∑ l ∈ A, G.output y (e r) 0 l) = ∑ l ∈ A, G.output x r 0 l :=
      Finset.sum_congr rfl fun l hl => off l (Finset.mem_erase.mp hl).1
    have value (z : Args d F) (s : R) :
        total z = G.output z s 0 i + ∑ l ∈ A, G.output z s 0 l :=
      (ok z s 0).symm.trans (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [ite_eq_left rfl, value y (e r), value x r, rest]
    ring
  · rw [ite_eq_right hj, add_zero, off j hj]

private theorem move_tail (x : Args d F) (j : Fin d) (δ : F) :
    ∃ e : R ≃ R, ∀ r (l : Fin d), G.output x (e r) 0 l.succ =
      G.output x r 0 l.succ + (if l = j then δ else 0) := by
  let a (l : Fin (d+1)) := x 0 l + if l = 0 then δ else 0
  let b (l : Fin (d+1)) := x 1 l + if l = j.succ then 1 else 0
  let y : Args d F := ![a, x 1]
  let z : Args d F := ![a, b]
  let u : Args d F := ![x 0, b]
  obtain ⟨e₁, h₁⟩ := move_one G ok pini x y 0 (by
    intro t l hl; fin_cases t <;> simp [y, a, hl])
  obtain ⟨e₂, h₂⟩ := move_one G ok pini y z j.succ (by
    intro t l hl; fin_cases t <;> simp [y, z, b, hl])
  obtain ⟨e₃, h₃⟩ := move_one G ok pini z u 0 (by
    intro t l hl; fin_cases t <;> simp [z, u, a, hl])
  obtain ⟨e₄, h₄⟩ := move_one G ok pini u x j.succ (by
    intro t l hl; fin_cases t <;> simp [u, b, hl])
  have mixed : total z - total y + (total x - total u) = δ := by
    simp [total, y, z, u, a, b, Finset.sum_add_distrib]
    ring
  refine ⟨((e₁.trans e₂).trans e₃).trans e₄, ?_⟩
  intro r l
  simp only [Equiv.trans_apply]
  rw [h₄, h₃, h₂, h₁]
  by_cases hl : l = j
  · simp [hl, add_assoc, mixed]
  · simp [hl]

variable [Fintype F]

/-- For fixed inputs every tuple of the last d shares has the same count. -/
theorem pini_product_uniform (x : Fin 2 → Fin (d+1) → F) :
    IsUniform (fun r (i : Fin d) => G.output x r 0 i.succ) := by
  let obs (r : R) (i : Fin d) := G.output x r 0 i.succ
  have hc (v w : Fin d → F) : count obs v = count obs w := by
    apply constant_of_coordinate
    intro a b j hab
    obtain ⟨e, he⟩ := move_tail G ok pini x j (b j - a j)
    rw [← count_comp_equiv e obs b]
    unfold count
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro r _
    change obs r = a ↔ obs (e r) = b
    rw [funext_iff, funext_iff]
    apply forall_congr'
    intro i
    unfold obs
    rw [he]
    by_cases hi : i = j
    · subst i
      rw [ite_eq_left rfl, ← add_sub_assoc, sub_eq_iff_eq_add, add_comm (b j) (a j),
        add_right_cancel_iff]
    · simp [hi, hab i hi]
  intro v
  change count obs v * _ = _
  calc
    _ = ∑ _ : Fin d → F, count obs v := by simp [Nat.mul_comm]
    _ = ∑ w, count obs w := Finset.sum_congr rfl fun w _ => hc _ w
    _ = _ := sum_count obs

/-- The required sample count is divisible by the cardinality of the tail space. -/
theorem pini_product_dvd : Fintype.card F ^ d ∣ Fintype.card R := by
  have h := pini_product_uniform G ok pini 0 0
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact ⟨_, h.symm.trans (Nat.mul_comm _ _)⟩

end MaskingTest.Review.X2
