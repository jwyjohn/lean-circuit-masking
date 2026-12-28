/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Foundations.Count
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# One probe on two Boolean shares

The diagonal of the Walsh spectrum is the transform of the conditional signed counts.
For a secret-independent bit, only the coefficient at the origin can be nonzero
on the diagonal. The criterion places no vanishing condition on other mask pairs.
-/

@[expose] public section

namespace Masking
namespace RandomFreeB2AAlt

variable {k : ℕ} {V : Type}

/-- A deterministic wire on two input words. -/
abbrev WireFn (k : ℕ) (V : Type) := BitVec k → BitVec k → V

/-- The first word is uniform. The XOR of the two words is the fixed secret. -/
def Independent [DecidableEq V] (f : WireFn k V) : Prop :=
  ∀ s t : BitVec k, SameDist (fun a => f a (a ^^^ s)) (fun a => f a (a ^^^ t))

/-- Exhaustive test of independence on finite output types. -/
instance Independent.decidable [DecidableEq V] [Fintype V] (f : WireFn k V) :
    Decidable (Independent f) := by
  unfold Independent
  infer_instance

/-- The sign of a Boolean value in the Walsh transform. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

/-- The character at mask `m` is the sign of the binary dot product. -/
def character (x m : BitVec k) : ℤ := ∏ i : Fin k, sign (x[i.val] && m[i.val])

/-- The unnormalised Walsh coefficient at the pair of masks `(u,v)`. -/
def walsh (f : WireFn k Bool) (u v : BitVec k) : ℤ :=
  ∑ a, ∑ b, sign (f a b) * (character a u * character b v)

private theorem character_comm (x m : BitVec k) : character x m = character m x := by
  simp [character, Bool.and_comm]

private theorem character_zero (x : BitVec k) : character x 0 = 1 := by
  simp [character, sign]

private theorem character_xor (x y m : BitVec k) :
    character (x ^^^ y) m = character x m * character y m := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [BitVec.getElem_xor]
  cases x[i.val] <;> cases y[i.val] <;> cases m[i.val] <;> rfl

private theorem character_sum {x : BitVec k} (hx : x ≠ 0) :
    ∑ m, character x m = 0 := by
  have hit : ∃ i : Fin k, x[i.val] = true := by
    by_contra! h
    apply hx
    ext i hi
    simpa using h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hit
  let d := BitVec.twoPow k i.val
  have hd : character x d = -1 := by
    unfold character
    rw [Finset.prod_eq_single i]
    · simp [d, hi, sign]
    · intro j _ hj
      simp [d, BitVec.getElem_twoPow, sign, show j.val ≠ i.val from mt Fin.ext hj]
    · simp
  have perm : Function.Bijective (d ^^^ ·) :=
    Function.Involutive.bijective (by intro z; simp [← BitVec.xor_assoc])
  have eq := Equiv.sum_comp (Equiv.ofBijective _ perm) (character x)
  change ∑ m, character x (d ^^^ m) = ∑ m, character x m at eq
  have step (m : BitVec k) : character x (d ^^^ m) = -character x m := by
    rw [character_comm, character_xor, character_comm d, hd, character_comm m, neg_one_mul]
  simp only [step, Finset.sum_neg_distrib] at eq
  omega

private def bias (g : BitVec k → Bool) : ℤ := ∑ a, sign (g a)

private theorem bias_counts (g : BitVec k → Bool) :
    bias g = (count g false : ℤ) - count g true := by
  have h (v : Bool) : (count g v : ℤ) = ∑ a, if g a = v then (1 : ℤ) else 0 := by
    simp [count]
  rw [h, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases g a <;> rfl

private theorem bias_eq_iff (g h : BitVec k → Bool) : bias g = bias h ↔ SameDist g h := by
  rw [bias_counts, bias_counts, sameDist_iff_count_eq]
  constructor
  · intro he v
    have hg := sum_count g
    have hh := sum_count h
    rw [Fintype.sum_bool] at hg hh
    cases v <;> omega
  · intro he
    rw [he, he]

private theorem diagonal (f : WireFn k Bool) (m : BitVec k) :
    walsh f m m = ∑ s, bias (fun a => f a (a ^^^ s)) * character s m := by
  simp only [bias, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun s a => sign (f a (a ^^^ s)) * character s m)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have perm : Function.Bijective (a ^^^ ·) :=
    Function.Involutive.bijective (by intro z; simp [← BitVec.xor_assoc])
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective _ perm) _ _ fun s => ?_
  change _ = sign (f a (a ^^^ s)) * (character a m * character (a ^^^ s) m)
  rw [← character_xor, ← BitVec.xor_assoc]
  simp

private theorem inversion (f : WireFn k Bool) (t : BitVec k) :
    ∑ m, walsh f m m * character t m =
      bias (fun a => f a (a ^^^ t)) * Fintype.card (BitVec k) := by
  simp only [diagonal, Finset.sum_mul, mul_assoc, ← character_xor]
  rw [Finset.sum_comm, Finset.sum_eq_single t]
  · simp [character, sign, mul_comm]
  · intro s _ hst
    rw [← Finset.mul_sum, character_sum (mt BitVec.xor_eq_zero_iff.mp hst), mul_zero]
  · simp

/-- A bit is independent exactly when the coefficient at each nonzero diagonal mask vanishes. -/
theorem independent_iff_walsh (f : WireFn k Bool) :
    Independent f ↔ ∀ m : BitVec k, m ≠ 0 → walsh f m m = 0 := by
  constructor
  · intro h m hm
    rw [diagonal]
    have he (s : BitVec k) := (bias_eq_iff _ _).mpr (h s 0)
    simp_rw [he, character_comm _ m]
    rw [← Finset.mul_sum, character_sum hm, mul_zero]
  · intro h s t
    apply (bias_eq_iff _ _).mp
    have hc : (Fintype.card (BitVec k) : ℤ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    apply mul_right_cancel₀ hc
    rw [← inversion, ← inversion]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = 0
    · rw [hm, character_zero, character_zero]
    · rw [h m hm, zero_mul, zero_mul]

end RandomFreeB2AAlt
end Masking
