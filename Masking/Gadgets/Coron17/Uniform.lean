/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations
public import Masking.Gadgets.Mult

/-!
# Uniform output sharings

This file has a general statement about gadgets that are correct and `(n - 1)`-SNI, where `n` is
the number of output shares. The statement is for each fixed input sharing. If the random values
are uniform, then the output sharing is uniform on the set of all sharings of the output secret.

## Main definitions

* `Masking.Encoding.IsCancellative`: the secret and all shares but one determine the last share.

## Main statements

* `Masking.xorEncoding_isCancellative`, `Masking.addEncoding_isCancellative`: the two standard
  encodings have this property.
* `Masking.IsSNI.isUniform_output`: the output sharing of the gadget is uniform.

## Implementation notes

The proof compares the counts of two sharings `y` and `y'` that are different at one index `i`
only. The gadget is `(n - 1)`-SNI. Thus the joint distribution of the output shares at the other
`n - 1` indices does not depend on the input. Correctness gives the share at the index `i`.
Thus the count of `y` for an input with the secret of `y` is equal to the count of `y'` for an
input with the secret of `y'`. A sequence of such changes connects each two sharings.

The statement needs an input for each output secret. The conversions have this property, because
they keep the secret.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI n : ℕ} {V R W : Type*}

/-- The secret and all shares but one determine the last share: two sharings of one secret that
agree at each index `j ≠ i` are equal. -/
def Encoding.IsCancellative (enc : Encoding n V) : Prop :=
  ∀ (y z : Fin n → V) (i : Fin n), (∀ j, j ≠ i → y j = z j) → enc.decode y = enc.decode z → y = z

/-- Boolean masking is cancellative. -/
theorem xorEncoding_isCancellative (n k : ℕ) : (xorEncoding n k).IsCancellative := by
  intro y z i h hd
  have e : (fun j => y j ^^^ z j) = fun j => if j = i then y i ^^^ z i else 0 := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, h j hj]
  have hx : y i ^^^ z i = 0 := by
    rw [← ISW.xorSum_single i (y i ^^^ z i), ← e, xorSum_xor]
    exact BitVec.xor_eq_zero_iff.mpr hd
  funext j
  by_cases hj : j = i
  · exact hj ▸ BitVec.xor_eq_zero_iff.mp hx
  · exact h j hj

/-- Arithmetic masking in an additive group is cancellative. -/
theorem addEncoding_isCancellative (n : ℕ) (V : Type*) [AddCommGroup V] :
    (addEncoding n V).IsCancellative := by
  intro y z i h hd
  have hs : ∑ j, (y j - z j) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hd
  rw [Finset.sum_eq_single i (fun j _ hj => sub_eq_zero.mpr (h j hj))
    (fun hi => absurd (Finset.mem_univ i) hi)] at hs
  funext j
  by_cases hj : j = i
  · exact hj ▸ sub_eq_zero.mp hs
  · exact h j hj

section

variable [Fintype R] [DecidableEq V] [DecidableEq W]
variable {G : Gadget ι κ nI n V R W} {encIn : Encoding nI V} {encOut : Encoding n V}
variable {f : (ι → V) → κ → V}

/-- Two sharings that are different at one index have the same count. Each count is for an input
with the correct secret. -/
private theorem count_step (h : IsSNI G (n - 1)) (hc : Implements G encIn encOut f)
    (ho : encOut.IsCancellative) (k : κ) (i : Fin n) {x x' : ι → Fin nI → V} {y y' : Fin n → V}
    (hy : ∀ j, j ≠ i → y j = y' j) (hx : encOut.decode y = f (fun a => encIn.decode (x a)) k)
    (hx' : encOut.decode y' = f (fun a => encIn.decode (x' a)) k) :
    count (fun r => G.output x r k) y = count (fun r => G.output x' r k) y' := by
  let O : Finset (κ × Fin n) :=
    (Finset.univ.erase i).map ⟨fun j => (k, j), fun _ _ e => (Prod.mk.inj e).2⟩
  have hO : O.card ≤ n - 1 := by simp [O]
  obtain ⟨e, he⟩ := (h.simulatable_outputs O hO x x'
    fun _ j hj => absurd hj (Finset.notMem_empty j)).exists_equiv
  have agree (r : R) (j : Fin n) (hj : j ≠ i) : G.output x' (e r) k j = G.output x r k j :=
    congrFun (he r) ⟨G.out k j, Finset.mem_image.mpr ⟨(k, j), Finset.mem_map.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩, rfl⟩⟩
  refine Finset.card_equiv e fun r => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hr
    refine ho _ _ i (fun j hj => ?_) ((hc x' (e r) k).trans hx'.symm)
    rw [agree r j hj, ← hy j hj, ← hr]
  · intro hr
    refine ho _ _ i (fun j hj => ?_) ((hc x r k).trans hx.symm)
    rw [← agree r j hj, hy j hj, ← hr]

/-- All sharings have the same count. Each count is for an input with the correct secret. -/
private theorem count_all (h : IsSNI G (n - 1)) (hc : Implements G encIn encOut f)
    (ho : encOut.IsCancellative) (k : κ) (hn : 0 < n)
    (hs : ∀ s, ∃ x : ι → Fin nI → V, f (fun a => encIn.decode (x a)) k = s)
    {x x' : ι → Fin nI → V} {y y' : Fin n → V}
    (hx : encOut.decode y = f (fun a => encIn.decode (x a)) k)
    (hx' : encOut.decode y' = f (fun a => encIn.decode (x' a)) k) :
    count (fun r => G.output x r k) y = count (fun r => G.output x' r k) y' := by
  choose g hg using hs
  let c (z : Fin n → V) : ℕ := count (fun r => G.output (g (encOut.decode z)) r k) z
  have start {a : ι → Fin nI → V} {z : Fin n → V}
      (ha : encOut.decode z = f (fun b => encIn.decode (a b)) k) :
      count (fun r => G.output a r k) z = c z :=
    count_step h hc ho k ⟨0, hn⟩ (fun _ _ => rfl) ha (hg _).symm
  have walk (T : Finset (Fin n)) : c (T.piecewise y' y) = c y := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i T _ ih =>
      rw [← ih, Finset.piecewise_insert]
      exact count_step h hc ho k i (fun j hj => Function.update_of_ne hj _ _) (hg _).symm (hg _).symm
  have hw := walk Finset.univ
  rw [Finset.piecewise_univ] at hw
  exact (start hx).trans (hw.symm.trans (start hx').symm)

/-- The output sharing of a correct `(n - 1)`-SNI gadget with `n ≥ 1` output shares is uniform
for each fixed input `x`: each sharing of the output secret has the same probability.
The function `f` must reach each secret `s`. -/
theorem IsSNI.isUniform_output [Fintype V] (h : IsSNI G (n - 1))
    (hc : Implements G encIn encOut f) (ho : encOut.IsCancellative) (k : κ) (hn : 0 < n)
    (hs : ∀ s, ∃ x : ι → Fin nI → V, f (fun a => encIn.decode (x a)) k = s)
    (x : ι → Fin nI → V) :
    IsUniform fun r =>
      (⟨G.output x r k, hc x r k⟩ : encOut.Sharing (f (fun a => encIn.decode (x a)) k)) := by
  intro v
  have value (w : encOut.Sharing (f (fun a => encIn.decode (x a)) k)) :
      count (fun r => (⟨G.output x r k, hc x r k⟩ : encOut.Sharing _)) w =
        count (fun r => G.output x r k) w.1 := by
    simp only [count, Subtype.ext_iff]
  have same (w : encOut.Sharing (f (fun a => encIn.decode (x a)) k)) :
      count (fun r => (⟨G.output x r k, hc x r k⟩ : encOut.Sharing _)) w =
        count (fun r => (⟨G.output x r k, hc x r k⟩ : encOut.Sharing _)) v := by
    rw [value, value]
    exact count_all h hc ho k hn hs w.2 v.2
  rw [← sum_count fun r => (⟨G.output x r k, hc x r k⟩ : encOut.Sharing _),
    Finset.sum_congr rfl fun w _ => same w, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.mul_comm]

end

end Masking
