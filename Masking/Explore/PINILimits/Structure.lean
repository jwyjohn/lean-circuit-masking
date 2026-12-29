/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.MixedPINI.Randomness
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

/-!
# The structure of a PINI gadget without internal probes

Take the empty set of internal probes in the definition of `Masking.IsPINI`. Then each set `A` of at
most `t` output share indices is simulatable from the input shares with the indices in `A`. This file
proves this fact for arbitrary encodings and derives count identities under the conditions below.

## Main statements

* `Masking.PINILimits.simulatable_outputs_of_isPINI`: the joint distribution of the output shares
  with the indices in `A` depends only on the input shares with the indices in `A`, for `|A| ≤ t`.
* `Masking.PINILimits.simulatable_output_of_isPINI`: for `1 ≤ t`, the distribution of the output
  share `j` depends only on the input share `j`. There is no condition on the number of shares.
* `Masking.PINILimits.count_output_eq_of_isPINI`: let the gadget have `n` shares, one input sharing,
  one output sharing, and the order `n - 1`. Assume `MixedPINI.FixesShare` for the output encoding.
  Let the pairs (input sharing, output sharing) `(x, v)`
  and `(x', v')` be consistent, and let them differ only at the index `i`. Then the two output
  sharings have the same number of random values.
* `Masking.PINILimits.count_output_cycle`: at order at least `n - 1`, for distinct `i, j` and
  an additive output encoding, the distribution of the
  output sharing for the input `a` is invariant under the translation by `δ` at the index `i` and by
  `-δ` at the index `j`. Here `δ` is a second difference of the decoder of the input encoding.
* `Masking.PINILimits.card_nsmul_second_difference`: at order at least one with additive output,
  the size of the random space annihilates each mixed second difference of the input decoder
  at distinct indices.
-/

@[expose] public section

namespace Masking

namespace PINILimits

/-! ### Each value type and each number of sharings -/

section General

variable {ι κ : Type*} {n : ℕ} {V R W : Type*}
variable [Fintype R] [DecidableEq V] [DecidableEq W] [Fintype κ]

/-- The joint distribution of the output shares with the indices in `A` depends only on the input
shares with the indices in `A`, if `A` has at most `t` elements. -/
theorem simulatable_outputs_of_isPINI {G : Gadget ι κ n n V R W} {t : ℕ} (h : IsPINI G t)
    (A : Finset (Fin n)) (hA : A.card ≤ t) :
    Simulatable (fun x r (p : κ × A) => G.output x r p.1 p.2.1) fun _ => A := by
  obtain ⟨B, hB, hs⟩ := h ∅ A (by simpa using hA)
  have hB' : B = ∅ := Finset.card_eq_zero.mp (by simpa using hB)
  subst hB'
  rw [Finset.union_empty] at hs
  have mem (p : κ × A) : G.out p.1 p.2.1 ∈ ∅ ∪ G.outWiresAt A :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p.1, p.2.1), by simp, rfl⟩)
  exact hs.comp fun o (p : κ × A) => o ⟨G.out p.1 p.2.1, mem p⟩

/-- For an order of one or more, the distribution of the output share `j` (of all output sharings
together) depends only on the input shares with the index `j`. -/
theorem simulatable_output_of_isPINI {G : Gadget ι κ n n V R W} {t : ℕ} (h : IsPINI G t)
    (ht : 1 ≤ t) (j : Fin n) :
    Simulatable (fun x r (l : κ) => G.output x r l j) fun _ => {j} := by
  have hs := simulatable_outputs_of_isPINI h {j} (by simpa using ht)
  exact hs.comp fun o (l : κ) => o (l, ⟨j, Finset.mem_singleton_self j⟩)

end General

/-! ### One input sharing and one output sharing -/

section Single

variable {n : ℕ} {V R W : Type*} [Fintype R] [DecidableEq V] [DecidableEq W]

/-- Let a correct gadget with `n` shares be PINI for an order of at least `n - 1`. Assume the output
decoder fixes each missing share given the secret and the other shares. In each pair `(x, v)` and
`(x', v')`, the input and output decode to the same secret for that pair. Let the two pairs
be equal at each index but `i`. Then the number of random values that give the output `v` for the
input `x` is the number of random values that give the output `v'` for the input `x'`. -/
theorem count_output_eq_of_isPINI {G : Gadget (Fin 1) (Fin 1) n n V R W} {encI encO : Encoding n V}
    (hG : Implements G encI encO fun s => s) (henc : MixedPINI.FixesShare encO) {t : ℕ}
    (h : IsPINI G t) (ht : n - 1 ≤ t) (i : Fin n) {x x' : Fin 1 → Fin n → V} {v v' : Fin n → V}
    (hx : ∀ j, j ≠ i → x 0 j = x' 0 j) (hv : ∀ j, j ≠ i → v j = v' j)
    (hc : encO.decode v = encI.decode (x 0)) (hc' : encO.decode v' = encI.decode (x' 0)) :
    count (fun r => G.output x r 0) v = count (fun r => G.output x' r 0) v' := by
  let A : Finset (Fin n) := Finset.univ.erase i
  have hs := simulatable_outputs_of_isPINI h A (by simpa [A] using ht)
  have full (y : Fin 1 → Fin n → V) (u : Fin n → V) (hu : encO.decode u = encI.decode (y 0)) :
      count (fun r => G.output y r 0) u =
        count (fun r (p : Fin 1 × A) => G.output y r p.1 p.2.1) fun p => u p.2.1 := by
    unfold count
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ⟨fun e => ?_, fun e => ?_⟩)
    · funext p
      have hp : p.1 = 0 := Subsingleton.elim _ _
      change G.output y r p.1 p.2.1 = u p.2.1
      rw [hp]
      exact congrFun e p.2.1
    · refine henc i _ _ ((hG y r 0).trans hu.symm) fun j hj => ?_
      exact congrFun e (0, ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩)
  have agree : AgreeOn (fun _ : Fin 1 => A) x x' := by
    intro l j hj
    rw [Subsingleton.elim l 0]
    exact hx j (Finset.ne_of_mem_erase hj)
  rw [full x v hc, full x' v' hc', (hs x x' agree).count_eq]
  congr 1
  funext p
  exact hv p.2.1 (Finset.ne_of_mem_erase p.2.2)

variable [AddCommGroup V]

/-- A change of the input share `i` to the value `c` moves the distribution of the output sharing
by the change of the secret, at the index `i`. The output encoding is additive. -/
theorem count_output_update {G : Gadget (Fin 1) (Fin 1) n n V R W} {encI : Encoding n V}
    (hG : Implements G encI (addEncoding n V) fun s => s) {t : ℕ} (h : IsPINI G t)
    (ht : n - 1 ≤ t) (i : Fin n) (a : Fin n → V) (c : V) (v : Fin n → V)
    (hv : ∑ j, v j = encI.decode a) :
    count (fun r => G.output (fun _ => a) r 0) v =
      count (fun r => G.output (fun _ => Function.update a i c) r 0)
        (v + Pi.single i (encI.decode (Function.update a i c) - encI.decode a)) := by
  refine count_output_eq_of_isPINI hG (MixedPINI.addEncoding_fixesShare n V) h ht i
    (fun j hj => (Function.update_of_ne hj c a).symm) (fun j hj => ?_) hv ?_
  · simp [Pi.single_eq_of_ne hj]
  · change ∑ j, (v j + (Pi.single i (encI.decode (Function.update a i c) - encI.decode a) :
      Fin n → V) j) = _
    simp [Finset.sum_add_distrib, hv]

/-- Let `i` and `j` be two different share indices. Change the input share `i` to `c`, then the input
share `j` to `d`, then set the two shares to their first values again. The secret changes four times.
The sum `δ` of the first change and of the third change is a translation that keeps the distribution
of the output sharing: `δ` at the index `i` and `-δ` at the index `j`. -/
theorem count_output_cycle {G : Gadget (Fin 1) (Fin 1) n n V R W} {encI : Encoding n V}
    (hG : Implements G encI (addEncoding n V) fun s => s) {t : ℕ} (h : IsPINI G t)
    (ht : n - 1 ≤ t) {i j : Fin n} (hij : i ≠ j) (a : Fin n → V) (c d : V) (v : Fin n → V)
    (hv : ∑ l, v l = encI.decode a) :
    count (fun r => G.output (fun _ => a) r 0) v =
      count (fun r => G.output (fun _ => a) r 0)
        (v + Pi.single i ((encI.decode (Function.update a i c) - encI.decode a) +
            (encI.decode (Function.update a j d) -
              encI.decode (Function.update (Function.update a i c) j d))) -
          Pi.single j ((encI.decode (Function.update a i c) - encI.decode a) +
            (encI.decode (Function.update a j d) -
              encI.decode (Function.update (Function.update a i c) j d)))) := by
  let D := encI.decode
  let a₁ := Function.update a i c
  let a₂ := Function.update a₁ j d
  let a₃ := Function.update a j d
  have e₃ : Function.update a₂ i (a i) = a₃ := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp [a₂, a₃, a₁, hij]
    · by_cases hl' : l = j
      · subst hl'
        simp [a₂, a₃, a₁, hl]
      · simp [a₂, a₃, a₁, hl, hl']
  have e₄ : Function.update a₃ j (a j) = a := by
    simp [a₃]
  have sum_single (u : Fin n → V) (l : Fin n) (δ : V) :
      ∑ m, (u + Pi.single l δ : Fin n → V) m = ∑ m, u m + δ := by
    simp [Finset.sum_add_distrib]
  let v₁ := v + Pi.single i (D a₁ - D a)
  let v₂ := v₁ + Pi.single j (D a₂ - D a₁)
  let v₃ := v₂ + Pi.single i (D a₃ - D a₂)
  have hv₁ : ∑ l, v₁ l = D a₁ := by rw [sum_single, hv]; simp [D]
  have hv₂ : ∑ l, v₂ l = D a₂ := by rw [sum_single, hv₁]; simp
  have hv₃ : ∑ l, v₃ l = D a₃ := by rw [sum_single, hv₂]; simp
  have s₁ := count_output_update hG h ht i a c v hv
  have s₂ := count_output_update hG h ht j a₁ d v₁ hv₁
  have s₃ := count_output_update hG h ht i a₂ (a i) v₂ hv₂
  have s₄ := count_output_update hG h ht j a₃ (a j) v₃ hv₃
  rw [e₃] at s₃
  rw [e₄] at s₄
  rw [s₁, s₂, s₃, s₄]
  congr 1
  funext l
  simp only [v₃, v₂, v₁, D, a₁, a₂, a₃, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  by_cases hl : l = i
  · subst hl
    simp only [↓reduceIte, hij]
    abel
  · by_cases hl' : l = j
    · subst hl'
      simp only [↓reduceIte, hl]
      abel
    · simp only [↓reduceIte, hl, hl']
      abel

/-- The form of `Masking.PINILimits.count_output_cycle` for the output shares `1, …, n` of a gadget
with `n + 1` shares. The translation is `δ` at the index `i` of this tuple. The index `0` of the
output sharing takes the opposite translation. -/
theorem count_tail_cycle {G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) V R W}
    {encI : Encoding (n + 1) V} (hG : Implements G encI (addEncoding (n + 1) V) fun s => s)
    {t : ℕ} (h : IsPINI G t) (ht : n ≤ t) (i : Fin n) (a : Fin (n + 1) → V) (c d : V)
    (u : Fin n → V) :
    count (fun r (l : Fin n) => G.output (fun _ => a) r 0 l.succ) u =
      count (fun r (l : Fin n) => G.output (fun _ => a) r 0 l.succ)
        (u + Pi.single i ((encI.decode (Function.update a i.succ c) - encI.decode a) +
            (encI.decode (Function.update a 0 d) -
              encI.decode (Function.update (Function.update a i.succ c) 0 d)))) := by
  have tail (w : Fin n → V) :
      count (fun r (l : Fin n) => G.output (fun _ => a) r 0 l.succ) w =
        count (fun r => G.output (fun _ => a) r 0) (Fin.cons (encI.decode a - ∑ l, w l) w) := by
    unfold count
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ⟨fun e => ?_, fun e => ?_⟩)
    · have hs := hG (fun _ => a) r 0
      change ∑ l, G.output (fun _ => a) r 0 l = encI.decode a at hs
      rw [Fin.sum_univ_succ] at hs
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · rw [Fin.cons_zero, ← e, ← hs]
        abel
      · rw [Fin.cons_succ]
        exact congrFun e l
    · funext l
      simpa using congrFun e l.succ
  have hv : ∑ l, (Fin.cons (encI.decode a - ∑ l, u l) u : Fin (n + 1) → V) l = encI.decode a := by
    rw [Fin.sum_univ_succ]
    simp
  rw [tail, tail, count_output_cycle hG h (by simpa using ht) (Fin.succ_ne_zero i) a c d _ hv]
  congr 1
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · simp [Finset.sum_add_distrib, (Fin.succ_ne_zero i).symm]
    abel
  · by_cases hl : l = i
    · subst hl
      simp [Fin.succ_ne_zero]
    · have hl' : l.succ ≠ i.succ := fun e => hl (Fin.succ_injective _ e)
      simp [Fin.succ_ne_zero, hl, hl']

omit [DecidableEq V] in
/-- The addition of a tuple that is zero at each index but `i` is a change of the entry `i`. -/
theorem add_single_eq_update {m : ℕ} (u : Fin m → V) (i : Fin m) (δ : V) :
    u + Pi.single i δ = Function.update u i (u i + δ) := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp
  · simp [hl]

/-- The form of `Masking.PINILimits.count_tail_cycle` with a change of one entry of the tuple. -/
theorem count_tail_cycle_update {G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) V R W}
    {encI : Encoding (n + 1) V} (hG : Implements G encI (addEncoding (n + 1) V) fun s => s)
    {t : ℕ} (h : IsPINI G t) (ht : n ≤ t) (i : Fin n) (a : Fin (n + 1) → V) (c d : V)
    (u : Fin n → V) :
    count (fun r (l : Fin n) => G.output (fun _ => a) r 0 l.succ) u =
      count (fun r (l : Fin n) => G.output (fun _ => a) r 0 l.succ)
        (Function.update u i (u i + ((encI.decode (Function.update a i.succ c) - encI.decode a) +
            (encI.decode (Function.update a 0 d) -
              encI.decode (Function.update (Function.update a i.succ c) 0 d))))) := by
  rw [← add_single_eq_update]
  exact count_tail_cycle hG h ht i a c d u

/-- Let a correct gadget with an additive output encoding be PINI for the order one. Then the size
of the random space annihilates each mixed second difference of the decoder of the input encoding.
The number of shares is arbitrary. The proof uses the sum of each output share over the random
values. This sum depends only on the input share with the same index. -/
theorem card_nsmul_second_difference {G : Gadget (Fin 1) (Fin 1) n n V R W} {encI : Encoding n V}
    (hG : Implements G encI (addEncoding n V) fun s => s) {t : ℕ} (h : IsPINI G t) (ht : 1 ≤ t)
    {i j : Fin n} (hij : i ≠ j) (z : Fin n → V) (a a' b b' : V) :
    Fintype.card R • (encI.decode (Function.update (Function.update z i a) j b) +
        encI.decode (Function.update (Function.update z i a') j b')) =
      Fintype.card R • (encI.decode (Function.update (Function.update z i a') j b) +
        encI.decode (Function.update (Function.update z i a) j b')) := by
  let m (l : Fin n) (x : Fin n → V) : V := ∑ r, G.output (fun _ => x) r 0 l
  have hm (l : Fin n) (x x' : Fin n → V) (hx : x l = x' l) : m l x = m l x' := by
    have hs := simulatable_output_of_isPINI h ht l (fun _ => x) (fun _ => x') (by
      intro _ q hq
      rw [Finset.mem_singleton.mp hq]
      exact hx)
    obtain ⟨e, he⟩ := hs.exists_equiv
    change ∑ r, G.output (fun _ => x) r 0 l = ∑ r, G.output (fun _ => x') r 0 l
    rw [← Equiv.sum_comp e fun r => G.output (fun _ => x') r 0 l]
    exact Finset.sum_congr rfl fun r _ => (congrFun (he r) 0).symm
  have hsum (x : Fin n → V) : Fintype.card R • encI.decode x = ∑ l, m l x := by
    have hd (r : R) : ∑ l, G.output (fun _ => x) r 0 l = encI.decode x := hG (fun _ => x) r 0
    change _ = ∑ l, ∑ r, G.output (fun _ => x) r 0 l
    rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ => hd r, Finset.sum_const, Finset.card_univ]
  rw [smul_add, smul_add, hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = j
  · subst hl
    rw [hm l (Function.update (Function.update z i a) l b)
        (Function.update (Function.update z i a') l b) (by simp),
      hm l (Function.update (Function.update z i a') l b')
        (Function.update (Function.update z i a) l b') (by simp)]
  · rw [hm l (Function.update (Function.update z i a) j b)
        (Function.update (Function.update z i a) j b') (by simp [hl]),
      hm l (Function.update (Function.update z i a') j b')
        (Function.update (Function.update z i a') j b) (by simp [hl])]
    exact add_comm _ _

end Single

end PINILimits

end Masking
