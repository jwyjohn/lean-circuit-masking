/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Words

/-!
# Tape divisibility from groups of shares

For order t on n shares, give each group at least n - t positions. Keep
one input per group and set the other inputs to zero. Add the outputs in
each group using the output group operation. Observing all but one group
costs at most t original positions. The resulting output-only gadget has
full order and uses the same tape.
-/

@[expose] public section

namespace Masking.PINILimits

variable {n m k t : ℕ} {V R W : Type*}

namespace Blocks

private structure Layout (n m t : ℕ) where
  index : Fin n → Fin (m+1)
  port : Fin (m+1) → Fin n
  section_eq : ∀ i, index (port i) = i
  large : ∀ i, n - t ≤ (Finset.univ.filter fun j => index j = i).card

private def layout (ht : t < n) (hm : (m+1) * (n-t) ≤ n) : Layout n m t := by
  let index (j : Fin n) : Fin (m+1) := ⟨j.val % (m+1), Nat.mod_lt _ (by omega)⟩
  let slot (i : Fin (m+1)) (q : Fin (n-t)) : Fin n :=
    ⟨i.val + (m+1) * q.val, by
      have e := Nat.mul_le_mul_left (m+1) q.isLt
      rw [Nat.mul_succ] at e
      omega⟩
  have eq (i q) : index (slot i q) = i := by
    apply Fin.ext
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt i.isLt)
  let zero : Fin (n-t) := ⟨0,by omega⟩
  refine ⟨index, fun i => slot i zero, fun i => eq i zero, fun i => ?_⟩
  have h : Function.Injective (slot i) := by
    intro x y he
    have e := congrArg Fin.val he
    change i.val + (m+1) * x.val = i.val + (m+1) * y.val at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e))
  exact (show n-t = (Finset.univ : Finset (Fin (n-t))).card by simp).le.trans
    (Finset.card_le_card_of_injOn (slot i) (fun q _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq i q⟩) h.injOn)

private def scatter [Zero V] (L : Layout n m t) (x : Fin (m+1) → V) (j : Fin n) :=
  if L.port (L.index j) = j then x (L.index j) else 0

private theorem scatter_sum [AddCommGroup V] (L : Layout n m t) (x : Fin (m+1) → V) :
    ∑ j, scatter L x j = ∑ i, x i := by
  symm
  apply Fintype.sum_of_injective L.port (Function.LeftInverse.injective L.section_eq)
  · intro j hj
    exact ite_eq_right (fun e => hj ⟨_,e⟩)
  · intro i
    simp [scatter, L.section_eq]

private def compress [AddCommGroup V] (L : Layout n m t)
    (G : Gadget (Fin 1) (Fin 1) n n V R W) : Gadget (Fin 1) (Fin 1) (m+1) (m+1) V R (Fin (m+1)) where
  wire i x r := ∑ j ∈ Finset.univ.filter (fun j => L.index j = i),
    G.output (fun _ => scatter L (x 0)) r 0 j
  out _ i := i

private theorem correct [AddCommGroup V] (L : Layout n m t) {D : Encoding n V}
    {D' : Encoding (m+1) V} {G : Gadget (Fin 1) (Fin 1) n n V R W}
    (hc : Implements G D (addEncoding n V) (fun s => s))
    (hs : ∀ x, D.decode (scatter L x) = D'.decode x) :
    Implements (compress L G) D' (addEncoding (m+1) V) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  exact (Finset.sum_fiberwise Finset.univ L.index
    (G.output (fun _ => scatter L (x 0)) r 0)).trans
      ((hc (fun _ => scatter L (x 0)) r 0).trans (hs _))

private theorem budget (L : Layout n m t) (S : Finset (Fin (m+1))) (h : S.card ≤ m) :
    (Finset.univ.filter fun j => L.index j ∈ S).card ≤ t := by
  have hp : 0 < Sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  let U := Finset.univ.filter fun j => L.index j ∈ S
  have sub : (Finset.univ.filter fun j => L.index j = i) ⊆ Uᶜ := by
    intro j hj
    exact Finset.mem_compl.mpr fun h' =>
      Finset.mem_compl.mp hi ((Finset.mem_filter.mp hj).2 ▸ (Finset.mem_filter.mp h').2)
  have e := (L.large i).trans (Finset.card_le_card sub)
  rw [Finset.card_compl, Fintype.card_fin] at e
  have hu := Finset.card_le_univ U
  rw [Fintype.card_fin] at hu
  change U.card ≤ t
  omega

private theorem secure [AddCommGroup V] [DecidableEq V] [Fintype R] [DecidableEq W]
    (L : Layout n m t) {G : Gadget (Fin 1) (Fin 1) n n V R W} (h : IsPINI G t) :
    IsPINI (compress L G) m := by
  intro P A hPA
  refine ⟨P, le_rfl, ?_⟩
  have ho : (compress L G).outWiresAt A = A := by
    ext i
    simp [Gadget.outWiresAt, Gadget.outWires, compress]
  rw [ho, Finset.union_comm A P]
  intro x y hxy
  let S := P ∪ A
  let U := Finset.univ.filter fun j => L.index j ∈ S
  have hu : U.card ≤ t := budget L _ ((Finset.card_union_le P A).trans hPA)
  obtain ⟨E,hE⟩ := (simulatable_outputs_of_isPINI h U hu
    (fun _ => scatter L (x 0)) (fun _ => scatter L (y 0)) (by
      intro _ j hj
      simp only [scatter]
      rw [hxy 0 _ (Finset.mem_filter.mp hj).2])).exists_equiv
  refine sameDist_of_equiv E fun r => funext fun i => ?_
  change (∑ j ∈ Finset.univ.filter (fun j => L.index j = i.val),
    G.output (fun _ => scatter L (y 0)) (E r) 0 j) =
      ∑ j ∈ Finset.univ.filter (fun j => L.index j = i.val), G.output (fun _ => scatter L (x 0)) r 0 j
  refine Finset.sum_congr rfl fun j hj => congrFun (hE r) (0, ⟨j,?_⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(Finset.mem_filter.mp hj).2]; exact i.property⟩

end Blocks

open Blocks

variable [Fintype R] [DecidableEq W] {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}

/-- Grouping shares gives a power of the even-word count that divides
the B2A tape size at an intermediate order. -/
theorem blocks_dvd_card_of_isPINI_b2a (ht : t < n) (hm : (m+1) * (n-t) ≤ n)
    (hc : Implements G (xorEncoding n k) (addEncoding n (BitVec k)) fun s => s)
    (h : IsPINI G t) : (2 ^ (k-1)) ^ m ∣ Fintype.card R := by
  let L := layout ht hm
  refine two_pow_pred_pow_dvd_card_of_isPINI_b2a (correct L hc ?_) (secure L h)
  intro x
  change xorSum (scatter L x) = xorSum x
  rw [xorSum_eq_sum, xorSum_eq_sum]
  exact scatter_sum (V := XorWord k) L x

/-- The same power divides the A2B tape size. In particular the full
even-word count divides it whenever at least half the shares can be observed. -/
theorem blocks_dvd_card_of_isPINI_a2b (ht : t < n) (hm : (m+1) * (n-t) ≤ n)
    (hc : Implements G (addEncoding n (BitVec k)) (xorEncoding n k) fun s => s)
    (h : IsPINI G t) : (2 ^ (k-1)) ^ m ∣ Fintype.card R := by
  let L := layout ht hm
  rw [xorEncoding_eq_addEncoding] at hc
  let _ : DecidableEq (XorWord k) := inferInstanceAs (DecidableEq (BitVec k))
  refine two_pow_pred_pow_dvd_card_of_isPINI_a2b (G := compress (V := XorWord k) L G) ?_
    (secure (V := XorWord k) (G := G) L h)
  rw [xorEncoding_eq_addEncoding]
  exact correct (V := XorWord k) (G := G) L hc fun x => scatter_sum (V := BitVec k) L x

open Cslib.Circuits

/-- For either conversion a grouping into m + 1 blocks gives the full
m-order word bound, even when the original order is below n - 1. -/
theorem blocks_le_randCount_of_isPINI (ht : t < n) (hm : (m+1) * (n-t) ≤ n) (hk : 1 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (addEncoding n (BitVec k))
      (fun s => s) ∨ Implements (c.toGadget (wordInterp k)) (addEncoding n (BitVec k))
        (xorEncoding n k) (fun s => s))
    (h : IsPINI (c.toGadget (wordInterp k)) t) : m - m / k ≤ c.randCount := by
  have hd : (2 ^ (k-1)) ^ m ∣ Fintype.card (Fin c.randCount → BitVec k) :=
    hc.elim (fun he => blocks_dvd_card_of_isPINI_b2a ht hm he h)
      (fun he => blocks_dvd_card_of_isPINI_a2b ht hm he h)
  rw [Fintype.card_fun, card_word, Fintype.card_fin, ← Nat.pow_mul, ← Nat.pow_mul] at hd
  exact (word_rounding hk _ _).mp ((Nat.pow_dvd_pow_iff_le_right (by decide)).mp hd)

end Masking.PINILimits
