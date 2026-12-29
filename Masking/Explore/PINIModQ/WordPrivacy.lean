/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Privacy
public import Masking.LowerBounds.Refresh.Uniformity
public import Masking.Security.Folklore.LooseNI

/-!
# Sampling from the full word decoder

The unrestricted experiment samples every word tuple of the given
sum. For `0 < q ≤ 2 ^ k` at fixed tail, the possible first words form
one residue class. With at least two shares in this range, privacy of all
but one share and probing security of `a2bQ` at the same order each hold
exactly when `q ∣ 2 ^ k`.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ

variable {n k q : ℕ}

private def residue (q : ℕ) (a : BitVec k) : ZMod q := a.toNat

private theorem residue_add (hd : q ∣ 2 ^ k) (a b : BitVec k) :
    residue q (a + b) = residue q a + residue q b := by
  unfold residue
  rw [BitVec.toNat_add, ← Nat.cast_add, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ hd,
    ZMod.natCast_mod]

private theorem residue_sum (hd : q ∣ 2 ^ k) (x : Words n k) :
    residue q (∑ j, x j) = ∑ j, residue q (x j) := by
  let f : BitVec k →+ ZMod q :=
    { toFun := residue q
      map_zero' := by simp [residue]
      map_add' := residue_add hd }
  exact map_sum f x Finset.univ

private theorem residue_shift (hd : q ∣ 2 ^ k) (a b : BitVec k) :
    residue q (a - b) = residue q a - residue q b := by
  apply eq_sub_iff_add_eq.mpr
  rw [← residue_add hd, sub_add_cancel]

variable [NeZero q]

private theorem decode_residue (hk : q ≤ 2 ^ k) (x : Words n k) :
    residue q ((residueEncoding n k q).decode x) = ∑ i, residue q (x i) := by
  rw [decode_eq_sum, residue, residueWord_toNat hk, ZMod.natCast_zmod_val]
  rfl

/-- When the modulus divides the word space, shifting an unobserved port
preserves the distribution on the remaining ports of an unrestricted sharing. -/
theorem residueEncoding_private_of_dvd (n : ℕ) (hd : q ∣ 2 ^ k) :
    (residueEncoding (n + 1) k q).IsPrivate n := by
  have hk := Nat.le_of_dvd (by positivity) hd
  let enc := residueEncoding (n + 1) k q
  intro T ht s t
  change SameDist (fun x : enc.Sharing s => T.restrict x.val)
    (fun y : enc.Sharing t => T.restrict y.val)
  rcases isEmpty_or_nonempty (enc.Sharing s) with hem | ⟨⟨xs⟩⟩
  · intro v
    simp [count]
  rcases isEmpty_or_nonempty (enc.Sharing t) with hem | ⟨⟨xt⟩⟩
  · intro v
    simp [count]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show T.card < (Finset.univ : Finset (Fin (n + 1))).card by simpa using ht)
  have canon (a : BitVec k) (x : enc.Sharing a) : residueWord k (residue q a) = a := by
    rw [← x.property, decode_residue hk, decode_eq_sum]
    rfl
  let shift (a b : BitVec k) (y : enc.Sharing b) (x : enc.Sharing a) : enc.Sharing b :=
    ⟨fun j => x.val j + if j = i then b - a else 0, by
      have hx : ∑ j, residue q (x.val j) = residue q a :=
        (decode_residue hk _).symm.trans (congrArg (residue q) x.property)
      change (residueEncoding (n + 1) k q).decode _ = _
      rw [decode_eq_sum]
      change residueWord k (∑ j, residue q (x.val j + if j = i then b - a else 0)) = b
      rw [← residue_sum hd, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [residue_add hd, residue_sum hd, hx, residue_shift hd, add_sub_cancel, canon b y]⟩
  have inv (a b : BitVec k) (u : enc.Sharing a) (v : enc.Sharing b) (x : enc.Sharing a) :
      shift b a u (shift a b v x) = x := by
    apply Subtype.ext
    funext j
    by_cases h : j = i <;> simp [shift, h, add_assoc]
  let e : enc.Sharing s ≃ enc.Sharing t :=
    ⟨shift s t xt, shift t s xs, inv s t xs xt, inv t s xt xs⟩
  apply sameDist_of_equiv e
  intro x
  funext j
  have h : j.val ≠ i := fun h => hi (h ▸ j.property)
  simp [e, shift, Finset.restrict, h]

private abbrev Fibre (n k : ℕ) (s : ZMod q) :=
  (residueEncoding n k q).Sharing (residueWord k s)

private theorem count_tail (hk : q ≤ 2 ^ k) (s : ZMod q) (y : Words n k) :
    count (fun x : Fibre (n + 1) k s => Fin.tail x.val) y =
      count (residue q (k := k)) (s - ∑ j, residue q (y j)) := by
  let A := {x : Fibre (n + 1) k s // Fin.tail x.val = y}
  let B := {a : BitVec k // residue q a = s - ∑ j, residue q (y j)}
  have head (x : A) : residue q (x.val.val 0) = s - ∑ j, residue q (y j) := by
    have h := decode_residue hk x.val.val
    rw [x.val.property, residue, residueWord_toNat hk, ZMod.natCast_zmod_val,
      Fin.sum_univ_succ] at h
    simp only [← x.property, eq_sub_iff_add_eq]
    exact h.symm
  let build (a : B) : Fibre (n + 1) k s :=
    ⟨Fin.cons a.val y, by
      rw [decode_eq_sum]
      apply congrArg (residueWord k)
      change ∑ j, residue q ((Fin.cons a.val y : Words (n + 1) k) j) = s
      simpa [Fin.sum_univ_succ] using (eq_sub_iff_add_eq.mp a.property :
        residue q a.val + ∑ j, residue q (y j) = s)⟩
  let e : A ≃ B :=
    { toFun x := ⟨_, head x⟩
      invFun a := ⟨build a, by simp [build]⟩
      left_inv x := by
        apply Subtype.ext
        apply Subtype.ext
        change Fin.cons (x.val.val 0) y = x.val.val
        simp only [← x.property, Fin.cons_self_tail]
      right_inv a := by apply Subtype.ext; rfl }
  have h := Fintype.card_congr e
  unfold A B at h
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  exact h

private theorem tail_law (hk : q ≤ 2 ^ k)
    (hp : (residueEncoding (n + 2) k q).IsPrivate (n + 1)) (s t c : ZMod q) :
    count (residue q (k := k)) (s - c) * Fintype.card (Fibre (n + 2) k t) =
      count (residue q (k := k)) (t - c) * Fintype.card (Fibre (n + 2) k s) := by
  let T := (Finset.univ : Finset (Fin (n + 2))).erase 0
  let getTail := fun (v : T → BitVec k) (j : Fin (n + 1)) =>
    v ⟨j.succ, by simp [T]⟩
  have h : SameDist (fun x : Fibre (n + 2) k s => Fin.tail x.val)
      (fun x : Fibre (n + 2) k t => Fin.tail x.val) :=
    (hp T (by simp [T]) (residueWord k s) (residueWord k t)).comp getTail
  let y := fun j : Fin (n + 1) => if j = 0 then residueWord k c else 0
  have hy : ∑ j, residue q (y j) = c := by
    rw [Fin.sum_univ_succ]
    simp [y, residue, residueWord_toNat hk]
  specialize h y
  rw [count_tail hk, count_tail hk, hy] at h
  exact h

private theorem word_uniform (hk : q ≤ 2 ^ k)
    (hp : (residueEncoding (n + 2) k q).IsPrivate (n + 1)) :
    IsUniform (residue q (k := k)) := by
  let f := residue q (k := k)
  have total (s : ZMod q) : ∑ c, count f (s - c) = Fintype.card (BitVec k) := by
    let e : ZMod q ≃ ZMod q :=
      ⟨(s - ·), (s - ·), fun c => sub_sub_cancel s c, fun c => sub_sub_cancel s c⟩
    exact (Fintype.sum_equiv e _ (count f) (fun _ => rfl)).trans (sum_count f)
  apply isUniform_of_count_eq
  intro s t
  have mass : Fintype.card (Fibre (n + 2) k t) = Fintype.card (Fibre (n + 2) k s) := by
    have h := Finset.sum_congr (Eq.refl (Finset.univ : Finset (ZMod q)))
      (fun c _ => tail_law hk hp s t c)
    rw [← Finset.sum_mul, ← Finset.sum_mul, total s, total t] at h
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h
  have pos : 0 < Fintype.card (Fibre (n + 2) k s) := by
    obtain ⟨x⟩ := canonical_nonempty (n + 1) hk s
    exact Fintype.card_pos_iff.mpr ⟨⟨x.val, x.property.2⟩⟩
  have h := tail_law hk hp s t 0
  rw [sub_zero, sub_zero, mass] at h
  exact Nat.eq_of_mul_eq_mul_right pos h

/-- For `0 < q ≤ 2 ^ k` and at least two shares, privacy of all but one
unrestricted input word holds exactly when `q` divides the number of words. -/
theorem residueEncoding_private_iff (n : ℕ) (hk : q ≤ 2 ^ k) :
    (residueEncoding (n + 2) k q).IsPrivate (n + 1) ↔ q ∣ 2 ^ k := by
  refine ⟨fun hp => ?_, residueEncoding_private_of_dvd _⟩
  have h := (word_uniform hk hp).card_dvd
  rwa [ZMod.card, Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin] at h

/-- The full decoder experiment also has probing security for a dividing modulus. -/
theorem a2bQ_probing_of_dvd (n : ℕ) (hd : q ∣ 2 ^ k) :
    IsProbingSecure ((a2bQ (n + 1) k q).toGadget (wordInterp k))
      (residueEncoding (n + 1) k q) n :=
  (a2bQ_isSNI (n + 1) k q).isProbingSecure (residueEncoding_private_of_dvd n hd)

/-- For a unary gadget with visible input wires and a nonempty tape,
the probing guarantee includes privacy of the input encoding. -/
theorem private_of_probing {κ V R W : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [Nonempty R] [DecidableEq W] {m t : ℕ}
    {G : Gadget (Fin 1) κ n m V R W} {enc : Encoding n V}
    (hi : G.InputsProbeable) (h : IsProbingSecure G enc t) : enc.IsPrivate t := by
  intro T ht s s'
  choose w hw using hi 0
  let P := T.image w
  let post (v : P → V) (j : T) := v ⟨w j.val, Finset.mem_image_of_mem w j.property⟩
  have hp := (h P (Finset.card_image_le.trans ht) (fun _ => s) (fun _ => s')).comp post
  let get (a : V) (p : (Fin 1 → enc.Sharing a) × R) :=
    post (G.obs P (fun i => (p.1 i).val) p.2)
  let e (a : V) := (Equiv.funUnique (Fin 1) (enc.Sharing a)).prodCongr (Equiv.refl R)
  have eq (a : V) :
      get a = (fun p : enc.Sharing a × R => T.restrict p.1.val) ∘ e a := by
    funext p j
    exact hw j.val (fun i => (p.1 i).val) p.2
  intro v
  specialize hp v
  change count (get s) v * Fintype.card ((Fin 1 → enc.Sharing s') × R) =
    count (get s') v * Fintype.card ((Fin 1 → enc.Sharing s) × R) at hp
  rw [eq, eq, count_comp_equiv, count_comp_equiv, Fintype.card_congr (e s),
    Fintype.card_congr (e s'), count_fst (fun x : enc.Sharing s => T.restrict x.val),
    count_fst (fun x : enc.Sharing s' => T.restrict x.val), Fintype.card_prod, Fintype.card_prod,
    Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (count _ _) (Fintype.card R)] at hp
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos Fintype.card_pos Fintype.card_pos) hp

/-- For `0 < q ≤ 2 ^ k` and at least two shares, the full word probing
experiment agrees with the privacy criterion for the decoder. -/
theorem a2bQ_probing_iff (n : ℕ) (hk : q ≤ 2 ^ k) :
    IsProbingSecure ((a2bQ (n + 2) k q).toGadget (wordInterp k))
      (residueEncoding (n + 2) k q) (n + 1) ↔ q ∣ 2 ^ k := by
  refine ⟨fun h => (residueEncoding_private_iff n hk).mp ?_, a2bQ_probing_of_dvd _⟩
  exact private_of_probing ((a2bQ_complete (n + 2) k q).inputsProbeable _) h

end Masking.PINIModQ
