/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Joint
public import Masking.Explore.PINILimits.Words

/-!
# A quadratic tape bound for protected prefix sums

For each prefix of the arithmetic input shares, retain a Boolean
sharing of its sum. Group the retained values by share index and
require joint support matching away from a changed input share.
The last prefix gives the A2B output.

Take the difference of successive Boolean sharings. For each new
input share a rectangle with any earlier share translates exactly
one difference at those two positions. Recording just the earlier
positions gives a triangular array. Its support at zero input contains
a translate of every array of even words.
-/

@[expose] public section

namespace Masking.PINILimits

open Joint

namespace PrefixTape

variable {n k : ℕ} {R : Type}

/-- Sum up to and including position j. -/
def total (x : Fin (n+1) → BitVec k) (j : Fin (n+1)) : BitVec k :=
  ∑ l, if l.val ≤ j.val then x l else 0

/-- A coordinate is a prefix extension and one of the earlier share indices. -/
abbrev Point (n : ℕ) := Σ j : Fin n, Fin (j.val+1)

private def pos (t : Point n) : Fin (n+1) := ⟨t.2.val,by omega⟩

private theorem earlier (t : Point n) : (pos t).val ≤ t.1.val := by
  exact Nat.le_of_lt_succ t.2.isLt

private theorem count_points (n : ℕ) : 2 * Fintype.card (Point n) = n * (n+1) := by
  simp only [Point,Fintype.card_sigma,Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,Fin.val_castSucc, Nat.mul_add] at ih ⊢
    nlinarith

private def target (x : Fin (n+1) → BitVec k) (l : Fin (n+1)) : XorWord k := total x l

private def doubled (a : BitVec k) : XorWord k := (a+a : BitVec k)

private theorem single (i l : Fin (n+1)) (w : BitVec k) :
    total (Pi.single i w) l = if i.val ≤ l.val then w else 0 := by
  unfold total
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj]

private theorem step (i j : Fin (n+1)) (hij : i < j) (a : BitVec k) (l : Fin (n+1)) :
    diff target i j a a l = if j.val ≤ l.val then doubled a else 0 := by
  have zero : total (0 : Fin (n+1) → BitVec k) l = 0 := by simp [total]
  have plus : total (pair i j a a) l = total (Pi.single i a) l + total (Pi.single j a) l := by
    simp only [total,pair,Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by split <;> simp
  change (total (Pi.single i a) l ^^^ total (0 : Fin (n+1) → BitVec k) l) ^^^
    (total (Pi.single j a) l ^^^ total (pair i j a a) l) =
      if j.val ≤ l.val then a+a else (0 : BitVec k)
  rw [zero,plus,single,single]
  by_cases hj : j.val ≤ l.val
  · simp [hj, Nat.le_trans (Nat.le_of_lt hij) hj,← BitVec.xor_assoc]
  · simp [hj]

private theorem adjacent (i : Fin (n+1)) (j l : Fin n) (hij : i < j.succ) (a : BitVec k) :
    diff target i j.succ a a l.succ - diff target i j.succ a a l.castSucc =
      if l = j then doubled a else 0 := by
  rw [step i _ hij,step i _ hij]
  simp only [Fin.val_succ,Fin.val_castSucc]
  rcases lt_trichotomy l j with h | h | h
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h.ne,sub_zero]
  · subst l
    rw [ite_eq_left le_rfl,ite_eq_right (by omega),ite_eq_left rfl,sub_zero]
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right h.ne',sub_self]

private theorem pivot {V : Type} [AddCommGroup V] {i j : Fin n} (hij : i ≠ j)
    {u v : Fin n → V} {d : V} (he : ∑ l, v l = ∑ l, u l)
    (hi : v i = u i + d) (h : ∀ l, l ≠ i → l ≠ j → v l = u l) : v j = u j - d := by
  have eq : v = u + Pi.single i d + Pi.single j (v j - u j) := by
    funext l
    by_cases e : l = i
    · subst l
      simp [hij,hi]
    by_cases e' : l = j
    · subst l
      simp [hij.symm]
    simp [e,e',h l e e']
  have s := congrArg (fun w : Fin n → V => ∑ l, w l) eq
  simp [Finset.sum_add_distrib,he] at s
  have e : d + (v j - u j) = 0 := add_left_cancel
    ((add_assoc (∑ l, u l) d (v j - u j)).symm.trans (s.symm.trans (add_zero _).symm))
  calc
    v j = u j - d + (d + (v j - u j)) := by abel
    _ = u j - d := by rw [e,add_zero]

private abbrev Data (n k : ℕ) (R : Type) :=
  (Fin (n+1) → BitVec k) → R → Fin (n+1) → Fin (n+1) → XorWord k

private def record (Y : Data n k R) (r : R) (t : Point n) : XorWord k :=
  Y 0 r (pos t) t.1.succ - Y 0 r (pos t) t.1.castSucc

private theorem translate {Y : Data n k R} (h : Matches Y)
    (hd : ∀ x r, ∑ i, Y x r i = target x) (t : Point n) (w : BitVec k) :
    Move (record Y) t (doubled w) := by
  have hi : pos t < t.1.succ := Nat.lt_succ_of_le (earlier t)
  intro r
  obtain ⟨s,hs,ht⟩ := rectangle h hd hi.ne w w r
  have hp := pivot hi.ne ((hd 0 s).trans (hd 0 r).symm) hs ht
  refine ⟨s,funext fun u => ?_⟩
  rw [Pi.add_apply]
  by_cases hu : pos u = pos t
  · have eq : u = t ↔ u.1 = t.1 := by
      constructor
      · exact fun e => congrArg Sigma.fst e
      · rcases u with ⟨a,b⟩
        rcases t with ⟨c,d⟩
        change a = c → _
        rintro rfl
        rw [show b = d from Fin.ext (congrArg (Fin.val (n := n+1)) hu)]
    unfold record
    rw [hu,hs,Pi.add_apply,Pi.add_apply,add_sub_add_comm,adjacent _ _ _ hi, Pi.single_apply]
    simp only [eq]
  · rw [Pi.single_eq_of_ne (show u ≠ t from fun e => hu (congrArg pos e)), add_zero]
    unfold record
    by_cases hj : pos u = t.1.succ
    · have ne : u.1 ≠ t.1 := by
        have e := earlier u
        rw [hj,Fin.val_succ] at e
        omega
      rw [hj,hp,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,adjacent _ _ _ hi,
        ite_eq_right ne, sub_zero]
    · rw [ht _ hu hj]

/-- At zero input every array of even translations of the record is attainable. -/
theorem card [Fintype R] [Nonempty R]
    (Y : (Fin (n+1) → BitVec k) → R → Fin (n+1) → Fin (n+1) → BitVec k)
    (h : Matches Y) (hc : ∀ x r j, xorSum (fun i => Y x r i j) = total x j) :
    (2 ^ (k-1)) ^ (n * (n+1) / 2) ≤ Fintype.card R := by
  have hd (x r) : (∑ i, (show Fin (n+1) → XorWord k from Y x r i)) = target x := by
    funext j
    rw [Finset.sum_apply]
    exact (xorSum_eq_sum _).symm.trans (hc x r j)
  let e (a : {v : BitVec k // par v = false}) : XorWord k := a.val
  have hm (i : Point n) (a : {v : BitVec k // par v = false}) :
      Move (record Y) i (e a) := by
    obtain ⟨w,hw⟩ := exists_double_of_par a.property
    have hh := translate (Y := Y) h hd i w
    exact (congrArg (Move (record Y) i) (show e a = doubled w from hw)).mpr hh
  have le := card_of_moves (record Y) e (fun _ _ he => Subtype.ext he) hm
  rw [card_even,show Fintype.card (Point n) = n * (n+1) / 2 by
    have := count_points n
    omega] at le
  exact le

section

variable {W : Type} {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W}

/-- Actual wires hold all the Boolean prefix sharings. The last prefix is
the output. Changing one share preserves joint support at all other indices. -/
def StoresPrefixes (G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W) : Prop :=
  ∃ w : Fin (n+1) → Fin (n+1) → W, (∀ i, w i (Fin.last n) = G.out 0 i) ∧
    let Y := fun (x : Fin (n+1) → BitVec k) r i j => G.wire (w i j) (fun _ => x) r
    Matches Y ∧ ∀ x r j, xorSum (fun i => Y x r i j) = total x j

/-- The last prefix gives the full A2B conversion. -/
theorem StoresPrefixes.implements (h : StoresPrefixes G) :
    Implements G (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) fun s => s := by
  obtain ⟨w,hw,_,hc⟩ := h
  intro x r i
  have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
  have hh := hc (x 0) r (Fin.last n)
  simp only [hw,hx,total,Fin.val_last,ite_eq_left (Nat.le_of_lt_succ (Fin.isLt _))] at hh
  rw [Subsingleton.elim i 0]
  exact hh

/-- For n plus one shares the tape must cover the triangular array, rounded
to whole random words. At width at least two this gives a quadratic lower bound. -/
theorem quadratic (hk : 2 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n+1) (n+1))
    (h : StoresPrefixes (c.toGadget (wordInterp k))) :
    n * (n+1) / 2 - n * (n+1) / 2 / k ≤ c.randCount ∧ n * (n+1) ≤ 4 * c.randCount := by
  obtain ⟨w,_,hm,hc⟩ := h
  have ht := card _ hm hc
  rw [Fintype.card_fun,card_word,Fintype.card_fin,← pow_mul,← pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at ht
  have hle := (word_rounding (show 1 ≤ k by omega) _ _).mp ht
  have hdiv : n * (n+1) / 2 / k ≤ n * (n+1) / 2 / 2 :=
    Nat.div_le_div_left hk (by decide)
  have := count_points n
  omega

end

end PrefixTape

end Masking.PINILimits
