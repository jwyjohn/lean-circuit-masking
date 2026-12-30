/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.DirectOutput
public import Masking.Explore.PINILimits.Tight

/-!
# The strong simulation budget at a direct merge

The right block has b positions. One cross product and one output
constrain two low bits in that block. The other b minus two positions
are wires. Their joint observation would require b input shares.
-/

@[expose] public section

namespace Masking.PINIConv.Direct

open BCZ PINILimits

variable {n b k : ℕ} {R W : Type} [Fintype R] [Nonempty R] [DecidableEq W]
  {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}

omit [DecidableEq W] in
/-- Every sharing of zero occurs on some tape at the zero input. -/
theorem realize_zero (h : HasUniformOutput G 0 0 (xorEncoding n k) 0)
    (v : Words n k) (hv : xorSum v = 0) : ∃ r, G.output 0 r 0 = v := by
  by_contra! hne
  have he := h v
  rw [(count_eq_zero_iff _ _).mpr hne, zero_mul] at he
  have hz := (Nat.mul_eq_zero.mp he.symm).resolve_right Fintype.card_pos.ne'
  exact (count_eq_zero_iff _ _).mp hz ⟨v,hv⟩ rfl

private theorem parity {x y : Words b k} (h : ∀ i, par (x i) = par (y i)) :
    par (xorSum x) = par (xorSum y) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [xorSum_succ, xorSum_succ y, par_xor, par_xor, h,
      ih (x := fun i => x i.succ) (y := fun i => y i.succ) (fun i => h _)]

private theorem odd (hk : 1 ≤ k) : par (1 : BitVec k) = true := by
  have h := par_xor_one hk 0
  rw [par_zero] at h
  simpa using h

/-- At zero input a merge can replace the right operand by any sharing of zero
while keeping the left operand fixed.
The low output bits on that block are the XORs of the two operands. -/
structure RightBlock (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W) (f : Fin b ↪ Fin n)
    (L : (Fin 1 → Words n k) → R → Words b k) (w : Fin b → W) : Prop where
  /-- The second operand decodes to the sum of the corresponding shares. -/
  sum : ∀ x r, xorSum (fun i => G.wire (w i) x r) = ∑ i, x 0 (f i)
  /-- Shifting the carries leaves the lowest bit unchanged. -/
  low : ∀ x r i, par (G.output x r 0 (f i)) = (par (L x r i) ^^ par (G.wire (w i) x r))
  /-- Any right sharing of zero can replace the right operand at zero input. -/
  replace : ∀ r (v : Words b k), xorSum v = 0 →
    ∃ s, L 0 s = L 0 r ∧ ∀ i, G.wire (w i) 0 s = v i
  /-- The first product contains every off-diagonal product. -/
  product : ∀ i j, i ≠ j → ∃ u, ∀ x r, G.wire u x r = L x r i &&& G.wire (w j) x r

variable {f : Fin b ↪ Fin n} {L : (Fin 1 → Words n k) → R → Words b k} {w : Fin b → W}

omit [DecidableEq W] in
private theorem active (h : RightBlock G f L w)
    (hu : HasUniformOutput G 0 0 (xorEncoding n k) 0)
    (hb : 2 ≤ b) (hn : b < n) (hk : 1 ≤ k) :
    ∃ r i j, i ≠ j ∧ par (L 0 r i) = true ∧ par (G.wire (w j) 0 r) = true := by
  let a : Fin b := ⟨0,by omega⟩
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.image f).card < (Finset.univ : Finset (Fin n)).card by
      simpa [Finset.card_image_of_injective _ f.injective])
  let v (i : Fin n) : BitVec k :=
    (if i = f a then 1 else 0) ^^^ (if i = z then 1 else 0)
  obtain ⟨r,hr⟩ := realize_zero hu v (by
    unfold v
    rw [xorSum_xor, ISW.xorSum_single, ISW.xorSum_single, BitVec.xor_self]
    rfl)
  have ex : ∃ i, par (L 0 r i) = true := by
    by_contra! he
    have e : par (xorSum (fun i => G.wire (w i) 0 r)) =
        par (xorSum (fun i => if i = a then (1 : BitVec k) else 0)) := by
      apply parity
      intro i
      have hv := h.low 0 r i
      have hne : f i ≠ z := fun eq => hz (eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      rw [hr] at hv
      simpa [v,hne,f.injective.eq_iff,he i] using hv.symm
    rw [h.sum, ISW.xorSum_single, odd hk] at e
    simp [par] at e
  obtain ⟨i,hi⟩ := ex
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset (Fin b)).card < Finset.univ.card by simp; omega)
  have hji : j ≠ i := by simpa using hj
  obtain ⟨s,hs,hw⟩ := h.replace r
    (fun l => (if l = i then 1 else 0) ^^^ (if l = j then 1 else 0))
    (by rw [xorSum_xor, ISW.xorSum_single, ISW.xorSum_single, BitVec.xor_self]; rfl)
  exact ⟨s,i,j,hji.symm,by rw [hs,hi],by simpa [hw,hji] using odd hk⟩

/-- With uniform output at zero, positive width and `2 ≤ b < n`, a right
block of length b prevents SNI at order b and above. -/
theorem RightBlock.not_isSNI (h : RightBlock G f L w)
    (hu : HasUniformOutput G 0 0 (xorEncoding n k) 0)
    (hb : 2 ≤ b) (hn : b < n) (hk : 1 ≤ k) : ¬ IsSNI G b := by
  obtain ⟨r,i,j,hij,hi,hj⟩ := active h hu hb hn hk
  obtain ⟨u,prod⟩ := h.product i j hij
  let A := (Finset.univ.erase i).erase j
  let P := insert u (A.image w)
  let O : Finset (Fin 1 × Fin n) := {(0,f i)}
  have ca : A.card = b-2 := by
    unfold A
    rw [Finset.card_erase_of_mem (by simp [hij.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have cp : P.card + 1 ≤ b := by
    have := Finset.card_insert_le u (A.image w)
    have : (A.image w).card ≤ A.card := Finset.card_image_le
    unfold P
    omega
  intro hs
  obtain ⟨S,cs,sim⟩ := hs P O (by simpa [O])
  obtain ⟨a,hmem,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (S 0).card < (Finset.univ.image f).card by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      have := cs 0
      omega)
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hmem
  let y : Fin 1 → Words n k := fun _ t => if t = f l then 1 else 0
  obtain ⟨e,he⟩ := (sim 0 y (by
    intro m t ht
    obtain rfl : m = 0 := Subsingleton.elim _ _
    have hne : t ≠ f l := by rintro rfl; contradiction
    simp [y,hne])).exists_equiv
  have eq (v) (hv : v ∈ P ∪ G.outWires O) : G.wire v y (e r) = G.wire v 0 r :=
    congrFun (he r) ⟨v,hv⟩
  have hu' := congrArg par (eq u (Finset.mem_union_left _ (Finset.mem_insert_self ..)))
  have pa (x z : BitVec k) : par (x &&& z) = (par x && par z) := by simp [par]
  rw [prod, prod, pa, pa, hi, hj] at hu'
  obtain ⟨hi',hj'⟩ := Bool.and_eq_true _ _ |>.mp hu'
  have ho : G.output y (e r) 0 (f i) = G.output 0 r 0 (f i) :=
    eq _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (show (0,f i) ∈ O by simp [O])))
  have hl := congrArg par ho
  rw [h.low,h.low,hi',hi] at hl
  have hh : par (xorSum (fun t => G.wire (w t) y (e r))) =
      par (xorSum (fun t => G.wire (w t) 0 r)) := by
    apply parity
    intro t
    by_cases ti : t = i
    · subst t
      simpa using hl
    by_cases tj : t = j
    · subst t
      exact hj'.trans hj.symm
    exact congrArg par (eq _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem w (show t ∈ A by simp [A,ti,tj])))))
  simp only [h.sum,y,f.injective.eq_iff,Pi.zero_apply,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const_zero,odd hk,par_zero] at hh
  contradiction

end Masking.PINIConv.Direct
