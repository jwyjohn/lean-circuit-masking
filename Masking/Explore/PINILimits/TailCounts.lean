/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Tight

/-!
# A single table of counts for all inputs

At full PINI order the count for a prescribed tuple of the last n
outputs depends only on the differences of the low bits from their
input bits. The table is independent of the input. With n random
words and positive width its entries sum to exactly 2^n.
-/

@[expose] public section

namespace Masking.PINILimits

variable {n k : ℕ} {R W : Type*} [Fintype R] [DecidableEq W]

namespace TailCounts

section Generic

variable {V : Type*} [AddCommGroup V] [DecidableEq V]
  {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) V R W} {I : Encoding (n+1) V}

omit [DecidableEq W] in
private theorem full (hc : Implements G I (addEncoding (n+1) V) fun s => s)
    (a v : Fin (n+1) → V) (hv : ∑ i, v i = I.decode a) :
    count (fun r => G.output (fun _ => a) r 0) v =
      count (fun r (j : Fin n) => G.output (fun _ => a) r 0 j.succ) (fun j => v j.succ) := by
  refine congrArg Finset.card (Finset.filter_congr fun r _ => ⟨fun e => ?_,fun e => ?_⟩)
  · exact funext fun j => congrFun e j.succ
  · refine MixedPINI.addEncoding_fixesShare (n+1) V 0 _ _ ((hc _ r 0).trans hv.symm) ?_
    intro j
    induction j using Fin.cases with
    | zero => simp
    | succ j => exact fun _ => congrFun e j

private theorem translated (hc : Implements G I (addEncoding (n+1) V) fun s => s)
    (hp : IsPINI G n) (p : V → Bool) (hp0 : p 0 = false)
    (ha : ∀ u v, p (u + v) = (p u ^^ p v))
    (hd : ∀ (a : Fin (n+1) → V) i c,
      p (I.decode (Function.update a i c) - I.decode a) = (p c ^^ p (a i)))
    (he : ∀ a u v, (∀ j : Fin n, p (u j) = p (v j)) →
      count (fun r (j : Fin n) => G.output (fun _ => a) r 0 j.succ) u =
      count (fun r (j : Fin n) => G.output (fun _ => a) r 0 j.succ) v)
    (a : Fin (n+1) → V) (u z : Fin n → V)
    (hz : ∀ j, p (z j) = (p (u j) ^^ p (a j.succ))) :
    count (fun r (j : Fin n) => G.output (fun _ => a) r 0 j.succ) u =
      count (fun r (j : Fin n) => G.output 0 r 0 j.succ) z := by
  let f (x : Fin (n+1) → V) (r : R) (j : Fin n) := G.output (fun _ => x) r 0 j.succ
  have step (S : Finset (Fin (n+1))) (x : Fin (n+1) → V)
      (hx : ∀ i, i ∉ S → x i = 0) (w : Fin n → V)
      (hw : ∀ j, p (z j) = (p (w j) ^^ p (x j.succ))) :
      count (f x) w = count (f 0) z := by
    induction S using Finset.induction_on generalizing x w with
    | empty =>
      have e : x = 0 := funext fun i => hx i (by simp)
      subst x
      exact he _ _ _ (fun j => by simpa [hp0] using (hw j).symm)
    | insert i S hi ih =>
      let v : Fin (n+1) → V := Fin.cons (I.decode x - ∑ j, w j) w
      have hv : ∑ j, v j = I.decode x := by simp [v,Fin.sum_univ_succ]
      let y := Function.update x i 0
      let d := I.decode y - I.decode x
      let t := v + Pi.single i d
      have ht : ∑ j, t j = I.decode y := by simp [t,d,Finset.sum_add_distrib,hv]
      have e := count_output_update hc hp (by simp) i x 0 v hv
      rw [full hc x v hv,full hc y t ht] at e
      refine Eq.trans (by simpa only [v,Fin.cons_succ] using e :
        count (f x) w = count (f y) (fun j => t j.succ)) (ih y ?_ _ ?_)
      · intro j hj
        by_cases eq : j = i
        · simp [y,eq]
        rw [show y j = x j from Function.update_of_ne eq _ _]
        exact hx j (by simp [eq,hj])
      · intro j
        have hvj : v j.succ = w j := by simp [v]
        rw [hw j]
        by_cases eq : j.succ = i
        · subst i
          simp [t,d,y,hvj,ha,hd,hp0]
        · simp [t,y,eq,hvj]
  exact step Finset.univ a (by simp) u hz

end Generic

variable (G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W)

/-- Number of tapes giving the specified tail at a fixed input. -/
def multiplicity (a : Fin (n+1) → BitVec k) (u : Fin n → BitVec k) :=
  count (fun r (j : Fin n) => G.output (fun _ => a) r 0 j.succ) u

/-- Low-bit changes in the last n positions. -/
def changes (a : Fin (n+1) → BitVec k) (u : Fin n → BitVec k) (j : Fin n) :=
  par (u j) ^^ par (a j.succ)

/-- The table uses representatives with all higher bits zero at the zero input. -/
def table (b : Fin n → Bool) : ℕ :=
  multiplicity G 0 (fun j => if b j then 1 else 0)

private theorem bit (hk : 1 ≤ k) (b : Bool) : par (if b then 1 else 0 : BitVec k) = b := by
  have h : 0 < k := hk
  cases b <;> simp [par,h]

/-- For B2A a single table determines every tail count at every input. -/
theorem b2a (hk : 1 ≤ k)
    (hc : Implements G (xorEncoding (n+1) k) (addEncoding (n+1) (BitVec k)) fun s => s)
    (hp : IsPINI G n) (a : Fin (n+1) → BitVec k) (u : Fin n → BitVec k) :
    multiplicity G a u = table G (changes a u) := by
  refine translated hc hp par par_zero par_add ?_
    (fun x => evenInvariant_outputs_b2a hc hp (fun _ => x)) a u _ (fun j => bit hk _)
  intro x i c
  change par (xorSum (Function.update x i c) - xorSum x) = _
  rw [par_sub,par_xorSum_eq_par_sum,par_xorSum_eq_par_sum,sum_update_eq,par_add,par_sub]
  cases par (∑ i, x i) <;> cases par c <;> cases par (x i) <;> rfl

/-- For A2B the same table rule uses the low-bit changes for XOR shares. -/
theorem a2b (hk : 1 ≤ k)
    (hc : Implements G (addEncoding (n+1) (BitVec k)) (xorEncoding (n+1) k) fun s => s)
    (hp : IsPINI G n) (a : Fin (n+1) → BitVec k) (u : Fin n → BitVec k) :
    multiplicity G a u = table G (changes a u) := by
  have he := evenInvariant_outputs_a2b hc hp
  rw [xorEncoding_eq_addEncoding] at hc
  let _ : DecidableEq (XorWord k) := inferInstanceAs (DecidableEq (BitVec k))
  refine translated (V := XorWord k) (G := G) hc hp par par_zero par_xor ?_
    (fun x => he (fun _ => x)) a u _ (fun j => bit hk _)
  intro x i c
  change Fin (n+1) → BitVec k at x
  change BitVec k at c
  change par ((∑ j, Function.update x i c j) ^^^ ∑ j, x j) = _
  rw [par_xor,sum_update_eq,par_add,par_sub]
  cases par (∑ i, (x i : BitVec k)) <;> cases par c <;> cases par (x i) <;> rfl

omit [DecidableEq W] in
/-- The sum of the table is the number of tapes divided by the number
of high-bit tuples. -/
theorem total (hk : 1 ≤ k) (he : EvenInvariant fun r (j : Fin n) => G.output 0 r 0 j.succ) :
    (2 ^ (k-1)) ^ n * ∑ b, table G b = Fintype.card R := by
  let f (r : R) (j : Fin n) := G.output 0 r 0 j.succ
  rw [Finset.mul_sum,← sum_count f,
    ← Finset.sum_fiberwise (s := Finset.univ) (g := fun (u : Fin n → BitVec k) j => par (u j))]
  apply Finset.sum_congr rfl
  intro b _
  let A := Finset.univ.filter fun u : Fin n → BitVec k => (fun j => par (u j)) = b
  have hc : A.card = (2 ^ (k-1)) ^ n := by
    have e : A = Fintype.piFinset fun j => Finset.univ.filter fun w : BitVec k => par w = b j := by
      ext u
      simp [A,Fintype.mem_piFinset,funext_iff]
    rw [e,Fintype.card_piFinset]
    simp [card_filter_par hk]
  change _ = ∑ u ∈ A, count f u
  rw [Finset.sum_congr rfl (g := fun _ => table G b) (fun u hu => ?_)]
  · rw [Finset.sum_const,smul_eq_mul,hc]
  · exact he u _ fun j => (congrFun (Finset.mem_filter.mp hu).2 j).trans (bit hk (b j)).symm

variable (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (n+1) (n+1))

/-- At positive width, with n declared random words and parity invariance at
zero input, the entries of the table sum to 2^n. The parity hypothesis is
essential. -/
theorem total_words (hk : 1 ≤ k) (hr : c.randCount = n)
    (he : EvenInvariant fun r (j : Fin n) => (c.toGadget (wordInterp k)).output 0 r 0 j.succ) :
    ∑ b, table (c.toGadget (wordInterp k)) b = 2 ^ n := by
  have h := total (c.toGadget (wordInterp k)) hk he
  rw [Fintype.card_fun,card_word,Fintype.card_fin] at h
  conv_rhs at h => rw [hr]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 ^ (k-1)) ^ n)
  rw [h,← mul_pow,← pow_succ,Nat.sub_add_cancel hk]

/-- Assume parity invariance of the tail at zero input and width greater than n.
An entry greater than 2^n characterizes a circuit with more than n declared
random words. Counts include unused tape coordinates. -/
theorem more_words_iff (hk : n < k)
    (he : EvenInvariant fun r (j : Fin n) => (c.toGadget (wordInterp k)).output 0 r 0 j.succ) :
    n+1 ≤ c.randCount ↔ ∃ b, 2 ^ n < table (c.toGadget (wordInterp k)) b := by
  have h := total (c.toGadget (wordInterp k)) (by omega) he
  rw [Fintype.card_fun,card_word,Fintype.card_fin] at h
  have p : (2 ^ (k-1)) ^ n * 2 ^ n = (2 ^ k) ^ n := by
    rw [← mul_pow,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  constructor
  · intro hr
    by_contra! hb
    have b := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hb b)
    rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin] at b
    have l := Nat.mul_le_mul_left ((2 ^ (k-1)) ^ n) b
    rw [h,← mul_assoc,p] at l
    apply Nat.not_lt_of_le l
    calc
      _ < (2 ^ k) ^ n * 2 ^ k := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_right (by decide) hk) (by positivity)
      _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by positivity) hr
  · rintro ⟨b,hb⟩
    have l := hb.trans_le (Finset.single_le_sum (f := table (c.toGadget (wordInterp k)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
    have m := Nat.mul_lt_mul_of_pos_left l (by positivity : 0 < (2 ^ (k-1)) ^ n)
    rw [p,h] at m
    exact (Nat.pow_lt_pow_iff_right (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2))).mp m

/-- For a correct three-share 2-PINI conversion at width at least three,
five different tapes giving the same two tail outputs at any one input
force at least three declared random words. The correctness and PINI
hypotheses are required. -/
theorem three_le_of_five (hk : 3 ≤ k)
    (d : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 3 3)
    (hc : Implements (d.toGadget (wordInterp k)) (addEncoding 3 (BitVec k)) (xorEncoding 3 k)
        (fun s => s) ∨
      Implements (d.toGadget (wordInterp k)) (xorEncoding 3 k) (addEncoding 3 (BitVec k))
        (fun s => s))
    (hp : IsPINI (d.toGadget (wordInterp k)) 2) (x : Fin 3 → BitVec k)
    (t : Fin 5 → Fin d.randCount → BitVec k) (ht : Function.Injective t)
    (h : ∀ i (j : Fin 2), (d.toGadget (wordInterp k)).output (fun _ => x) (t i) 0 j.succ =
      (d.toGadget (wordInterp k)).output (fun _ => x) (t 0) 0 j.succ) :
    3 ≤ d.randCount := by
  let D := d.toGadget (wordInterp k)
  let u (j : Fin 2) := D.output (fun _ => x) (t 0) 0 j.succ
  have h5 : 5 ≤ multiplicity D x u := by
    have hs : Finset.univ.image t ⊆ Finset.univ.filter fun r =>
        (fun j : Fin 2 => D.output (fun _ => x) r 0 j.succ) = u := by
      intro r hr
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext (h i)⟩
    have l := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ ht,Finset.card_univ,Fintype.card_fin] at l
    exact l
  rcases hc with ha | hb
  · rw [a2b D (by omega) ha hp] at h5
    exact (more_words_iff d hk (evenInvariant_outputs_a2b ha hp 0)).mpr ⟨_,h5⟩
  · rw [b2a D (by omega) hb hp] at h5
    exact (more_words_iff d hk (evenInvariant_outputs_b2a hb hp 0)).mpr ⟨_,h5⟩

end TailCounts

end Masking.PINILimits
