/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Tight

/-!
# Conditioning a PINI conversion on one output share

Start with a correct `(t+1)`-PINI gadget with additive output. Fix one input
share at zero. A permutation identifies the fibres of its output share across
the remaining inputs. The proof constructs a gadget with identity output wires
and a fixed value at this position. The theorem gives correctness for the
modified decoder and order `t` on the chosen fibre, which can be empty.

For a nonempty finite tape space and positive order, failure of `Law D i j a 1`
at the indicated four inputs forces some output to vary at the zero input.
Conditioning on two distinct values gives disjoint nonempty tape spaces.
-/

@[expose] public section

namespace Masking.PINILimits

namespace Condition

variable {n t : ℕ} {V R W : Type*} [Fintype R] [DecidableEq V] [DecidableEq W]
  [AddCommGroup V] {D : Encoding n V} {G : Gadget (Fin 1) (Fin 1) n n V R W}

/-- Fix one input share at zero before decoding. -/
def fixInput (D : Encoding n V) (i : Fin n) : Encoding n V :=
  ⟨fun x => D.decode (Function.update x i 0)⟩

/-- The tapes giving the specified output share at the all-zero input. -/
def fibre (G : Gadget (Fin 1) (Fin 1) n n V R W) (i : Fin n) (v : V) : Finset R :=
  Finset.univ.filter fun r => G.output (fun _ _ => 0) r 0 i = v

/-- Conditioning costs one unit of the PINI order. The other input positions remain free. -/
theorem restrict (hc : Implements G D (addEncoding n V) fun s => s) (h : IsPINI G (t+1))
    (i : Fin n) (v : V) :
    ∃ K : Gadget (Fin 1) (Fin 1) n n V ↥(fibre G i v) (Fin n),
      Implements K (fixInput D i) (addEncoding n V) (fun s => s) ∧ IsPINI K t := by
  let z : Fin 1 → Fin n → V := fun _ _ => 0
  let fix (x : Fin 1 → Fin n → V) := fun _ : Fin 1 => Function.update (x 0) i 0
  have matchOne (x : Fin 1 → Fin n → V) :
      ∃ e : R ≃ R, ∀ r, G.output (fix x) (e r) 0 i = G.output z r 0 i := by
    obtain ⟨e,he⟩ := (simulatable_output_of_isPINI h (by omega) i z (fix x) (by
      intro _ j hj
      rw [Finset.mem_singleton.mp hj]
      simp [fix,z])).exists_equiv
    exact ⟨e,fun r => congrFun (he r) 0⟩
  choose e he using matchOne
  let K : Gadget (Fin 1) (Fin 1) n n V ↥(fibre G i v) (Fin n) :=
    { wire := fun j x r => G.output (fix x) (e x r.val) 0 j
      out := fun _ j => j }
  refine ⟨K,?_,?_⟩
  · intro x r l
    rw [Subsingleton.elim l 0]
    exact hc (fix x) (e x r.val) 0
  intro P A hPA
  refine ⟨P,le_rfl,fun x y hxy => ?_⟩
  let S := insert i (A ∪ P)
  have hs : S.card ≤ t + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (by omega)) _)
  obtain ⟨u,hu⟩ := (simulatable_outputs_of_isPINI h S hs (fix x) (fix y) (by
    intro _ j hj
    by_cases hj' : j = i
    · simp [fix,hj']
    · simp only [fix,Function.update_of_ne hj']
      exact hxy 0 j ((Finset.mem_insert.mp hj).resolve_left hj'))).exists_equiv
  have eq (r : R) (j : Fin n) (hj : j ∈ S) :
      G.output (fix y) (u r) 0 j = G.output (fix x) r 0 j :=
    congrFun (hu r) (0,⟨j,hj⟩)
  let d := (e x).trans (u.trans (e y).symm)
  have ed (r : R) : e y (d r) = u (e x r) := (e y).apply_symm_apply _
  have keep (r : R) : r ∈ fibre G i v ↔ d r ∈ fibre G i v := by
    have h' := eq (e x r) i (Finset.mem_insert_self _ _)
    rw [← ed, he, he] at h'
    simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (congrArg (· = v) h'.symm).to_iff
  refine sameDist_of_equiv (d.subtypeEquiv keep) fun r => funext fun w => ?_
  have hw : w.val ∈ S := by
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp w.property with hp | ha
    · exact Finset.mem_union_right _ hp
    · obtain ⟨⟨_,j⟩,hj,hw⟩ := Finset.mem_image.mp ha
      change j = w.val at hw
      exact hw ▸ Finset.mem_union_left _ (Finset.mem_product.mp hj).2
  change G.output (fix y) (e y (d r.val)) 0 w.val = G.output (fix x) (e x r.val) 0 w.val
  rw [ed,eq _ _ hw]

private def Constant (G : Gadget (Fin 1) (Fin 1) n n V R W) (x : Fin n → V) : Prop :=
  ∀ r s, G.output (fun _ => x) r 0 = G.output (fun _ => x) s 0

omit [AddCommGroup V] in
private theorem agree (h : IsPINI G t) (ht : 1 ≤ t) {x y : Fin n → V}
    (hx : Constant G x) (l : Fin n) (hl : x l = y l) (r s : R) :
    G.output (fun _ => x) r 0 l = G.output (fun _ => y) s 0 l := by
  obtain ⟨e,he⟩ := (simulatable_output_of_isPINI h ht l (fun _ => y) (fun _ => x) (by
    intro _ j hj
    rw [Finset.mem_singleton.mp hj]
    exact hl.symm)).exists_equiv
  exact (congrFun (hx r (e s)) l).trans (congrFun (he s) 0)

private theorem changeOne (hc : Implements G D (addEncoding n V) fun s => s)
    (h : IsPINI G t) (ht : 1 ≤ t) {x : Fin n → V} (hx : Constant G x) (i : Fin n) (a : V) :
    Constant G (Function.update x i a) := by
  intro r s
  apply MixedPINI.addEncoding_fixesShare n V i _ _ ((hc _ r 0).trans (hc _ s 0).symm)
  intro l hl
  have ha : x l = Function.update x i a l := (Function.update_of_ne hl _ _).symm
  exact (agree h ht hx l ha r r).symm.trans (agree h ht hx l ha r s)

private def corner (i j : Fin n) (a b : V) :=
  Function.update (Function.update (fun _ => (0 : V)) i a) j b

private def Law (D : Encoding n V) (i j : Fin n) (a : V) (m : ℕ) :=
  m • (D.decode (corner i j 0 0) + D.decode (corner i j a a)) =
    m • (D.decode (corner i j a 0) + D.decode (corner i j 0 a))

private theorem split [Nonempty R] (hc : Implements G D (addEncoding n V) fun s => s)
    (h : IsPINI G t) (ht : 1 ≤ t) {i j : Fin n} {a : V}
    (hn : ¬Law D i j a 1) :
    ∃ l r s, G.output (fun _ _ => 0) r 0 l ≠ G.output (fun _ _ => 0) s 0 l := by
  by_contra! hsame
  apply hn
  have h0 : Constant G (fun _ => 0) := fun r s => funext fun l => hsame l r s
  have hC (u v : V) : Constant G (corner i j u v) :=
    changeOne hc h ht (changeOne hc h ht h0 i u) j v
  obtain ⟨r⟩ := ‹Nonempty R›
  have dec (x : Fin n → V) : D.decode x = ∑ l, G.output (fun _ => x) r 0 l :=
    (hc (fun _ => x) r 0).symm
  unfold Law
  rw [one_smul,one_smul,dec,dec,dec,dec,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = j
  · subst l
    rw [agree h ht (hC 0 0) j (y := corner i j a 0) (by simp [corner]) r r,
      agree h ht (hC a a) j (y := corner i j 0 a) (by simp [corner]) r r]
  · rw [agree h ht (hC 0 0) l (y := corner i j 0 a) (by simp [corner,hl]) r r,
      agree h ht (hC a a) l (y := corner i j a 0) (by simp [corner,hl]) r r,add_comm]

private def Bound (D : Encoding n V) (A : Finset (Fin n)) (a : V) (m : ℕ) : Prop :=
  ∀ i ∉ A, ∀ j ∉ A, i ≠ j → ∀ N, Law D i j a N → m ∣ N

omit [DecidableEq V] in
private theorem Bound.fix {A : Finset (Fin n)} {a : V} {m : ℕ}
    (hd : Bound D A a m) (l : Fin n) : Bound (fixInput D l) (insert l A) a m := by
  intro i hi j hj hij N h
  simp only [Finset.mem_insert,not_or] at hi hj
  have clear (u v : V) : Function.update (corner i j u v) l 0 = corner i j u v := by
    have hz : corner i j u v l = 0 := by simp [corner,Ne.symm hi.1,Ne.symm hj.1]
    exact hz ▸ Function.update_eq_self l (corner i j u v)
  apply hd i hi.2 j hj.2 hij N
  simpa only [Law,fixInput,clear] using h

private theorem lower {W : Type} [DecidableEq W] [Nonempty R]
    {G : Gadget (Fin 1) (Fin 1) n n V R W} {A : Finset (Fin n)} {a : V} {m : ℕ}
    (hm : 1 < m) (hd : Bound D A a m) (ht : A.card + t + 1 < n)
    (hc : Implements G D (addEncoding n V) fun s => s) (h : IsPINI G (t+1)) :
    m * 2 ^ t ≤ Fintype.card R := by
  classical
  have chooseTwo (S : Finset (Fin n)) (hs : S.card + 1 < n) :
      ∃ i ∉ S, ∃ j ∉ S, i ≠ j := by
    have hp : 1 < Sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
    simpa only [Finset.mem_compl] using Finset.one_lt_card.mp hp
  induction t generalizing D R W A with
  | zero =>
    obtain ⟨i,hi,j,hj,hij⟩ := chooseTwo A (by omega)
    rw [pow_zero,mul_one]
    apply Nat.le_of_dvd Fintype.card_pos
    exact hd i hi j hj hij _ (card_nsmul_second_difference hc h le_rfl hij
      (fun _ => 0) 0 a 0 a)
  | succ t ih =>
    obtain ⟨i,hi,j,hj,hij⟩ := chooseTwo A (by omega)
    have hn : ¬Law D i j a 1 := fun he =>
      (Nat.not_le.mpr hm) (Nat.le_of_dvd (by decide) (hd i hi j hj hij _ he))
    obtain ⟨l,r,s,hrs⟩ := split hc h (by omega) hn
    let val := fun z => G.output (fun _ _ => 0) z 0 l
    have step (z : R) : m * 2 ^ t ≤ (fibre G l (val z)).card := by
      have hz : z ∈ fibre G l (val z) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      let _ : Nonempty ↥(fibre G l (val z)) := ⟨⟨z,hz⟩⟩
      obtain ⟨K,hK,hp⟩ := restrict hc h l (val z)
      have ha := Finset.card_insert_le l A
      rw [← Fintype.card_coe]
      exact ih (hd.fix l) (by omega) hK hp
    have dj : Disjoint (fibre G l (val r)) (fibre G l (val s)) := by
      refine Finset.disjoint_left.mpr fun z hr hs => hrs ?_
      exact (Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hs).2
    have hc' := (fibre G l (val r) ∪ fibre G l (val s)).card_le_univ
    rw [Finset.card_union_of_disjoint dj] at hc'
    rw [pow_succ,← mul_assoc,mul_two]
    exact (Nat.add_le_add (step r) (step s)).trans hc'

end Condition

open Condition

variable {n t k : ℕ} {R : Type*} {W : Type} [Fintype R] [Nonempty R] [DecidableEq W]

/-- For a correct t-PINI B2A gadget with a nonempty finite tape space, width
at least two and `1 ≤ t < n`, each extra order doubles this tape lower bound. -/
theorem mul_two_pow_le_card_of_isPINI_b2a (ht : 1 ≤ t) (hn : t < n) (hk : 2 ≤ k)
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    (hc : Implements G (xorEncoding n k) (addEncoding n (BitVec k)) fun s => s)
    (h : IsPINI G t) : 2 ^ (k - 1) * 2 ^ (t - 1) ≤ Fintype.card R := by
  obtain _ | t := t
  · omega
  have hm : 1 < 2 ^ (k - 1) := Nat.one_lt_two_pow (by omega)
  refine lower (A := ∅) (a := 1) hm ?_ (by simpa) hc h
  intro i _ j _ hij N hN
  have hd (a b : BitVec k) : (xorEncoding n k).decode (corner i j a b) = a ^^^ b := by
    change xorSum (Function.update (Function.update (fun _ : Fin n => 0) i a) j b) = _
    rw [xorSum_update,xorSum_update_zero,Function.update_of_ne hij.symm,zero_xor_word]
  unfold Law at hN
  rw [hd,hd,hd,hd] at hN
  exact two_pow_pred_dvd_of_nsmul N (by simpa using hN.symm)

/-- A correct t-PINI A2B gadget with a nonempty finite tape space, width at
least two and `1 ≤ t < n` needs at least one random bit per order. -/
theorem two_pow_le_card_of_isPINI_a2b (ht : 1 ≤ t) (hn : t < n) (hk : 2 ≤ k)
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W}
    (hc : Implements G (addEncoding n (BitVec k)) (xorEncoding n k) fun s => s)
    (h : IsPINI G t) : 2 ^ t ≤ Fintype.card R := by
  obtain _ | t := t
  · omega
  rw [Nat.pow_succ']
  rw [xorEncoding_eq_addEncoding] at hc
  let _ : DecidableEq (XorWord k) := inferInstanceAs (DecidableEq (BitVec k))
  refine lower (V := XorWord k) (G := G) (A := ∅) (a := (1 : BitVec k))
    (m := 2) (by decide) ?_ (by simpa) hc h
  intro i _ j _ hij N hN
  by_contra hodd
  have h1 : N % 2 = 1 := by omega
  have hd (a b : BitVec k) : (addEncoding n (BitVec k)).decode
      (corner (V := XorWord k) i j a b) = a + b := by
    change (∑ l, Function.update (Function.update (fun _ : Fin n => (0 : BitVec k)) i a) j b l)
      = a + b
    simp [sum_update_eq,Function.update_of_ne hij.symm]
  unfold Law at hN
  rw [xorWord_nsmul,xorWord_nsmul] at hN
  simp only [h1,↓reduceIte] at hN
  rw [xorWord_add,xorWord_add] at hN
  have key : ((0 : BitVec k) + 0) ^^^ (1 + 1) = (1 + 0) ^^^ (0 + 1) := by
    rw [← hd,← hd,← hd,← hd]
    exact hN
  exact word_two_ne_zero hk (by simpa using key)

open Cslib.Circuits

/-- For correct t-PINI B2A with `1 ≤ t < n` and `k ≥ 2`, the declared random
words supply at least `k+t-2` bits. -/
theorem bits_le_randCount_of_isPINI_b2a (ht : 1 ≤ t) (hn : t < n) (hk : 2 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (addEncoding n (BitVec k))
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) t) :
    k + t - 2 ≤ k * c.randCount := by
  have hN := mul_two_pow_le_card_of_isPINI_b2a ht hn hk hc h
  rw [Fintype.card_fun,card_word,Fintype.card_fin,← Nat.pow_mul,← Nat.pow_add] at hN
  rw [show k + t - 2 = k - 1 + (t - 1) by omega]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hN

/-- For correct t-PINI A2B with `1 ≤ t < n` and `k ≥ 2`, the declared random
words supply at least `t` bits. -/
theorem bits_le_randCount_of_isPINI_a2b (ht : 1 ≤ t) (hn : t < n) (hk : 2 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding n (BitVec k)) (xorEncoding n k)
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) t) : t ≤ k * c.randCount := by
  have hN := two_pow_le_card_of_isPINI_a2b ht hn hk hc h
  rw [Fintype.card_fun,card_word,Fintype.card_fin,← Nat.pow_mul] at hN
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hN

/-- For two-bit Boolean to arithmetic conversions the tape minimum is exact
at every order up to the share count minus one. -/
theorem isLeast_card_isPINI_b2a_width_two (ht : t ≤ n) :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
      (G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec 2) R W),
        Implements G (xorEncoding (n + 1) 2) (addEncoding (n + 1) (BitVec 2)) (fun s => s) ∧
          IsPINI G t ∧ Fintype.card R = c} (2 ^ t) := by
  constructor
  · exact ⟨Fin t → EvenWord 2,Fin (n+1),inferInstance,inferInstance,inferInstance,
      evenMaskB2AAt ht 2,evenMaskB2AAt_implements ht 2,evenMaskB2AAt_isPINI ht 2,
      by simpa using card_evenWords t 2⟩
  · rintro _ ⟨R,W,_,_,_,G,hc,h,rfl⟩
    cases t with
    | zero => exact Fintype.card_pos
    | succ t =>
      rw [pow_succ']
      exact mul_two_pow_le_card_of_isPINI_b2a (by omega) (by omega) le_rfl hc h

/-- The same exact tape minimum for two-bit arithmetic to Boolean conversions. -/
theorem isLeast_card_isPINI_a2b_width_two (ht : t ≤ n) :
    IsLeast {c : ℕ | ∃ (R W : Type) (_ : Fintype R) (_ : Nonempty R) (_ : DecidableEq W)
      (G : Gadget (Fin 1) (Fin 1) (n + 1) (n + 1) (BitVec 2) R W),
        Implements G (addEncoding (n + 1) (BitVec 2)) (xorEncoding (n + 1) 2) (fun s => s) ∧
          IsPINI G t ∧ Fintype.card R = c} (2 ^ t) := by
  constructor
  · exact ⟨Fin t → EvenWord 2,Fin (n+1),inferInstance,inferInstance,inferInstance,
      evenMaskA2BAt ht 2,evenMaskA2BAt_implements ht 2,evenMaskA2BAt_isPINI ht 2,
      by simpa using card_evenWords t 2⟩
  · rintro _ ⟨R,W,_,_,_,G,hc,h,rfl⟩
    cases t with
    | zero => exact Fintype.card_pos
    | succ t => exact two_pow_le_card_of_isPINI_a2b (by omega) (by omega) le_rfl hc h

end Masking.PINILimits
