/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.PrefixTrees
public import Masking.Explore.PINILimits.CarryProof
public import Masking.Explore.PINILimits.OverflowProof
public import Masking.Explore.PINILimits.Patterns

/-!
# Three shares and one auxiliary product

Take a rectangle on each edge of the triangle of input indices.
Their effects on the conversion outputs cancel. A sharing of a product
on just one edge changes on that edge. Thus different product masks
need different tapes even at a fixed output.
-/

@[expose] public section

namespace Masking.PINILimits

open Joint TailCounts

variable {k m : ℕ} {R W : Type}
  {G : Gadget (Fin 1) (Fin 1) 3 3 (BitVec k) R W}

/-- The exact two-word minima in both directions at widths three and four. -/
theorem three_share_minima (hk : 3 ≤ k) (hu : k ≤ 4) :
    IsLeast (wordCosts 2 k (addEncoding 3 (BitVec k)) (xorEncoding 3 k)) 2 ∧
    IsLeast (wordCosts 2 k (xorEncoding 3 k) (addEncoding 3 (BitVec k))) 2 := by
  rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
  · exact ⟨isLeast_randCount_isPINI_a2b_three_three,isLeast_randCount_isPINI_b2a_three_three⟩
  · exact ⟨isLeast_randCount_isPINI_a2b_three_four,isLeast_randCount_isPINI_b2a_three_four⟩

/-- A shared bitwise product on indices zero and one. On any change of one
input share, preserve the joint support of outputs and auxiliary values
at the other two indices. -/
def PairProduct (G : Gadget (Fin 1) (Fin 1) 3 3 (BitVec k) R W) (m : ℕ) : Prop :=
  ∃ z : (Fin 3 → BitVec k) → R → Fin 3 → BitVec m,
    (∀ x r, xorSum (z x r) = (x 0 &&& x 1).setWidth m) ∧
    Matches (fun x r i => (G.output (fun _ => x) r 0 i,z x r i))

namespace PairProduct

variable {V : Type} [AddCommGroup V]

private theorem edge {D : (Fin 3 → BitVec k) → V}
    {Y : (Fin 3 → BitVec k) → R → Fin 3 → V}
    (h : Matches Y) (hd : ∀ x r, ∑ l, Y x r l = D x)
    (i j : Fin 3) (hne : i ≠ j) (a : BitVec k) (r : R) :
    ∃ s, Y 0 s = Y 0 r + Pi.single i (diff D i j a a) - Pi.single j (diff D i j a a) := by
  obtain ⟨s,hs,hu⟩ := rectangle h hd hne a a r
  refine ⟨s,?_⟩
  let v := Y 0 s - (Y 0 r + Pi.single i (diff D i j a a) - Pi.single j (diff D i j a a))
  have hv (l : Fin 3) (hl : l ≠ j) : v l = 0 := by
    by_cases hi : l = i
    · subst l
      simp [v,hne,hs]
    simp [v,hi,hl,hu l hi hl]
  have hz : ∑ l, v l = 0 := by
    simp [v,Finset.sum_sub_distrib,Finset.sum_add_distrib,hd]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun l _ => hv l)] at hz
  apply sub_eq_zero.mp
  exact funext fun l => if hl : l = j then hl.symm ▸ hz else hv l hl

private def prod (m : ℕ) (x : Fin 3 → BitVec k) : BitVec m := (x 0 &&& x 1).setWidth m

private theorem triangle (hm : m ≤ k) (D : (Fin 3 → BitVec k) → V)
    (Y : (Fin 3 → BitVec k) → R → Fin 3 → V × XorWord m)
    (h : Matches Y) (hd : ∀ x r, ∑ l, Y x r l = (D x,prod m x))
    (he : ∀ a, diff D 0 1 a a = diff D 1 2 a a ∧ diff D 1 2 a a = diff D 2 0 a a)
    (r : R) (w : BitVec m) :
    ∃ s, (∀ j, (Y 0 s j).1 = (Y 0 r j).1) ∧
      (Y 0 s 0).2 = (Y 0 r 0).2 + (show XorWord m from w) := by
  let a := w.setWidth k
  let H (x) : V × XorWord m := (D x,prod m x)
  obtain ⟨s,hs⟩ := edge (D := H) h hd 0 1 (by decide) a r
  obtain ⟨t,ht⟩ := edge (D := H) h hd 1 2 (by decide) a s
  obtain ⟨u,hu⟩ := edge (D := H) h hd 2 0 (by decide) a t
  have e (i j) : (diff H i j a a).1 = diff D i j a a := rfl
  have p : (diff H 0 1 a a).2 = (show XorWord m from w) := by
    change ((prod m (Pi.single 0 a) : BitVec m) ^^^ prod m (0 : Fin 3 → BitVec k)) ^^^
      ((prod m (Pi.single 1 a) : BitVec m) ^^^ prod m (pair 0 1 a a)) = w
    simp [prod,pair,a,BitVec.setWidth_setWidth_of_le _ hm]
  have q : (diff H 2 0 a a).2 = 0 := by
    change ((prod m (Pi.single 2 a) : BitVec m) ^^^ prod m (0 : Fin 3 → BitVec k)) ^^^
      ((prod m (Pi.single 0 a) : BitVec m) ^^^ prod m (pair 2 0 a a)) = 0
    simp [prod,pair]
  refine ⟨u,fun j => ?_,?_⟩
  · rw [hu,ht,hs]
    fin_cases j <;> simp [e,(he a).1,(he a).2]
  · rw [hu,ht,hs]
    simp [p,q]

variable (hc : Implements G (addEncoding 3 (BitVec k)) (xorEncoding 3 k) (fun s => s) ∨
    Implements G (xorEncoding 3 k) (addEncoding 3 (BitVec k)) (fun s => s))

include hc in
/-- Every zero-input output has at least one distinct tape per auxiliary
mask value. This argument uses correctness and joint matching alone. -/
theorem collisions (hm : m ≤ k) (h : PairProduct G m) (r : R) :
    ∃ t : BitVec m → R, Function.Injective t ∧ ∀ w, G.output 0 (t w) 0 = G.output 0 r 0 := by
  obtain ⟨z,hz,hmatch⟩ := h
  have move (w : BitVec m) :
      ∃ s, (∀ j, G.output 0 s 0 j = G.output 0 r 0 j) ∧ z 0 s 0 = z 0 r 0 ^^^ w := by
    rcases hc with ha | hb
    · let D (x : Fin 3 → BitVec k) : XorWord k := Finset.sum (M := BitVec k) Finset.univ x
      let Y (x) (s : R) (j : Fin 3) : XorWord k × XorWord m :=
        (G.output (fun _ => x) s 0 j,z x s j)
      refine triangle hm D Y hmatch ?_ ?_ r w
      · intro x s
        apply Prod.ext
        · rw [Prod.fst_sum]
          exact (xorSum_eq_sum _).symm.trans (ha (fun _ => x) s 0)
        · rw [Prod.snd_sum]
          exact (xorSum_eq_sum _).symm.trans (hz x s)
      · intro a
        simp [D,diff,pair,Finset.sum_add_distrib]
    · let Y (x) (s : R) (j : Fin 3) : BitVec k × XorWord m :=
        (G.output (fun _ => x) s 0 j,z x s j)
      refine triangle hm xorSum Y hmatch ?_ ?_ r w
      · intro x s
        apply Prod.ext
        · rw [Prod.fst_sum]
          exact hb (fun _ => x) s 0
        · rw [Prod.snd_sum]
          exact (xorSum_eq_sum _).symm.trans (hz x s)
      · intro a
        simp [diff,pair,Pi.single_apply,xorSum_succ]
  choose t ht hz' using move
  refine ⟨t,fun a b e => ?_,fun w => funext (ht w)⟩
  have eq := (hz' a).symm.trans ((congrArg (fun s => z 0 s 0) e).trans (hz' b))
  simpa only [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] using
    congrArg (fun u => z 0 r 0 ^^^ u) eq

variable [Fintype R] [DecidableEq W]

include hc in
private theorem law (hk : 1 ≤ k) (hp : IsPINI G 2) (x u) :
    multiplicity (n := 2) G x u = table G (changes x u) :=
  hc.elim (fun h => a2b G hk h hp x u) (fun h => b2a G hk h hp x u)

private def out (G : Gadget (Fin 1) (Fin 1) 3 3 (BitVec k) R W) (x : Fin 3 → BitVec k)
    (r : R) := G.output (fun _ => x) r 0

include hc in
private theorem masks (hk : 1 ≤ k) (hp : IsPINI G 2)
    (ht : ∀ b : Fin 2 → Bool, 0 < table G b → 2^m ≤ table G b) :
    ∃ a : (Fin 3 → BitVec k) → R → BitVec m, ∀ x r w,
      ∃ s, out G x s = out G x r ∧ a x s = w := by
  classical
  let tail (x r) (j : Fin 2) := out G x r j.succ
  let F (x : Fin 3 → BitVec k) (u : Fin 2 → BitVec k) := {s : R // tail x s = u}
  have get (x u) (hu : ∃ r, tail x r = u) : Nonempty (BitVec m ↪ F x u) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [card_word,Fintype.card_subtype]
    change _ ≤ multiplicity G x u
    have pos : 0 < multiplicity G x u := by
      obtain ⟨r,hr⟩ := hu
      exact Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
    rw [law hc hk hp] at pos ⊢
    exact ht _ pos
  let f (x u) (hu : ∃ r, tail x r = u) := Classical.choice (get x u hu)
  let a (x : Fin 3 → BitVec k) (r : R) :=
    Function.invFun (f x (tail x r) ⟨r,rfl⟩) (⟨r,rfl⟩ : F x (tail x r))
  refine ⟨a,fun x r w => ?_⟩
  let s := f x (tail x r) ⟨r,rfl⟩ w
  refine ⟨s.val,?_,?_⟩
  · have eq (j : Fin 3) : j ≠ 0 → out G x s.val j = out G x r j := by
      induction j using Fin.cases with
      | zero => simp
      | succ j => exact fun _ => congrFun s.property j
    rcases hc with h | h
    · exact MixedPINI.xorEncoding_fixesShare 3 k 0 _ _
        ((h (fun _ => x) s.val 0).trans (h (fun _ => x) r 0).symm) eq
    · exact MixedPINI.addEncoding_fixesShare 3 (BitVec k) 0 _ _
        ((h (fun _ => x) s.val 0).trans (h (fun _ => x) r 0).symm) eq
  · have aux (u : Fin 2 → BitVec k) (hu : ∃ r, tail x r = u)
        (z : F x u) : a x z.val = Function.invFun (f x u hu) z := by
      obtain ⟨z,hz⟩ := z
      subst u
      rfl
    rw [aux _ ⟨r,rfl⟩ s]
    exact Function.leftInverse_invFun (f x _ ⟨r,rfl⟩).injective w

include hc in
/-- Exact number of tapes per attainable output needed to keep m product
bits with joint matching. Only the zero-input table is required. -/
theorem iff_table (hk : 1 ≤ k) (hm : m ≤ k) (hp : IsPINI G 2) :
    PairProduct G m ↔ ∀ b : Fin 2 → Bool, 0 < table G b → 2^m ≤ table G b := by
  classical
  constructor
  · intro h b hb
    obtain ⟨r,hr⟩ := Finset.card_pos.mp hb
    obtain ⟨t,hi,he⟩ := collisions hc hm h r
    let f (s : R) (j : Fin 2) := G.output 0 s 0 j.succ
    let u (j : Fin 2) : BitVec k := if b j then 1 else 0
    have eq : f r = u := (Finset.mem_filter.mp hr).2
    have sub : Finset.univ.image t ⊆ Finset.univ.filter fun s => f s = u := by
      intro s hs
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (funext fun j : Fin 2 => congrFun (he w) j.succ).trans eq⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,card_word] at le
    exact le
  · intro ht
    obtain ⟨a,ha⟩ := masks hc hk hp ht
    let z (x : Fin 3 → BitVec k) (r : R) := ![prod m x ^^^ a x r, a x r, (0 : BitVec m)]
    refine ⟨z,fun x r => by simp [z,xorSum_succ,prod,BitVec.xor_assoc],?_⟩
    intro i x y h r
    let S := Finset.univ.erase i
    obtain ⟨e,he⟩ := (simulatable_outputs_of_isPINI hp S (by simp [S])
      (fun _ => x) (fun _ => y) (fun _ j hj => h j (Finset.mem_erase.mp hj).1)).exists_equiv
    let w := if i = 1 then prod m y ^^^ (prod m x ^^^ a x r) else a x r
    obtain ⟨s,hs,hw⟩ := ha y (e r) w
    refine ⟨s,fun j hj => Prod.ext ?_ ?_⟩
    · exact (congrFun hs j).trans (congrFun (he r)
        (0,⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩))
    · change z y s j = z x r j
      have hp' : i = 2 → prod m x = prod m y := by
        rintro rfl
        rw [prod,prod,h 0 (by decide),h 1 (by decide)]
      simp only [z,hw,w]
      fin_cases i <;> fin_cases j <;> simp_all [← BitVec.xor_assoc]

/-- At width at least three the auxiliary product on three bits
forces three random words in either direction. -/
theorem three_words (hk : 3 ≤ k) (c : UnaryCircuit 2 k)
    (hconv : Implements (c.toGadget (wordInterp k)) (addEncoding 3 (BitVec k))
        (xorEncoding 3 k) (fun s => s) ∨
      Implements (c.toGadget (wordInterp k)) (xorEncoding 3 k)
        (addEncoding 3 (BitVec k)) (fun s => s))
    (hp : IsPINI (c.toGadget (wordInterp k)) 2)
    (h : PairProduct (c.toGadget (wordInterp k)) 3) : 3 ≤ c.randCount := by
  obtain ⟨t,hi,he⟩ := collisions hconv hk h 0
  let g (i : Fin 5) := BitVec.ofNat 3 i.val
  have hg : Function.Injective g := by
    change ∀ ⦃i j : Fin 5⦄, BitVec.ofNat 3 i.val = BitVec.ofNat 3 j.val → i = j
    decide
  exact three_le_of_five hk c hconv hp 0 (t ∘ g) (hi.comp hg)
    (fun i j => congrFun ((he (g i)).trans (he (g 0)).symm) j.succ)

/-- Preserving all low bits leaves room for exactly two product bits
on a two-word tape. -/
theorem two_bits (hk : 3 ≤ k) (c : UnaryCircuit 2 k)
    (hconv : Implements (c.toGadget (wordInterp k)) (addEncoding 3 (BitVec k))
        (xorEncoding 3 k) (fun s => s) ∨
      Implements (c.toGadget (wordInterp k)) (xorEncoding 3 k)
        (addEncoding 3 (BitVec k)) (fun s => s))
    (hp : IsPINI (c.toGadget (wordInterp k)) 2)
    (hr : c.randCount = 2)
    (hz : ∀ r i, par ((c.toGadget (wordInterp k)).output 0 r 0 i) = false) :
    PairProduct (c.toGadget (wordInterp k)) 2 ∧ ¬ PairProduct (c.toGadget (wordInterp k)) 3 := by
  refine ⟨(iff_table hconv (by omega) (by omega) hp).mpr ?_,
    fun h => by have := three_words hk c hconv hp h; omega⟩
  intro b hb
  let D := c.toGadget (wordInterp k)
  have he : EvenInvariant fun r (i : Fin 2) => D.output 0 r 0 i.succ :=
    hconv.elim (fun h => evenInvariant_outputs_a2b h hp 0)
      (fun h => evenInvariant_outputs_b2a h hp 0)
  have e := total_words c (by omega) hr he
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun a _ hab => ?_)] at e
  · exact e.ge
  by_contra! h
  exact hab ((PrefixTape.preserved_table (by omega) hz a (Nat.pos_of_ne_zero h)).trans
    (PrefixTape.preserved_table (by omega) hz b hb).symm)

/-- At three shares a prefix extension costs exactly as much tape per
output as the low k minus one bits of the shared product. -/
theorem iff_extension (hk : 1 ≤ k)
    (ha : Implements G (addEncoding 3 (BitVec k)) (xorEncoding 3 k) fun s => s)
    (hp : IsPINI G 2) : PairProduct G (k-1) ↔ PrefixTape.Extends G := by
  rw [iff_table (.inl ha) hk (Nat.sub_le _ _) hp,PrefixTape.extends_iff ha hp,
    show PrefixTape.pairsBefore 2 = 1 from rfl,pow_one]

end PairProduct

/-- Each four-bit cycle preserves the low bit of every input share. -/
theorem cycleFour_par (d : Bool) (x : Fin 1 → Fin 3 → BitVec 4)
    (r : Fin 2 → BitVec 4) (i : Fin 3) :
    par (((cycleFour d).toGadget (wordInterp 4)).output x r 0 i) = par (x 0 i) := by
  obtain ⟨t,rfl⟩ := Overflow.physical.surjective r
  have e := congrFun (congrFun (Overflow.output d i) (x 0)) t
  unfold Layers.value at e
  rw [show (fun _ : Fin 1 => x 0) = x from
    funext fun j => congrArg x (Subsingleton.elim 0 j)] at e
  exact (congrArg par e).trans (Overflow.result_low d (x 0) t i)

/-- Both optimal cycles admit two jointly matched product bits in each
direction. A third such bit is impossible on their tapes. -/
theorem cycle_product_limit (d : Bool) :
    (PairProduct ((cycleThree d).toGadget (wordInterp 3)) 2 ∧
      ¬ PairProduct ((cycleThree d).toGadget (wordInterp 3)) 3) ∧
    (PairProduct ((cycleFour d).toGadget (wordInterp 4)) 2 ∧
      ¬ PairProduct ((cycleFour d).toGadget (wordInterp 4)) 3) := by
  constructor
  · refine PairProduct.two_bits le_rfl (cycleThree d) ?_ (cycleThree_isPINI d)
      (cycleThree_randCount d) (fun r i => (cycleThree_par d 0 r i).trans par_zero)
    cases d
    · exact .inr cycleThree_implements_b2a
    · exact .inl cycleThree_implements_a2b
  · refine PairProduct.two_bits (by decide) (cycleFour d) ?_ (cycleFour_isPINI d)
      (cycleFour_randCount d) (fun r i => (cycleFour_par d 0 r i).trans par_zero)
    cases d
    · exact .inr cycleFour_implements_b2a
    · exact .inl cycleFour_implements_a2b

end Masking.PINILimits
