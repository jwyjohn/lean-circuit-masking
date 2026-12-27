/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2AAlt.Reach
public import Mathlib.Data.Fintype.Perm

/-!
# Completeness of the secure bit closure

At positive width every independent bit is reachable. First, two different bits
of the uniform first share suffice to evaluate a Boolean predicate of the secret
under a mask. This gives tests for any one point of each sharing space.
Finally, a permutation of each sharing space puts the desired points in fixed rows.
For a valid pair, the first output itself gives a permutation for each secret.
-/

@[expose] public section

namespace Masking
namespace RandomFreeB2AAlt

variable {k i j : ℕ}

private def toggle (i : ℕ) (v : Bool) (a : BitVec k) :=
  if v then a ^^^ BitVec.twoPow k i else a

private theorem toggle_twice (i : ℕ) (v : Bool) (a : BitVec k) :
    toggle i v (toggle i v a) = a := by
  cases v <;> simp [toggle, BitVec.xor_assoc]

private theorem toggle_self (hi : i < k) (v : Bool) (a : BitVec k) :
    (toggle i v a).getLsbD i = (a.getLsbD i ^^ v) := by
  cases v <;> simp [toggle, hi]

private theorem toggle_other (h : i ≠ j) (v : Bool) (a : BitVec k) :
    (toggle i v a).getLsbD j = a.getLsbD j := by
  cases v <;> simp only [toggle, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor,
    BitVec.getLsbD_twoPow, h, decide_false, Bool.and_false, Bool.xor_false]

private def masked (i : ℕ) (f : BitVec k → Bool) : BitFn k :=
  fun a b => a.getLsbD i ^^ f (a ^^^ b)

-- The shift of the second bit may depend on the original first bit.
private theorem pair_safe (hi : i < k) (hj : j < k) (hne : i ≠ j)
    (g : BitVec k → Bool) (f : BitVec k → Bool → Bool) :
    Independent (fun a b => (masked i g a b, a.getLsbD j ^^ f (a ^^^ b) (a.getLsbD i))) := by
  let raw := fun a : BitVec k => (a.getLsbD i, a.getLsbD j)
  have same (s : BitVec k) : SameDist
      (fun a => (masked i g a (a ^^^ s), a.getLsbD j ^^ f (a ^^^ (a ^^^ s)) (a.getLsbD i)))
      raw := by
    let step := fun a : BitVec k => toggle j (f s (a.getLsbD i)) a
    have p : Function.Involutive step := by
      intro a
      simp only [step, toggle_other hne.symm, toggle_twice]
    have q : Function.Involutive (toggle (k := k) i (g s)) := toggle_twice _ _
    apply sameDist_of_equiv (Equiv.ofBijective _ (q.bijective.comp p.bijective))
    intro a
    change raw (toggle i (g s) (step a)) = _
    simp only [raw, step, toggle_self hi, toggle_self hj, toggle_other hne,
      toggle_other hne.symm, masked, ← BitVec.xor_assoc, BitVec.xor_self]
    simp
  exact fun s t => (same s).trans (same t).symm

private theorem masked_safe (hi : i < k) (f : BitVec k → Bool) :
    Independent (masked i f) := by
  have same (s : BitVec k) : SameDist (fun a => masked i f a (a ^^^ s))
      (fun a : BitVec k => a.getLsbD i) := by
    have p : Function.Involutive (toggle (k := k) i (f s)) := toggle_twice _ _
    apply sameDist_of_equiv (Equiv.ofBijective _ p.bijective)
    intro a
    change (toggle i (f s) a).getLsbD i = _
    simp [masked, toggle_self hi, ← BitVec.xor_assoc]
  exact fun s t => (same s).trans (same t).symm

/-- The expression for one output of the masked AND in research note 04, Section 4,
gives the complement of a selection with control `x` and data `p ⊕ f` and `p`. -/
theorem masked_and_selection : ∀ x p f : Bool,
    ((x && (p ^^ f)) ^^ (x || !p)) = !(p ^^ (x && f)) := by
  decide

private def chooseBit (i j : ℕ) (g f : BitVec k → Bool) : BitFn k :=
  fun a b => a.getLsbD j ^^ (masked i g a b && f (a ^^^ b))

private theorem choose_safe (hi : i < k) (hj : j < k) (hne : i ≠ j)
    (g f : BitVec k → Bool) :
    Independent (fun a b => (left i a b, chooseBit i j g f a b)) := by
  simpa only [masked, Bool.xor_false, chooseBit, left] using
    pair_safe hi hj hne (fun _ => false) (fun s x => (x ^^ g s) && f s)

private theorem choose_reachable (hi : i < k) (hj : j < k) (hne : i ≠ j)
    {g f : BitVec k → Bool} (hg : Reachable (masked i g)) (hf : Reachable (masked j f)) :
    Reachable (chooseBit i j g f) := by
  have take := pair_safe hi hj hne g (fun s _ => f s)
  have keep := pair_safe hi hj hne g (fun _ _ => false)
  simp only [Bool.xor_false] at keep
  have u := Reachable.combine and hg hf (take.map (fun z => z.1 && z.2))
  have v := Reachable.combine (fun x y => !x && y) hg (.leftBit _ hj)
    (keep.map (fun z => !z.1 && z.2))
  have eq : chooseBit i j g f = gate xor (gate and (masked i g) (masked j f))
      (gate (fun x y => !x && y) (masked i g) (left j)) := by
    funext a b
    simp only [chooseBit, gate, left]
    cases masked i g a b <;> simp [masked]
  have h := (choose_safe hi hj hne g f).map Prod.snd
  rw [eq]
  exact .combine xor u v (eq ▸ (show Independent (chooseBit i j g f) from h))

-- Use masked_and_selection with controls q and q ⊕ g, where q is bit i.
-- The extra XOR with q keeps the result masked.
private theorem and_reachable (hi : i < k) (hj : j < k) (hne : i ≠ j)
    {f g : BitVec k → Bool} (hf : Reachable (masked j f)) (hg : Reachable (masked i g)) :
    Reachable (masked i (fun s => f s && g s)) := by
  let z := fun _ : BitVec k => false
  have hz : Reachable (masked i z) := by
    unfold masked
    simp only [z, Bool.xor_false]
    exact .leftBit i hi
  have u := choose_reachable hi hj hne hz hf
  have v := choose_reachable hi hj hne hg hf
  have t := Reachable.combine xor (.leftBit i hi) u
    ((choose_safe hi hj hne z f).map (fun w => w.1 ^^ w.2))
  have eq : masked i (fun s => f s && g s) =
      gate xor (gate xor (left i) (chooseBit i j z f)) (chooseBit i j g f) := by
    funext a b
    simp only [gate, chooseBit, masked, left, z]
    cases a.getLsbD i <;> cases a.getLsbD j <;> cases f (a ^^^ b) <;>
      cases g (a ^^^ b) <;> rfl
  rw [eq]
  apply Reachable.combine xor t v
  rw [← eq]
  exact masked_safe hi _

private structure Closed (P : (BitVec k → Bool) → Prop) : Prop where
  zero : P (fun _ => false)
  neg : ∀ f, P f → P (fun a => !f a)
  conj : ∀ f g, P f → P g → P (fun a => f a && g a)

private theorem from_points {P : (BitVec k → Bool) → Prop} (h : Closed P)
    (hp : ∀ c, P (fun a => decide (a = c))) (f : BitVec k → Bool) : P f := by
  have mem (S : Finset (BitVec k)) : P (fun a => decide (a ∈ S)) := by
    induction S using Finset.induction_on with
    | empty => simpa using h.zero
    | @insert c S _ ih =>
      have he : (fun a => decide (a ∈ insert c S)) =
          fun a => !(!decide (a = c) && !decide (a ∈ S)) := by
        funext a
        simp [Bool.not_and]
      rw [he]
      exact h.neg _ (h.conj _ _ (h.neg _ (hp c)) (h.neg _ ih))
  simpa using mem (Finset.univ.filter fun a => f a)

private theorem from_bits {P : (BitVec k → Bool) → Prop} (h : Closed P)
    (hb : ∀ i < k, P (fun a => a.getLsbD i)) (f : BitVec k → Bool) : P f := by
  apply from_points h _ f
  intro c
  have partialEq (S : Finset (Fin k)) :
      P (fun a => decide (∀ i ∈ S, a.getLsbD i.val = c.getLsbD i.val)) := by
    induction S using Finset.induction_on with
    | empty => simpa using h.neg _ h.zero
    | @insert i S _ ih =>
      have hl : P (fun a => decide (a.getLsbD i.val = c.getLsbD i.val)) := by
        cases he : c.getLsbD i.val
        · simpa using h.neg _ (hb i.val i.isLt)
        · simpa using hb i.val i.isLt
      simpa only [Finset.forall_mem_insert, Bool.decide_and] using h.conj _ _ hl ih
  have eq : (fun a => decide (a = c)) = fun a =>
      decide (∀ i ∈ (Finset.univ : Finset (Fin k)), a.getLsbD i.val = c.getLsbD i.val) := by
    funext a
    simp only [Finset.mem_univ, forall_const, decide_eq_decide]
    exact ⟨fun e i => by rw [e], fun e => BitVec.eq_of_getLsbD_eq fun i hi => e ⟨i, hi⟩⟩
  rw [eq]
  exact partialEq _

private theorem masked_reachable (hk : 2 ≤ k) (f : BitVec k → Bool) :
    ∀ i < k, Reachable (masked i f) := by
  let P := fun g : BitVec k → Bool => ∀ i < k, Reachable (masked i g)
  have closed : Closed P := by
    constructor
    · intro i hi
      unfold masked
      simp only [Bool.xor_false]
      exact .leftBit i hi
    · intro g hg i hi
      have eq : masked i (fun s => !g s) =
          gate (fun x _ => !x) (masked i g) (masked i g) := by
        funext a b
        simp [masked, gate]
      rw [eq]
      exact .combine _ (hg i hi) (hg i hi) ((masked_safe hi g).map (!·))
    · intro g u hg hu i hi
      obtain ⟨j, hj, hne⟩ : ∃ j < k, i ≠ j := by
        by_cases h : i = 0
        · exact ⟨1, hk, by omega⟩
        · exact ⟨0, by omega, h⟩
      exact and_reachable hi hj hne (hg j hj) (hu i hi)
  apply from_bits closed _ f
  intro j hj i hi
  have eq : masked (k := k) i (fun s => s.getLsbD j) =
      gate xor (gate xor (left i) (left j)) (right j) := by
    funext a b
    simp [masked, gate, left, right]
  rw [eq]
  have r := Reachable.combine xor (.leftBit i hi) (.leftBit j hj)
    ((first_independent k).map (fun a => a.getLsbD i ^^ a.getLsbD j))
  apply Reachable.combine xor r (.rightBit j hj)
  rw [← eq]
  exact masked_safe hi _

private theorem closed_word (hk : 0 < k) {v : WireFn k (BitVec k)} (hv : Independent v) :
    Closed (fun f => Reachable (fun a b => f (v a b))) := by
  constructor
  · exact .combine (fun _ _ => false) (.leftBit 0 hk) (.leftBit 0 hk)
      (fun _ _ => .refl _)
  · intro f hf
    exact .combine (fun x _ => !x) hf hf (hv.map (fun z => !f z))
  · intro f g hf hg
    exact .combine and hf hg (hv.map (fun z => f z && g z))

-- Test whether the first share equals the point selected for this secret.
private theorem point_reachable (hk : 2 ≤ k) (c : BitVec k → BitVec k) :
    Reachable (fun a b => decide (a = c (a ^^^ b))) := by
  let v := fun a b : BitVec k => a ^^^ c (a ^^^ b)
  have hv : Independent v := by
    intro s t
    simpa [v, ← BitVec.xor_assoc] using (second_uniform (c s)).sameDist (second_uniform (c t))
  have bits (i : ℕ) (hi : i < k) : Reachable (fun a b => (v a b).getLsbD i) := by
    simp only [v, BitVec.getLsbD_xor]
    exact masked_reachable hk (fun s => (c s).getLsbD i) i hi
  have h := from_bits (closed_word (by omega) hv) bits (fun z => decide (z = 0#k))
  simpa only [v, BitVec.xor_eq_zero_iff] using h

private theorem complete_two_or_more (hk : 2 ≤ k) (f : BitFn k) (h : Independent f) :
    Reachable f := by
  choose e he using fun s => (h s 0).exists_equiv
  let v := fun a b : BitVec k => e (a ^^^ b) a
  have hv : Independent v := by
    intro s t
    have h₁ := isUniform_of_bijective (e s).bijective
    have h₂ := isUniform_of_bijective (e t).bijective
    simpa [v, ← BitVec.xor_assoc] using h₁.sameDist h₂
  have points (c : BitVec k) : Reachable (fun a b => decide (v a b = c)) := by
    simpa only [v, Equiv.eq_symm_apply] using
      point_reachable hk (fun s => (e s).symm c)
  have r := from_points (closed_word (by omega) hv) points (fun z => f z (z ^^^ 0))
  have eq : (fun a b => f (v a b) (v a b ^^^ 0)) = f := by
    funext a b
    simpa [v, ← BitVec.xor_assoc] using he (a ^^^ b) a
  rw [eq] at r
  exact r

/-- At positive width the secure closure contains exactly the independent bits. -/
theorem reachable_iff_independent (hk : 0 < k) (f : BitFn k) :
    Reachable f ↔ Independent f := by
  refine ⟨Reachable.independent, fun h => ?_⟩
  rcases show k = 1 ∨ 2 ≤ k by omega with rfl | h₂
  · let op := fun x y => f (BitVec.ofBool x) (BitVec.ofBool y)
    have one : ∀ x : BitVec 1, BitVec.ofBool (x.getLsbD 0) = x := by decide
    have eq : gate op (left 0) (right 0) = f := by
      funext a b
      simp only [gate, op, left, right, one]
    rw [← eq] at h ⊢
    exact .combine op (.leftBit 0 hk) (.rightBit 0 hk) h
  · exact complete_two_or_more h₂ f h

/-- Every valid pair can be realised by secure bit gates, for every choice of output shares. -/
theorem conversion_iff_valid (x y : WireFn k (BitVec k)) :
    Conversion x y ↔ ValidPair x y := by
  refine ⟨And.left, fun h => ⟨h, fun i hi => ?_⟩⟩
  have hk : 0 < k := by omega
  rw [reachable_iff_independent hk, reachable_iff_independent hk]
  exact ⟨h.2.1.map (·.getLsbD i), h.2.2.map (·.getLsbD i)⟩

variable {x y : WireFn k (BitVec k)}

/-- At each secret, the first output of a valid pair permutes the possible first inputs. -/
theorem ValidPair.bijective (h : ValidPair x y) (s : BitVec k) :
    Function.Bijective (fun a => x a (a ^^^ s)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩
  intro u
  -- Keep one value of the second output and choose the secret that forces the first.
  let t := u + y 0 0
  obtain ⟨e, he⟩ := (h.2.2 0 t).exists_equiv
  obtain ⟨d, hd⟩ := (h.2.1 t s).exists_equiv
  refine ⟨d (e 0), (hd (e 0)).trans ?_⟩
  have sum := h.1 (e 0) (e 0 ^^^ t)
  simp only [he, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at sum
  exact add_right_cancel sum

/-- Each of the two arithmetic shares of a valid pair is uniform at each secret. -/
theorem ValidPair.uniform (h : ValidPair x y) (s : BitVec k) :
    IsUniform (fun a => x a (a ^^^ s)) ∧ IsUniform (fun a => y a (a ^^^ s)) := by
  have hx := isUniform_of_bijective (h.bijective s)
  have eq : (fun a => y a (a ^^^ s)) = (s - ·) ∘ (fun a => x a (a ^^^ s)) := by
    funext a
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, h.1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [eq]
  exact ⟨hx, hx.comp_bijective (Function.Involutive.bijective (by intro a; simp))⟩

/-- Any family of permutations gives a valid pair by subtraction from the secret. -/
theorem validPair_of_permutations (e : BitVec k → Equiv.Perm (BitVec k)) :
    ValidPair (fun a b => e (a ^^^ b) a) (fun a b => (a ^^^ b) - e (a ^^^ b) a) := by
  have uniform (s : BitVec k) := isUniform_of_bijective (e s).bijective
  have sub (s : BitVec k) : Function.Bijective (s - ·) :=
    Function.Involutive.bijective (by intro a; simp)
  refine ⟨fun a b => by simp, fun s t => ?_, fun s t => ?_⟩
  · simpa [← BitVec.xor_assoc] using (uniform s).sameDist (uniform t)
  · simpa [← BitVec.xor_assoc, Function.comp_def] using
      ((uniform s).comp_bijective (sub s)).sameDist ((uniform t).comp_bijective (sub t))

/-- Ordered valid pairs correspond exactly to one permutation per secret. -/
noncomputable def validPairEquiv (k : ℕ) :
    {p : WireFn k (BitVec k) × WireFn k (BitVec k) // ValidPair p.1 p.2} ≃
      (BitVec k → Equiv.Perm (BitVec k)) where
  toFun p s := Equiv.ofBijective _ (p.property.bijective s)
  invFun e := ⟨(fun a b => e (a ^^^ b) a, fun a b => (a ^^^ b) - e (a ^^^ b) a),
    validPair_of_permutations e⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext a b
      change p.val.1 a (a ^^^ (a ^^^ b)) = _
      simp [← BitVec.xor_assoc]
    · funext a b
      change (a ^^^ b) - p.val.1 a (a ^^^ (a ^^^ b)) = _
      simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      rw [← p.property.1, add_sub_cancel_left]
  right_inv e := by
    funext s
    apply Equiv.ext
    intro a
    change e (a ^^^ (a ^^^ s)) a = _
    simp [← BitVec.xor_assoc]

open scoped Classical in
/-- For `N = 2^k` there are exactly `(N!)^N` ordered valid pairs. -/
theorem card_validPair (k : ℕ) :
    Fintype.card {p : WireFn k (BitVec k) × WireFn k (BitVec k) // ValidPair p.1 p.2} =
      Nat.factorial (2 ^ k) ^ (2 ^ k) := by
  rw [Fintype.card_congr (validPairEquiv k), Fintype.card_fun, Fintype.card_perm,
    Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin]

end RandomFreeB2AAlt
end Masking
