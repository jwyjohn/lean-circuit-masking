/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2A.WordTwo
public import Masking.Gadgets.Linear

/-!
# First-order composition with uniform sharings

In the two models of this directory, a conversion with two input shares and without randomness is
not 1-non-interfering for `k ≥ 2` (see `Masking.Explore.RandomFreeB2A.NonInterference`). For such a
conversion, the composition theorems of the library do not apply. For `k = 1` a conversion without
randomness that is non-interfering exists. This file gives two different conditions that are
sufficient at the first order.

* **A uniform sharing after the gadget.** The input sharing is uniform, and the output is a uniform
  sharing of the output secret. The theorems are for one probe and for a sequential composition.
* **A uniform refresh before the gadget.** For each fixed input sharing, the refresh gives a uniform
  sharing of the same secret. This condition is stronger, because it has no average over the
  input sharings. It gives 1-SNI. Thus one random word is sufficient for a 1-SNI conversion gadget.

The definitions and the theorems use `SameDist`. This relation is true for each pair of functions if
one of the two sample spaces is empty. Thus the theorems have the conditions that each secret
has a sharing and that the random values exist.

## Main definitions

* `Masking.RandomFreeB2A.HasUniformOutput G encIn encOut f`: for each secret `s` and a uniform
  input sharing, the output is a uniform sharing of `f s`.
* `Masking.RandomFreeB2A.IsUniformRefresh G enc`: for each fixed input sharing, the output is a
  uniform sharing of the same secret.

## Main statements

* `Masking.RandomFreeB2A.isProbingSecure_comp_of_uniformOutput`: if `G₁` has a uniform output and
  `G₁` and `G₂` are first-order probing secure, then `G₂.comp G₁` is first-order probing secure.
* `Masking.RandomFreeB2A.hasUniformOutput_of_isProbingSecure`: each correct and first-order probing
  secure gadget with one output secret and two arithmetic output shares has a uniform output.
* `Masking.RandomFreeB2A.isProbingSecure_comp_of_implements`: each first-order probing-secure gadget
  on arithmetic shares can follow such a gadget. `isProbingSecure_comp_wordB2A` and
  `isProbingSecure_comp_wordB2ATwo` are the statements for the conversions without randomness.
* `Masking.RandomFreeB2A.isSNI_one_comp_of_uniformRefresh`: a first-order probing-secure gadget after
  a uniform refresh that is 1-NI is 1-SNI.
* `Masking.RandomFreeB2A.wordB2A_refresh_implements`, `Masking.RandomFreeB2A.wordB2A_refresh_isSNI`,
  `Masking.RandomFreeB2A.wordB2A_refresh_isNI`: the gadget `wordB2A k` after `refreshMasks 2 k` is a
  conversion with one random word. It is 1-SNI, and thus 1-NI, for each `k`.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

open Cslib.Circuits

variable {ι κ μ V R R₁ R₂ W W₁ W₂ : Type*} {nI nM nO : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype V] [DecidableEq V]
variable [Fintype R] [Fintype R₁] [Fintype R₂]

/-- For each secret `s` and a uniform input sharing, the output is a uniform sharing of `f s`.

The statement has a meaning only if `s` and `f s` have sharings and `R₁` has an element. If one of the
two sample spaces is empty, the statement is true for each gadget. -/
def HasUniformOutput (G : Gadget ι κ nI nM V R₁ W₁) (encIn : Encoding nI V)
    (encOut : Encoding nM V) (f : (ι → V) → κ → V) : Prop :=
  ∀ s : ι → V,
    SameDist (fun p : ((i : ι) → encIn.Sharing (s i)) × R₁ => G.output (fun i => (p.1 i).1) p.2)
      (fun y : (l : κ) → encOut.Sharing (f s l) => fun l => (y l).1)

/-! ### Three facts about distributions -/

/-- Add randomness that the two observations do not use. -/
theorem sameDist_prod_right {A B Ω S : Type*} [Fintype A] [Fintype B] [Fintype S]
    [DecidableEq Ω] {f : A → Ω} {g : B → Ω} (h : SameDist f g) :
    SameDist (fun p : A × S => f p.1) (fun p : B × S => g p.1) := by
  intro v
  rw [count_fst, count_fst, Fintype.card_prod, Fintype.card_prod, Nat.mul_mul_mul_comm, h v,
    Nat.mul_mul_mul_comm]

/-- Move the random values of the second stage to the outside of the sample space. -/
theorem sameDist_assoc {A Ω : Type*} [Fintype A] [DecidableEq Ω] (F : A × R₁ → R₂ → Ω) :
    SameDist (fun p : A × (R₁ × R₂) => F (p.1, p.2.1) p.2.2)
      (fun p : (A × R₁) × R₂ => F p.1 p.2) :=
  sameDist_of_equiv (Equiv.prodAssoc A R₁ R₂).symm fun _ => rfl

omit [Fintype κ] [DecidableEq κ] in
/-- The distribution of one wire of a first-order probing-secure gadget. -/
theorem sameDist_wire {G : Gadget ι κ nI nO V R W} {enc : Encoding nI V}
    (h : IsProbingSecure G enc 1) (w : W) (s s' : ι → V) :
    SameDist (fun p : ((i : ι) → enc.Sharing (s i)) × R => G.wire w (fun i => (p.1 i).1) p.2)
      (fun p : ((i : ι) → enc.Sharing (s' i)) × R => G.wire w (fun i => (p.1 i).1) p.2) :=
  (h {w} (Finset.card_singleton w).le s s').comp fun y => y ⟨w, Finset.mem_singleton_self w⟩

/-! ### The composition theorem -/

section Comp

variable {G₁ : Gadget ι κ nI nM V R₁ W₁} {G₂ : Gadget κ μ nM nO V R₂ W₂} {encIn : Encoding nI V}
  {encMid : Encoding nM V} {f : (ι → V) → κ → V}

/-- A wire of the second gadget has the same distribution for the output of the first gadget and
for a uniform sharing. The statement has no content if `f s` has no sharing for `encMid`: then the
second sample space is empty. The composition theorem excludes this case. -/
theorem sameDist_second (hu : HasUniformOutput G₁ encIn encMid f)
    [∀ a, Nonempty (encIn.Sharing a)] [Nonempty R₁] [Nonempty R₂] (w : W₂) (s : ι → V) :
    SameDist (fun p : ((i : ι) → encIn.Sharing (s i)) × (R₁ × R₂) =>
        G₂.wire w (G₁.output (fun i => (p.1 i).1) p.2.1) p.2.2)
      (fun p : ((l : κ) → encMid.Sharing (f s l)) × R₂ =>
        G₂.wire w (fun l => (p.1 l).1) p.2) :=
  (sameDist_assoc fun (p : ((i : ι) → encIn.Sharing (s i)) × R₁) r =>
    G₂.wire w (G₁.output (fun i => (p.1 i).1) p.2) r).trans ((hu s).bind (G₂.wire w))

/-- **First-order composition with a uniform output sharing.**
The conditions: each secret has a sharing for the two encodings, and the two finite types of random
values have an element. Thus no sample space is empty. The two gadgets have independent random
values, because this is the definition of `Gadget.comp`. -/
theorem isProbingSecure_comp_of_uniformOutput (hu : HasUniformOutput G₁ encIn encMid f)
    [∀ a, Nonempty (encIn.Sharing a)] [∀ a, Nonempty (encMid.Sharing a)] [Nonempty R₁]
    [Nonempty R₂] (h₁ : IsProbingSecure G₁ encIn 1) (h₂ : IsProbingSecure G₂ encMid 1) :
    IsProbingSecure (G₂.comp G₁) encIn 1 := by
  apply isProbingSecure_one_of_wire
  intro w s s'
  cases w with
  | inl w =>
    have e (a : ι → V) := sameDist_assoc (R₁ := R₁) (R₂ := R₂)
      fun (p : ((i : ι) → encIn.Sharing (a i)) × R₁) _ => G₁.wire w (fun i => (p.1 i).1) p.2
    exact (e s).trans ((sameDist_prod_right (sameDist_wire h₁ w s s')).trans (e s').symm)
  | inr w =>
    exact (sameDist_second hu w s).trans
      ((sameDist_wire h₂ w (f s) (f s')).trans (sameDist_second hu w s').symm)

end Comp

/-! ### Two output shares with fixed marginals are uniform -/

section Marginals

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype R] [Fintype R₁] [Fintype R₂]

variable {I : Type*} {Z : I → Type*} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

/-- Let `Y i` be a random sharing of `g i` with two shares, for each index `i`. If the distribution of
each single share does not depend on `i`, and if `g` reaches each secret, then the first share is
uniform.

The function `p v` gives the second share of a sharing of `v` from the first share. For the sum it
is `p v a = v - a`, and for the XOR it is `p v a = v ⊕ a`. -/
theorem isUniform_of_marginals (enc : Encoding 2 V) (p : V → V → V)
    (hp : ∀ y v, enc.decode y = v ↔ y 1 = p v (y 0)) (inj : ∀ v, Function.Injective (p v))
    (move : ∀ v a a', ∃ v', p v' a = p v a') (g : I → V) (hg : Function.Surjective g)
    (Y : (i : I) → Z i → Fin 2 → V) (hY : ∀ i z, enc.decode (Y i z) = g i)
    (h : ∀ j i i', SameDist (fun z => Y i z j) (fun z => Y i' z j)) (i : I) :
    IsUniform fun z => Y i z 0 := by
  have pair (i : I) (a : V) :
      count (fun z => Y i z 0) a = count (fun z => Y i z 1) (p (g i) a) := by
    refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
    have e : Y i z 1 = p (g i) (Y i z 0) := (hp _ _).mp (hY i z)
    change Y i z 0 = a ↔ Y i z 1 = p (g i) a
    rw [e]
    exact (inj (g i)).eq_iff.symm
  have equal (a a' : V) : count (fun z => Y i z 0) a = count (fun z => Y i z 0) a' := by
    obtain ⟨v, hv⟩ := move (g i) a a'
    obtain ⟨i', rfl⟩ := hg v
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Z i'))
    rw [h 0 i i' a, pair i' a, hv, h 1 i' i, ← pair i a']
  intro a
  rw [← sum_count fun z => Y i z 0, Finset.sum_congr rfl fun a' _ => equal a' a, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.mul_comm]

/-- The conditions of `isUniform_of_marginals` give a uniform sharing of `g i`. -/
theorem sameDist_sharing_of_marginals (enc : Encoding 2 V) (p : V → V → V)
    (hp : ∀ y v, enc.decode y = v ↔ y 1 = p v (y 0)) (inj : ∀ v, Function.Injective (p v))
    (move : ∀ v a a', ∃ v', p v' a = p v a') (g : I → V) (hg : Function.Surjective g)
    (Y : (i : I) → Z i → Fin 2 → V) (hY : ∀ i z, enc.decode (Y i z) = g i)
    (h : ∀ j i i', SameDist (fun z => Y i z j) (fun z => Y i' z j)) (i : I) :
    SameDist (Y i) (fun y : enc.Sharing (g i) => y.1) := by
  let φ (a : V) : Fin 2 → V := ![a, p (g i) a]
  have eta (y : Fin 2 → V) (hy : enc.decode y = g i) : φ (y 0) = y := by
    funext j
    match j with
    | 0 => rfl
    | 1 => exact ((hp y _).mp hy).symm
  have bij : Function.Bijective fun y : enc.Sharing (g i) => y.1 0 :=
    ⟨fun y y' e => Subtype.ext ((eta _ y.2).symm.trans ((congrArg φ e).trans (eta _ y'.2))),
      fun a => ⟨⟨φ a, (hp _ _).mpr rfl⟩, rfl⟩⟩
  have d := ((isUniform_of_marginals enc p hp inj move g hg Y hY h i).sameDist
    (isUniform_of_bijective bij)).comp φ
  have e₁ : (φ ∘ fun z => Y i z 0) = Y i := funext fun z => eta _ (hY i z)
  have e₂ : (φ ∘ fun y : enc.Sharing (g i) => y.1 0) = fun y => y.1 := funext fun y => eta _ y.2
  rw [e₁, e₂] at d
  exact d

/-- A distribution of one sharing, as a statement about an output with one index. -/
theorem sameDist_single {Q : Type*} [Fintype Q] (enc : Encoding nM V) (v : Fin 1 → V)
    [Nonempty (enc.Sharing (v 0))] {Y : Q → Fin 1 → Fin nM → V}
    (h : SameDist (fun q => Y q 0) (fun y : enc.Sharing (v 0) => y.1)) :
    SameDist Y (fun y : (l : Fin 1) → enc.Sharing (v l) => fun l => (y l).1) := by
  have d := h.comp fun y (_ : Fin 1) => y
  have e₁ : ((fun y (_ : Fin 1) => y) ∘ fun q => Y q 0) = Y :=
    funext fun q => funext fun l => congrArg (Y q) (Subsingleton.elim 0 l)
  rw [e₁] at d
  refine d.trans (sameDist_of_equiv (Equiv.piUnique fun l => enc.Sharing (v l)).symm fun y => ?_)
  funext l
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

end Marginals

section UniformOutput

variable [AddCommGroup V]

omit [Fintype V] [DecidableEq V] in
/-- The second share of an arithmetic sharing with two shares. -/
theorem addEncoding_two_iff (y : Fin 2 → V) (v : V) :
    (addEncoding 2 V).decode y = v ↔ y 1 = v - y 0 := by
  simp only [addEncoding, Fin.sum_univ_two]
  exact eq_sub_iff_add_eq'.symm

/-- **A correct and first-order probing-secure gadget with two arithmetic output shares has a uniform
output.** The gadget has one output secret `f s`, and `f` reaches each value. The proof uses the
security of the two output wires only. -/
theorem hasUniformOutput_of_isProbingSecure {G : Gadget ι (Fin 1) nI 2 V R₁ W₁} {enc : Encoding nI V}
    {f : (ι → V) → Fin 1 → V} [∀ a, Nonempty (enc.Sharing a)] [Nonempty R₁]
    (hf : Function.Surjective fun s => f s 0) (hG : Implements G enc (addEncoding 2 V) f)
    (h : IsProbingSecure G enc 1) : HasUniformOutput G enc (addEncoding 2 V) f := by
  intro s
  have : Nonempty ((addEncoding 2 V).Sharing (f s 0)) :=
    let ⟨x, hx⟩ := addEncoding_isSurjective 1 V (f s 0)
    ⟨⟨x, hx⟩⟩
  apply sameDist_single (addEncoding 2 V) (f s)
  refine sameDist_sharing_of_marginals (addEncoding 2 V) (fun v a => v - a) addEncoding_two_iff
    (fun v _ _ e => sub_right_injective e) (fun v a a' => ⟨v - a' + a, add_sub_cancel_right _ _⟩)
    (fun s => f s 0) hf
    (fun s (q : ((i : ι) → enc.Sharing (s i)) × R₁) => G.output (fun i => (q.1 i).1) q.2 0) ?_
    (fun j => sameDist_wire h (G.out 0 j)) s
  intro s q
  refine (hG _ q.2 0).trans (congrArg (f · 0) (funext fun i => (q.1 i).2))

/-- **Composition after a correct conversion.** Let `G₁` be correct and first-order probing secure,
with one output secret and two arithmetic output shares. Each first-order probing-secure gadget on
arithmetic shares can follow `G₁`. -/
theorem isProbingSecure_comp_of_implements {G₁ : Gadget ι (Fin 1) nI 2 V R₁ W₁}
    {G₂ : Gadget (Fin 1) μ 2 nO V R₂ W₂} {enc : Encoding nI V} {f : (ι → V) → Fin 1 → V}
    [∀ a, Nonempty (enc.Sharing a)] [Nonempty R₁] [Nonempty R₂]
    (hf : Function.Surjective fun s => f s 0) (hG : Implements G₁ enc (addEncoding 2 V) f)
    (h₁ : IsProbingSecure G₁ enc 1) (h₂ : IsProbingSecure G₂ (addEncoding 2 V) 1) :
    IsProbingSecure (G₂.comp G₁) enc 1 :=
  have (a : V) : Nonempty ((addEncoding 2 V).Sharing a) :=
    let ⟨x, hx⟩ := addEncoding_isSurjective 1 V a
    ⟨⟨x, hx⟩⟩
  isProbingSecure_comp_of_uniformOutput (hasUniformOutput_of_isProbingSecure hf hG h₁) h₁ h₂

end UniformOutput

/-! ### A uniform refresh before the gadget -/

section Refresh

/-- For each fixed input sharing `x`, the output is a uniform sharing of the same secret. The type of
random values must have an element: if not, the statement is true for each gadget. -/
def IsUniformRefresh (G : Gadget ι ι nI nI V R₁ W₁) (enc : Encoding nI V) : Prop :=
  ∀ x : ι → Fin nI → V, SameDist (G.output x)
    (fun y : (i : ι) → enc.Sharing (enc.decode (x i)) => fun i => (y i).1)

/-- **A first-order probing-secure gadget after a uniform refresh is 1-SNI.** The refresh must be
1-NI. Each wire of the second gadget is simulatable from no input share, because the second gadget
receives a uniform sharing for each fixed input sharing. -/
theorem isSNI_one_comp_of_uniformRefresh [DecidableEq W₁] [DecidableEq W₂]
    {G₁ : Gadget ι ι nI nI V R₁ W₁} {G₂ : Gadget ι μ nI nO V R₂ W₂} {enc : Encoding nI V}
    [Nonempty R₂] (hu : IsUniformRefresh G₁ enc) (h₁ : IsNI G₁ 1) (h₂ : IsProbingSecure G₂ enc 1) :
    IsSNI (G₂.comp G₁) 1 := by
  have second (w : W₂) : Simulatable ((G₂.comp G₁).wire (.inr w)) (fun _ => ∅) := by
    intro x y _
    have nx : Nonempty ((i : ι) → enc.Sharing (enc.decode (x i))) := ⟨fun i => ⟨x i, rfl⟩⟩
    have ny : Nonempty ((i : ι) → enc.Sharing (enc.decode (y i))) := ⟨fun i => ⟨y i, rfl⟩⟩
    exact ((hu x).bind (G₂.wire w)).trans
      ((sameDist_wire h₂ w _ _).trans ((hu y).bind (G₂.wire w)).symm)
  apply isSNI_one_of_wire
  · rintro (w | w)
    · obtain ⟨S, hS, hs⟩ := h₁ {w} (Finset.card_singleton w).le
      refine ⟨S, fun i => (hS i).trans (Finset.card_singleton w).le, fun x y hxy => ?_⟩
      exact sameDist_prod_right
        ((hs.comp fun v => v ⟨w, Finset.mem_singleton_self w⟩) x y hxy)
    · exact ⟨fun _ => ∅, fun _ => Nat.zero_le _, second w⟩
  · exact fun l j => second _

end Refresh

/-! ### The conversion without randomness -/

section Conversion

variable {k : ℕ}

/-- The arithmetic sharings of `s`, with the second share `a ⊕ s`. -/
def arithSamples (s : Fin 1 → BitVec k) :
    BitVec k ≃ ((l : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (s l)) where
  toFun a := fun l => ⟨![s l - (a ^^^ s l), a ^^^ s l], by
    simp [addEncoding, Fin.sum_univ_two]⟩
  invFun y := (y 0).1 1 ^^^ s 0
  left_inv a := by simp [BitVec.xor_assoc]
  right_inv y := by
    funext l
    obtain rfl : l = 0 := Subsingleton.elim _ _
    have h : (y 0).1 0 + (y 0).1 1 = s 0 := (Fin.sum_univ_two _).symm.trans (y 0).2
    have e : (y 0).1 1 ^^^ s 0 ^^^ s 0 = (y 0).1 1 := by
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    apply Subtype.ext
    funext j
    match j with
    | 0 =>
      exact (congrArg (s 0 - ·) e).trans
        ((congrArg (· - (y 0).1 1) h.symm).trans (BitVec.add_sub_cancel _ _))
    | 1 => exact e

/-- The word-level conversion without randomness has a uniform output: for a uniform Boolean
sharing of `s`, the pair `(A, r)` is a uniform arithmetic sharing of `s`. -/
theorem wordB2A_hasUniformOutput (k : ℕ) :
    HasUniformOutput ((wordB2A k).toGadget (wordInterp k)) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro s
  apply sameDist_of_equiv ((wordSamples s).symm.trans (arithSamples s))
  intro p
  obtain ⟨a, rfl⟩ := (wordSamples s).surjective p
  funext l
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rw [wordB2A_output, Equiv.trans_apply, Equiv.symm_apply_apply]
  change ![s 0 - (a ^^^ s 0), a ^^^ s 0] = ![(a ^^^ (a ^^^ s 0)) - (a ^^^ s 0), a ^^^ s 0]
  rw [xor_xor_cancel_left]

/-- **The conversion without randomness is composable at the first order.** Each first-order
probing-secure gadget on arithmetic shares can follow it. -/
theorem isProbingSecure_comp_wordB2A (k : ℕ) [Nonempty R₂]
    {G : Gadget (Fin 1) μ 2 nO (BitVec k) R₂ W₂}
    (h : IsProbingSecure G (addEncoding 2 (BitVec k)) 1) :
    IsProbingSecure (G.comp ((wordB2A k).toGadget (wordInterp k))) (xorEncoding 2 k) 1 :=
  have (a : BitVec k) : Nonempty ((xorEncoding 2 k).Sharing a) :=
    let ⟨x, hx⟩ := xorEncoding_isSurjective 1 k a
    ⟨⟨x, hx⟩⟩
  have (a : BitVec k) : Nonempty ((addEncoding 2 (BitVec k)).Sharing a) :=
    let ⟨x, hx⟩ := addEncoding_isSurjective 1 (BitVec k) a
    ⟨⟨x, hx⟩⟩
  isProbingSecure_comp_of_uniformOutput (wordB2A_hasUniformOutput k) (wordB2A_isProbingSecure k) h

/-- Each Boolean sharing space with two shares has an element. -/
theorem nonempty_xorSharing (a : BitVec k) : Nonempty ((xorEncoding 2 k).Sharing a) :=
  let ⟨x, hx⟩ := xorEncoding_isSurjective 1 k a
  ⟨⟨x, hx⟩⟩

/-- Each first-order probing-secure gadget on arithmetic shares can follow the conversion with 6 gates
for words of 2 bits. -/
theorem isProbingSecure_comp_wordB2ATwo [Nonempty R₂]
    {G : Gadget (Fin 1) μ 2 nO (BitVec 2) R₂ W₂}
    (h : IsProbingSecure G (addEncoding 2 (BitVec 2)) 1) :
    IsProbingSecure (G.comp (wordB2ATwo.toGadget (wordInterp 2))) (xorEncoding 2 2) 1 :=
  have := nonempty_xorSharing (k := 2)
  isProbingSecure_comp_of_implements (fun v => ⟨fun _ => v, rfl⟩) wordB2ATwo_implements
    wordB2ATwo_isProbingSecure h

/-! ### One random word gives a 1-SNI conversion -/

/-- The gadget `RefreshMasks` with two shares is a uniform refresh. It uses one random word. The proof
uses its correctness and the simulation of each single output share from no input share. -/
theorem refreshMasks_two_isUniformRefresh (k : ℕ) :
    IsUniformRefresh ((refreshMasks 2 k).toGadget (wordInterp k)) (xorEncoding 2 k) := by
  let G := (refreshMasks 2 k).toGadget (wordInterp k)
  intro x
  have := nonempty_xorSharing (xorSum (x 0))
  apply sameDist_single (xorEncoding 2 k) fun i => xorSum (x i)
  refine sameDist_sharing_of_marginals (xorEncoding 2 k) (fun v a => a ^^^ v) ?_
    (fun v => xor_right_injective v) (fun v a a' => ⟨a ^^^ (a' ^^^ v), xor_xor_cancel_left _ _⟩)
    (fun x : Fin 1 → Fin 2 → BitVec k => xorSum (x 0)) ?_
    (fun x (ρ : Fin (refreshMasks 2 k).randCount → BitVec k) => G.output x ρ 0) ?_ ?_ x
  · intro y v
    change xorSum y = v ↔ _
    rw [xorSum_two]
    constructor
    · rintro rfl
      exact (xor_xor_cancel_left _ _).symm
    · intro e
      rw [e, xor_xor_cancel_left]
  · intro v
    obtain ⟨y, hy⟩ := xorEncoding_isSurjective 1 k v
    exact ⟨fun _ => y, hy⟩
  · exact fun x ρ => refreshMasks_implements 2 k x ρ 0
  · intro j x y
    have hw : G.out 0 j ∈ G.outWires {(0, j)} := by simp [Gadget.outWires]
    exact ((refreshMasks_outputs_simulatable 2 k {(0, j)} (by simp)).comp fun v => v ⟨_, hw⟩) x y
      fun _ _ h => absurd h (Finset.notMem_empty _)

/-- The conversion without randomness after a refresh with one random word is correct. -/
theorem wordB2A_refresh_implements (k : ℕ) :
    Implements (((wordB2A k).toGadget (wordInterp k)).comp
      ((refreshMasks 2 k).toGadget (wordInterp k)))
      (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x ρ i
  exact (wordB2A_implements k _ ρ.2 i).trans (refreshMasks_implements 2 k x ρ.1 i)

/-- The refresh and the conversion have one random word together. -/
theorem wordB2A_refresh_randCount (k : ℕ) :
    (refreshMasks 2 k).randCount + (wordB2A k).randCount = 1 := by
  rfl

/-- **One random word is sufficient for a 1-SNI conversion gadget, for each word size.** The gadget is
`wordB2A k` after `refreshMasks 2 k`. The first gadget has one random word, and the second gadget
has no random word. This is a theorem about the composition of two gadgets. It does not give one
`MaskedCircuit` for the composition. -/
theorem wordB2A_refresh_isSNI (k : ℕ) :
    IsSNI (((wordB2A k).toGadget (wordInterp k)).comp
      ((refreshMasks 2 k).toGadget (wordInterp k))) 1 :=
  isSNI_one_comp_of_uniformRefresh (refreshMasks_two_isUniformRefresh k) (refreshMasks_isNI 2 k 1)
    (wordB2A_isProbingSecure k)

/-- One random word is sufficient for a 1-NI conversion gadget. For `2 ≤ k`, zero random words are not
sufficient (`not_isNI_of_subsingleton`). -/
theorem wordB2A_refresh_isNI (k : ℕ) :
    IsNI (((wordB2A k).toGadget (wordInterp k)).comp
      ((refreshMasks 2 k).toGadget (wordInterp k))) 1 :=
  (wordB2A_refresh_isSNI k).isNI

end Conversion

end Masking.RandomFreeB2A
