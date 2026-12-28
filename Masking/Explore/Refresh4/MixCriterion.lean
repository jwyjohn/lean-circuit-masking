/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.Refresh4.Netlist

/-!
# A criterion for refresh gadgets with intermediate words that use the shares

The output share `i` is `x i ⊕ t i r`. The value of the mask `t i r` is a function of the random words
only, as in `Masking.IsMaskRefresh`. But the circuit can compute this mask with intermediate words
`L a x r` that use the input shares and the random words together. `Masking.IsMaskRefresh` does not
permit such words.

The words `t i` are XOR-linear in the random words. The words `L a` are XOR-linear in the shares and the
random words together. The wires are arbitrary functions of these words.

As in `Masking.IsMaskRefresh`, the criterion says nothing about the correctness of the gadget. The
condition that the XOR of the masks is zero is not a part of the structure. Each concrete gadget
needs a separate proof of `Masking.Implements`.

## Main definitions

* `Masking.IsMixRefresh G t L`: a description of the wires of `G`. Each wire is an arbitrary function of
  one input share, or of one output share, or of one mask `t i r`, or of one word `L a x r`.
* `Masking.MixIndependent t L N`: a condition on the changes of the words `t` and `L`. It has this
  meaning only if `t` and `L` are XOR-linear.

## Main statements

* `Masking.IsMixRefresh.isSNI`: the criterion.
* `Masking.Netlist.isMixRefresh_of_table`: a table of values shows that a circuit has this form.
-/

@[expose] public section

namespace Masking

variable {k m n : ℕ} {A W : Type*}

/-- A description of the wires of the gadget `G`. Output share `i` is `x i ⊕ t i r`. The value of each
wire is an arbitrary function `g` of one input share, or of one output share, or of one mask `t i r`,
or of one word `L a x r`. The masks are XOR-linear in the random words. The words `L a` are XOR-linear
in the shares and the random words together. The functions `g` do not have to be linear.

The structure does not say that the XOR of the masks is zero. Thus it does not say that `G` keeps the
secret. -/
structure IsMixRefresh (G : Gadget (Fin 1) (Fin 1) n n (BitVec k) (Fin m → BitVec k) W)
    (t : Fin n → (Fin m → BitVec k) → BitVec k)
    (L : A → (Fin n → BitVec k) → (Fin m → BitVec k) → BitVec k) : Prop where
  /-- The output shares. -/
  output : ∀ i x r, G.wire (G.out 0 i) x r = x 0 i ^^^ t i r
  /-- The form of each wire. -/
  wire : ∀ w, (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, G.wire w x r = g (x 0 i)) ∨
    (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, G.wire w x r = g (x 0 i ^^^ t i r)) ∨
    (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, G.wire w x r = g (t i r)) ∨
    (∃ a, ∃ g : BitVec k → BitVec k, ∀ x r, G.wire w x r = g (L a (x 0) r))
  /-- The masks are XOR-linear. -/
  mask_xor : ∀ i r r', t i (fun q => r q ^^^ r' q) = t i r ^^^ t i r'
  /-- The other words are XOR-linear. -/
  word_xor : ∀ a x x' r r', L a (fun i => x i ^^^ x' i) (fun q => r q ^^^ r' q) =
    L a x r ^^^ L a x' r'

/-- A condition on the changes of the words. For each choice `U` of words `L a` and each set `O` of
output shares, a set `S` of at most `|U|` input shares exists with this property: for each change `D`
of the input shares that is zero on `S`, some `δ` gives `L a D δ = 0` for `a ∈ U` and `t i δ = D i` for
`i ∈ O`.

Let `t` and `L` be XOR-linear, as in `Masking.IsMixRefresh`. Then the replacement of `(x, r)` by
`(x ⊕ D, r ⊕ δ)` keeps the words `L a x r` for `a ∈ U` and the output shares in `O`. Without
XOR-linearity the condition does not have this meaning. -/
def MixIndependent (t : Fin n → (Fin m → BitVec k) → BitVec k)
    (L : A → (Fin n → BitVec k) → (Fin m → BitVec k) → BitVec k) (N : ℕ) : Prop :=
  ∀ (U : Finset A) (O : Finset (Fin n)), U.card + O.card ≤ N →
    ∃ S : Finset (Fin n), S.card ≤ U.card ∧ ∀ D : Fin n → BitVec k, (∀ i ∈ S, D i = 0) →
      ∃ δ, (∀ a ∈ U, L a D δ = 0) ∧ ∀ i ∈ O, t i δ = D i

/-- **The criterion.** A probe on a function of one share or of one mask costs one input share. The
condition `MixIndependent` gives the cost of the other probes. The correctness of the gadget is a
separate statement. -/
theorem IsMixRefresh.isSNI [DecidableEq W]
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) (Fin m → BitVec k) W}
    {t : Fin n → (Fin m → BitVec k) → BitVec k}
    {L : A → (Fin n → BitVec k) → (Fin m → BitVec k) → BitVec k}
    (h : IsMixRefresh G t L) {N : ℕ} (hm : MixIndependent t L N) : IsSNI G N := by
  classical
  -- A change of the random words that changes output share `i` in a given way.
  have out : ∀ (x x' : Fin 1 → Fin n → BitVec k) (δ : Fin m → BitVec k) (i : Fin n),
      t i δ = x 0 i ^^^ x' 0 i → ∀ r, x' 0 i ^^^ t i (xorShift δ r) = x 0 i ^^^ t i r := by
    intro x x' δ i hδ r
    have e := h.mask_xor i r δ
    rw [hδ] at e
    rw [show xorShift δ r = fun q => r q ^^^ δ q from rfl, e]
    have c : x' 0 i ^^^ (t i r ^^^ (x 0 i ^^^ x' 0 i)) =
        (x' 0 i ^^^ x' 0 i) ^^^ (x 0 i ^^^ t i r) := by ac_rfl
    rw [c, BitVec.xor_self, BitVec.zero_xor]
  have kinds : ∀ w, ∃ κ : Fin n ⊕ A, ∀ (x x' : Fin 1 → Fin n → BitVec k) (δ : Fin m → BitVec k),
      (match κ with
        | .inl i => x 0 i = x' 0 i ∧ t i δ = 0
        | .inr a => L a (fun i => x 0 i ^^^ x' 0 i) δ = 0) →
      ∀ r, G.wire w x' (xorShift δ r) = G.wire w x r := by
    intro w
    rcases h.wire w with ⟨i, g, e⟩ | ⟨i, g, e⟩ | ⟨i, g, e⟩ | ⟨a, g, e⟩
    · refine ⟨.inl i, fun x x' δ ⟨hx, _⟩ r => ?_⟩
      rw [e, e, hx]
    · refine ⟨.inl i, fun x x' δ ⟨hx, hδ⟩ r => ?_⟩
      rw [e, e, out x x' δ i (by rw [hδ, hx]; exact BitVec.xor_self.symm)]
    · refine ⟨.inl i, fun x x' δ ⟨_, hδ⟩ r => ?_⟩
      have c := h.mask_xor i r δ
      rw [hδ, Refresh4.xor_zero_word] at c
      rw [e, e]
      exact congrArg g c
    · refine ⟨.inr a, fun x x' δ hδ r => ?_⟩
      have c := h.word_xor a (x 0) (fun i => x 0 i ^^^ x' 0 i) r δ
      rw [show L a (fun i => x 0 i ^^^ x' 0 i) δ = 0 from hδ, Refresh4.xor_zero_word] at c
      have hx : (fun i => x 0 i ^^^ (x 0 i ^^^ x' 0 i)) = x' 0 := by
        funext i
        rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      rw [hx] at c
      rw [e, e]
      exact congrArg g c
  choose κ hκ using kinds
  intro P O hPO
  let K := P.image κ
  let O' := O.image Prod.snd
  have hK : K.toLeft.card + K.toRight.card ≤ P.card := by
    rw [Finset.card_toLeft_add_card_toRight]
    exact Finset.card_image_le
  have hO : O'.card ≤ O.card := Finset.card_image_le
  obtain ⟨S, hSc, hS⟩ := hm K.toRight (O' ∪ K.toLeft) (by
    have := Finset.card_union_le O' K.toLeft
    omega)
  refine ⟨fun _ => K.toLeft ∪ S, fun _ => ?_, ?_⟩
  · have := Finset.card_union_le K.toLeft S
    show (K.toLeft ∪ S).card ≤ P.card
    omega
  · intro x x' hx
    have hx' : ∀ i ∈ K.toLeft ∪ S, x 0 i ^^^ x' 0 i = 0 := fun i hi => by
      rw [hx 0 i hi]
      exact BitVec.xor_self
    obtain ⟨δ, hU, hD⟩ := hS (fun i => x 0 i ^^^ x' 0 i) fun i hi =>
      hx' i (Finset.mem_union_right _ hi)
    refine sameDist_of_equiv (xorShift δ) fun r => funext fun w => ?_
    change G.wire w.1 x' (xorShift δ r) = G.wire w.1 x r
    rcases Finset.mem_union.mp w.2 with hw | hw
    · have hmem : κ w.1 ∈ K := Finset.mem_image_of_mem _ hw
      have hw' := hκ w.1 x x' δ
      rcases hk : κ w.1 with i | a <;> rw [hk] at hmem hw'
      · have hi : i ∈ K.toLeft := by simpa using hmem
        exact hw' ⟨hx 0 i (Finset.mem_union_left _ hi),
          (hD i (Finset.mem_union_right _ hi)).trans (hx' i (Finset.mem_union_left _ hi))⟩ r
      · exact hw' (hU a (by simpa using hmem)) r
    · obtain ⟨⟨l, i⟩, hi, e⟩ := Finset.mem_image.mp hw
      obtain rfl : l = 0 := Subsingleton.elim _ _
      simp only at e
      rw [← e, h.output, h.output]
      exact out x x' δ i (hD i (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))) r

namespace Netlist

open Cslib.Circuits Word

/-- **A table of values gives the form `Masking.IsMixRefresh`.** The table `f x r` gives the value of
each wire. The masks `t` take only the random words. The intermediate words `L` can use the shares. The
theorem gives the form of the wires only. The correctness of the circuit needs a separate proof. -/
theorem isMixRefresh_of_table {gates : List (Gate k)} {outs : List WireId}
    (h : Ok (1 * n + m) gates = true) (hl : outs.length = n)
    (ho : ∀ a ∈ outs, a < 1 * n + m + gates.length)
    (f : (Fin n → BitVec k) → (Fin m → BitVec k) → ℕ → BitVec k)
    (hx : ∀ x r, ∀ i : Fin n, f x r i.val = x i) (hr : ∀ x r, ∀ q : Fin m, f x r (n + q.val) = r q)
    (ht : ∀ x r, Table (f x r) (1 * n + m) gates)
    (t : Fin n → (Fin m → BitVec k) → BitVec k)
    (L : A → (Fin n → BitVec k) → (Fin m → BitVec k) → BitVec k)
    (hout : ∀ x r, ∀ i : Fin n, f x r (outs.getD i.val 0) = x i ^^^ t i r)
    (hw : ∀ a, a < 1 * n + m + gates.length →
      (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, f x r a = g (x i)) ∨
      (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, f x r a = g (x i ^^^ t i r)) ∨
      (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, f x r a = g (t i r)) ∨
      (∃ b, ∃ g : BitVec k → BitVec k, ∀ x r, f x r a = g (L b x r)))
    (i₀ : Fin n)
    (mask_xor : ∀ i r r', t i (fun q => r q ^^^ r' q) = t i r ^^^ t i r')
    (word_xor : ∀ a x x' r r', L a (fun i => x i ^^^ x' i) (fun q => r q ^^^ r' q) =
      L a x r ^^^ L a x' r') :
    IsMixRefresh (m := m) ((circuit n m k gates outs).toGadget (wordInterp k)) t L where
  output i x r := by
    have hi : i.val < outs.length := hl.symm ▸ i.isLt
    have e := (wire_eq (outs := outs) h x r (f (x 0) r) (hx _ _) (hr _ _) (ht _ _)).2 i hi
      (ho _ (List.getElem_mem hi))
    refine e.trans (Eq.trans ?_ (hout (x 0) r i))
    rw [List.getElem_eq_getD (h := hi)]
  wire w := by
    cases w with
    | none => exact .inl ⟨i₀, fun _ => default, fun _ _ => rfl⟩
    | some w =>
      have e := fun x r =>
        (wire_eq (outs := outs) h x r (f (x 0) r) (hx _ _) (hr _ _) (ht _ _)).1 w
      have hlt : Wire.toId w < 1 * n + m + gates.length := by
        have hs := size_eq (outs := outs) h
        cases w with
        | input i => exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
        | gate j => exact Nat.add_lt_add_left (hs ▸ j.isLt) _
      rcases hw _ hlt with ⟨i, g, he⟩ | ⟨i, g, he⟩ | ⟨i, g, he⟩ | ⟨b, g, he⟩
      · exact .inl ⟨i, g, fun x r => (e x r).trans (he _ _)⟩
      · exact .inr (.inl ⟨i, g, fun x r => (e x r).trans (he _ _)⟩)
      · exact .inr (.inr (.inl ⟨i, g, fun x r => (e x r).trans (he _ _)⟩))
      · exact .inr (.inr (.inr ⟨b, g, fun x r => (e x r).trans (he _ _)⟩))
  mask_xor := mask_xor
  word_xor := word_xor

end Netlist

end Masking
