/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic

/-!
# The output sharing of an SNI gadget is uniform

Let `G` be a gadget that implements a function `f`. Select one output sharing `l`. It has `nO`
shares. Assume the hypotheses of the next section.
Then for each fixed input, the output sharing `l` is a uniformly random sharing of the output
secret. Thus each `nO - 1` shares of this output sharing are jointly uniform.

A refresh gadget is the case in which `f` is the identity.

## The hypotheses of the general statements

The general statements of this file and of `Masking.LowerBounds.Refresh.Randomness` use these
hypotheses:

* **Correctness:** `Implements G encIn encOut f`.
* **Simulation of the outputs:** `OutputsSimulatable G (nO - 1)`. Each set of at most `nO - 1`
  output positions is simulatable from no input shares. `IsSNI G (nO - 1)` gives this property.
* **Output encoding:** `encOut.IsShareBijective`. With all other shares fixed, each share is a
  bijective function of the secret.
* **Input encoding:** `encIn.IsSurjective`. Each secret has an input sharing.
* **Function:** `f` is surjective at the output `l`, thus `Function.Surjective fun s => f s l`.

The last two hypotheses together make sure that each value occurs as an output secret for an
input of the gadget. The surjectivity of `f` alone is not sufficient. Example: the input encoding
always gives the secret 0, the output encoding is the XOR of two bits, and `f` is the identity.
Then a gadget with the constant output shares 0 is correct and 1-SNI, and it uses no random value.

The encodings `xorEncoding`, `addEncoding`, and `boolEncoding` satisfy the hypotheses for one or
more shares. If the sample space is not empty, the hypothesis on the output encoding follows from
the other hypotheses (`Masking.OutputsSimulatable.isShareBijective`).

## The argument

1. Each set of at most `nO - 1` output shares has a distribution that does not depend on the
   input (`Masking.IsSNI.outputsSimulatable`).
2. All output shares but share `j`, together with the output secret, determine share `j`.
   Thus the number of random values that give a full output tuple `w` is the number of random
   values that give `w` at the positions different from `j`.
3. By item 1, this number does not change when the input changes to an input with a different
   secret. For that input, the same positions give a tuple `w'` that is different from `w` at
   position `j` only. The hypotheses on `encIn` and on `f` give this input.
4. A sequence of such steps connects each two output tuples. Thus all output tuples that decode
   to the output secret of their input have the same count.

Item 1 is the only property of SNI that the proof uses. The definition
`Masking.OutputsSimulatable` gives this property a name.

## Empty types

`Masking.SameDist` and `Masking.IsUniform` compare products of counts and sizes. Thus they hold for
an empty reason when a sample space is empty. Read `Masking.HasUniformOutput` as a statement about
probabilities only if the sample space of the gadget is not empty and the secret has a sharing.
In the main theorem, correctness gives the second condition from the first condition. The sample
space of a circuit, `Fin randCount → V`, is not empty when `V` is not empty.

## Main definitions

* `Masking.Encoding.IsShareBijective enc`: with all other shares fixed, each share is a bijective
  function of the secret. `xorEncoding`, `addEncoding`, and `boolEncoding` have this property.
* `Masking.OutputsSimulatable G t`: each set of at most `t` output positions is simulatable from
  no input shares.
* `Masking.HasUniformOutput G x l enc s`: for the input `x`, the output sharing `l` has the
  distribution of a uniformly random sharing of `s`.

## Main statements

* `Masking.OutputsSimulatable.hasUniformOutput`: the general uniformity statement.
* `Masking.OutputsSimulatable.isUniform_restrict`: each `nO - 1` shares of the output sharing are
  jointly uniform.
* `Masking.OutputsSimulatable.isShareBijective`: the hypothesis on the output encoding follows from
  the other hypotheses if the sample space is not empty.
* `Masking.OutputsSimulatable.bijective_output`: if the sample space has the smallest possible
  size, the random values and the sharings of the output secret correspond one to one.
* `Masking.IsSNI.isUniform_xorRefresh`: a correct `(n - 1)`-SNI refresh for Boolean masking.
* `Masking.IsSNI.isUniform_addRefresh`: a correct `(n - 1)`-SNI refresh for a finite commutative
  group.
-/

@[expose] public section

namespace Masking

variable {ι κ : Type*} {nI nO n : ℕ} {V R R' W Ω Ω' : Type*}

/-! ### More facts about uniform random variables -/

section Uniform

variable [Fintype R] [Fintype R'] [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']

omit [Fintype Ω] in
private theorem count_of_subsingleton [Subsingleton Ω] (f : R → Ω) (v : Ω) :
    count f v = Fintype.card R := by
  unfold count
  rw [Finset.filter_true_of_mem fun r _ => Subsingleton.elim _ _, Finset.card_univ]

/-- The size of the codomain of a uniform random variable divides the size of the sample
space. -/
theorem IsUniform.card_dvd {f : R → Ω} (hf : IsUniform f) :
    Fintype.card Ω ∣ Fintype.card R := by
  cases isEmpty_or_nonempty R with
  | inl hR => simp
  | inr hR =>
    obtain ⟨r⟩ := hR
    exact ⟨count f (f r), by rw [Nat.mul_comm]; exact (hf (f r)).symm⟩

/-- A random variable is uniform when all its counts are equal. -/
theorem isUniform_of_count_eq {f : R → Ω} (h : ∀ v v', count f v = count f v') :
    IsUniform f := by
  intro v
  rw [← sum_count f, Finset.sum_congr rfl fun v' _ => h v' v]
  simp [Nat.mul_comm]

/-- A uniform function after a uniform random variable is uniform. -/
theorem IsUniform.comp_isUniform {f : R → Ω} (hf : IsUniform f) {φ : Ω → Ω'}
    (hφ : IsUniform φ) : IsUniform (φ ∘ f) := by
  intro w
  cases isEmpty_or_nonempty Ω with
  | inl hΩ =>
    have : IsEmpty R := ⟨fun r => isEmptyElim (f r)⟩
    simp [count]
  | inr hΩ =>
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Ω))
    have h : count (φ ∘ f) w * Fintype.card Ω = count φ w * Fintype.card R := by
      rw [count_comp, Finset.sum_mul, Finset.sum_congr rfl fun v _ => hf v, Finset.sum_const,
        smul_eq_mul]
      rfl
    rw [Nat.mul_right_comm, h, Nat.mul_right_comm, hφ w, Nat.mul_comm]

/-- A random variable with the distribution of a uniform random variable is uniform. -/
theorem SameDist.isUniform [Nonempty R'] {f : R → Ω} {g : R' → Ω} (h : SameDist f g)
    (hg : IsUniform g) : IsUniform f := by
  intro v
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := R'))
  rw [Nat.mul_right_comm, h v, Nat.mul_right_comm, hg v, Nat.mul_comm]

/-- Remove randomness that `f` does not use. -/
theorem IsUniform.of_fst [Nonempty R'] {f : R → Ω}
    (h : IsUniform (fun p : R × R' => f p.1)) : IsUniform f := by
  intro v
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := R'))
  rw [Nat.mul_right_comm, ← count_fst, h v, Fintype.card_prod]

/-- The projection of a uniformly random tuple to a set of positions is uniform. -/
theorem isUniform_restrict {α : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    (T : Finset α) : IsUniform (fun x : α → V => T.restrict x) := by
  let e := Equiv.piEquivPiSubtypeProd (fun a => a ∈ T) (fun _ : α => V)
  have h := (isUniform_of_bijective (R := {a // a ∈ T} → V) Function.bijective_id).fst
    (R' := {a // a ∉ T} → V)
  intro v
  have hc := count_comp_equiv e (fun p => id p.1) v
  rw [Fintype.card_congr e, ← h v, ← hc]
  rfl

end Uniform

/-! ### Encodings in which each share is a bijective function of the secret

The other shares are fixed. -/

namespace Encoding

/-- With all other shares fixed, each share is a bijective function of the secret. Thus the share
and the secret determine each other when the other shares are known. -/
def IsShareBijective (enc : Encoding n V) : Prop :=
  ∀ (j : Fin n) (x : Fin n → V), Function.Bijective fun a => enc.decode (Function.update x j a)

instance IsShareBijective.decidable [Fintype V] [DecidableEq V] (enc : Encoding n V) :
    Decidable enc.IsShareBijective := by
  unfold IsShareBijective
  infer_instance

/-- All shares but one and the secret determine the sharing. -/
theorem IsShareBijective.eq_of_agree {enc : Encoding n V} (h : enc.IsShareBijective) (j : Fin n)
    {x y : Fin n → V} (hxy : ∀ i, i ≠ j → x i = y i) (hs : enc.decode x = enc.decode y) :
    x = y := by
  have hy : y = Function.update x j (y j) := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    · simp [hi, hxy i hi]
  have he : x j = y j := (h j x).injective (by
    simp only [← hy, Function.update_eq_self, hs])
  rw [hy, ← he, Function.update_eq_self]

/-- Let an encoding have one or more shares. Assume that, with all other shares fixed, each share
is a bijective function of the secret. Then each secret has a sharing. -/
theorem IsShareBijective.isSurjective [Nonempty V] {enc : Encoding (n + 1) V}
    (h : enc.IsShareBijective) : enc.IsSurjective := by
  intro s
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨a, ha⟩ := (h 0 fun _ => v).surjective s
  exact ⟨_, ha⟩

/-- A sharing of `s` and one more value correspond to a tuple of `n` values: the value replaces
share `j`. -/
private theorem IsShareBijective.bijective_replace {enc : Encoding n V}
    (h : enc.IsShareBijective) (s : V) (j : Fin n) :
    Function.Bijective fun p : enc.Sharing s × V => Function.update p.1.1 j p.2 := by
  constructor
  · rintro ⟨x, a⟩ ⟨y, b⟩ he
    have hab : a = b := by simpa using congrFun he j
    have hxy : x = y := by
      apply Subtype.ext
      refine h.eq_of_agree j (fun i hi => ?_) (x.2.trans y.2.symm)
      simpa [hi] using congrFun he i
    rw [hab, hxy]
  · intro y
    obtain ⟨a, ha⟩ := (h j y).surjective s
    exact ⟨(⟨_, ha⟩, y j), by simp⟩

/-- Each secret has `|V| ^ (n - 1)` sharings, for one or more shares. -/
theorem IsShareBijective.card_sharing [Fintype V] [DecidableEq V] {enc : Encoding n V}
    (h : enc.IsShareBijective) (hn : 0 < n) (s : V) :
    Fintype.card (enc.Sharing s) = Fintype.card V ^ (n - 1) := by
  have : Nonempty V := ⟨s⟩
  have hc := Fintype.card_of_bijective (h.bijective_replace s ⟨0, hn⟩)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := V))
  rw [hc, ← pow_succ, Nat.sub_add_cancel hn]

/-- Each `n - 1` shares of a uniformly random sharing are jointly uniform. -/
theorem IsShareBijective.isUniform_restrict [Fintype V] [DecidableEq V] {enc : Encoding n V}
    (h : enc.IsShareBijective) (s : V) (T : Finset (Fin n)) (hT : T.card < n) :
    IsUniform (fun y : enc.Sharing s => T.restrict y.1) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show T.card < (Finset.univ : Finset (Fin n)).card by simpa using hT)
  let φ : enc.Sharing s × V → (Fin n → V) := fun p => Function.update p.1.1 j p.2
  have hu := (isUniform_of_bijective (h.bijective_replace s j)).comp_isUniform
    (Masking.isUniform_restrict (V := V) T)
  have he : (fun x : Fin n → V => T.restrict x) ∘ φ =
      fun p : enc.Sharing s × V => T.restrict p.1.1 := by
    funext p i
    have hi : i.1 ≠ j := fun e => hj (e ▸ i.2)
    simp [φ, hi]
  rw [he] at hu
  have : Nonempty V := ⟨s⟩
  exact IsUniform.of_fst (R' := V) (f := fun y : enc.Sharing s => T.restrict y.1) hu

end Encoding

private theorem xor_bijective {k : ℕ} (c : BitVec k) : Function.Bijective fun a => a ^^^ c :=
  Function.Involutive.bijective fun a => by simp [BitVec.xor_assoc]

private theorem xorSum_update {n k : ℕ} (x : Fin n → BitVec k) (j : Fin n) (a : BitVec k) :
    xorSum (Function.update x j a) = a ^^^ (x j ^^^ xorSum x) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [xorSum_succ, xorSum_succ x, ← BitVec.xor_assoc (x 0)]
      simp
    | succ j =>
      have he : (fun i : Fin n => Function.update x j.succ a i.succ) =
          Function.update (fun i : Fin n => x i.succ) j a := by
        funext i
        by_cases hi : i = j
        · subst i; simp
        · simp [hi]
      rw [xorSum_succ, xorSum_succ x, he, ih, Function.update_of_ne (Fin.succ_ne_zero j).symm]
      ac_rfl

/-- In Boolean masking, with all other shares fixed, each share is a bijective function of the
secret. -/
theorem xorEncoding_isShareBijective (n k : ℕ) : (xorEncoding n k).IsShareBijective := by
  intro j x
  simp only [xorEncoding, xorSum_update]
  exact xor_bijective _

/-- In arithmetic masking, with all other shares fixed, each share is a bijective function of the
secret. -/
theorem addEncoding_isShareBijective (n : ℕ) (V : Type*) [AddCommGroup V] :
    (addEncoding n V).IsShareBijective := by
  intro j x
  have he : (fun a => (addEncoding n V).decode (Function.update x j a)) =
      fun a => a + ∑ i ∈ Finset.univ \ {j}, x i := by
    funext a
    exact Finset.sum_update_of_mem (Finset.mem_univ j) x a
  rw [he]
  exact (Equiv.addRight _).bijective

/-- In Boolean masking on bits, with all other shares fixed, each share is a bijective function of
the secret. -/
theorem boolEncoding_isShareBijective (n : ℕ) : (boolEncoding n).IsShareBijective := by
  intro j x
  refine Finite.injective_iff_bijective.mp ?_
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    intro a b hab
    simp only [boolEncoding, List.ofFn_succ, List.foldr_cons] at hab
    cases j using Fin.cases with
    | zero => simpa using hab
    | succ j =>
      have he (c : Bool) : (fun i : Fin n => Function.update x j.succ c i.succ) =
          Function.update (fun i : Fin n => x i.succ) j c := by
        funext i
        by_cases hi : i = j
        · subst i; simp
        · simp [hi]
      rw [he, he, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm] at hab
      exact ih j _ (Bool.xor_right_inj.mp hab)

/-! ### Output shares that are simulatable from no input shares -/

section Outputs

variable [Fintype R] [DecidableEq V] [DecidableEq W]

/-- Each set of at most `t` output positions is simulatable from no input shares. The positions can
be in different output sharings. -/
def OutputsSimulatable (G : Gadget ι κ nI nO V R W) (t : ℕ) : Prop :=
  ∀ O : Finset (κ × Fin nO), O.card ≤ t → Simulatable (G.obs (G.outWires O)) (fun _ => ∅)

instance OutputsSimulatable.decidable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype V] (G : Gadget ι κ nI nO V R W) (t : ℕ) : Decidable (OutputsSimulatable G t) := by
  unfold OutputsSimulatable
  infer_instance

/-- In a `t`-SNI gadget, each set of at most `t` output positions is simulatable from no input
shares. This is not a statement about the full output: all output shares together can determine
the secret. -/
theorem IsSNI.outputsSimulatable {G : Gadget ι κ nI nO V R W} {t : ℕ} (h : IsSNI G t) :
    OutputsSimulatable G t :=
  h.simulatable_outputs

/-- The output shares of one sharing at the positions in `T` have the same distribution for all
inputs. -/
theorem OutputsSimulatable.sameDist_restrict {G : Gadget ι κ nI nO V R W} {t : ℕ}
    (h : OutputsSimulatable G t) (l : κ) (T : Finset (Fin nO)) (hT : T.card ≤ t)
    (x x' : ι → Fin nI → V) :
    SameDist (fun r => T.restrict (G.output x r l)) (fun r => T.restrict (G.output x' r l)) := by
  classical
  let O : Finset (κ × Fin nO) := T.image (Prod.mk l)
  have hs := (h O (Finset.card_image_le.trans hT)).comp
    (fun v (j : T) => v ⟨G.out l j.1,
      Finset.mem_image.mpr ⟨(l, j.1), Finset.mem_image_of_mem _ j.2, rfl⟩⟩)
  exact hs x x' (fun _ _ hj => absurd hj (Finset.notMem_empty _))

/-- For the input `x`, the output sharing `l` has the distribution of a uniformly random sharing of
the secret `s`.

The definition uses `Masking.SameDist`. Thus it compares products of counts and sizes. It is a
statement about probabilities if the two sample spaces are not empty: `Nonempty R` and
`Nonempty (enc.Sharing s)`. If one of them is empty, the statement holds for an empty reason. -/
def HasUniformOutput [Fintype V] (G : Gadget ι κ nI nO V R W) (x : ι → Fin nI → V) (l : κ)
    (enc : Encoding nO V) (s : V) : Prop :=
  SameDist (fun r => G.output x r l) (fun y : enc.Sharing s => y.1)

instance HasUniformOutput.decidable [Fintype V] (G : Gadget ι κ nI nO V R W)
    (x : ι → Fin nI → V) (l : κ) (enc : Encoding nO V) (s : V) :
    Decidable (HasUniformOutput G x l enc s) := by
  unfold HasUniformOutput
  infer_instance

variable {G : Gadget ι κ nI nO V R W} {encIn : Encoding nI V} {encOut : Encoding nO V}
  {f : (ι → V) → κ → V}

/-- One step of the proof: change the output tuple at one position, and change the input to an
input that agrees with the new output secret. -/
private theorem count_step (hout : OutputsSimulatable G (nO - 1))
    (himp : Implements G encIn encOut f) (henc : encOut.IsShareBijective) (l : κ) (j : Fin nO)
    {x x' : ι → Fin nI → V} {w w' : Fin nO → V} (hw : ∀ i, i ≠ j → w i = w' i)
    (hx : f (fun i => encIn.decode (x i)) l = encOut.decode w)
    (hx' : f (fun i => encIn.decode (x' i)) l = encOut.decode w') :
    count (fun r => G.output x r l) w = count (fun r => G.output x' r l) w' := by
  let T : Finset (Fin nO) := Finset.univ.erase j
  have hT : T.card ≤ nO - 1 := by simp [T]
  have key {z : ι → Fin nI → V} {v : Fin nO → V}
      (hz : f (fun i => encIn.decode (z i)) l = encOut.decode v) :
      count (fun r => G.output z r l) v =
        count (fun r => T.restrict (G.output z r l)) (T.restrict v) := by
    unfold count
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    refine henc.eq_of_agree j (fun i hi => ?_) ((himp z r l).trans hz)
    exact congrFun h ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
  have hr : T.restrict w = T.restrict w' :=
    funext fun i => hw i.1 (Finset.ne_of_mem_erase i.2)
  rw [key hx, key hx', hr]
  exact (hout.sameDist_restrict l T hT x x').count_eq _

/-- All output tuples that decode to the output secret of their input have the same count. -/
private theorem count_output_eq (hout : OutputsSimulatable G (nO - 1))
    (himp : Implements G encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l)
    {x x' : ι → Fin nI → V} {w w' : Fin nO → V}
    (hx : f (fun i => encIn.decode (x i)) l = encOut.decode w)
    (hx' : f (fun i => encIn.decode (x' i)) l = encOut.decode w') :
    count (fun r => G.output x r l) w = count (fun r => G.output x' r l) w' := by
  classical
  have hex (v : Fin nO → V) :
      ∃ z : ι → Fin nI → V, f (fun i => encIn.decode (z i)) l = encOut.decode v := by
    obtain ⟨s, hs⟩ := hf (encOut.decode v)
    choose z hz using fun i => hin (s i)
    exact ⟨z, by rw [funext hz]; exact hs⟩
  -- The claim for tuples that are different at the positions in `D` only.
  have walk (D : Finset (Fin nO)) : ∀ (x x' : ι → Fin nI → V) (w w' : Fin nO → V),
      D.Nonempty → (∀ i, i ∉ D → w i = w' i) →
      f (fun i => encIn.decode (x i)) l = encOut.decode w →
      f (fun i => encIn.decode (x' i)) l = encOut.decode w' →
      count (fun r => G.output x r l) w = count (fun r => G.output x' r l) w' := by
    induction D using Finset.induction_on with
    | empty => exact fun _ _ _ _ h => absurd h Finset.not_nonempty_empty
    | @insert j D _ ih =>
      intro x x' w w' _ hw hx hx'
      by_cases hD : D.Nonempty
      · let u := Function.update w j (w' j)
        obtain ⟨z, hz⟩ := hex u
        refine (count_step hout himp henc l j (w' := u) ?_ hx hz).trans
          (ih z x' u w' hD ?_ hz hx')
        · intro i hi
          simp [u, hi]
        · intro i hi
          by_cases hij : i = j
          · subst i; simp [u]
          · simpa [u, hij] using hw i (by simp [hij, hi])
      · rw [Finset.not_nonempty_iff_eq_empty] at hD
        subst hD
        exact count_step hout himp henc l j (fun i hi => hw i (by simpa using hi)) hx hx'
  cases nO with
  | zero => rw [count_of_subsingleton, count_of_subsingleton]
  | succ n =>
    exact walk Finset.univ x x' w w' Finset.univ_nonempty
      (fun i hi => absurd (Finset.mem_univ i) hi) hx hx'

variable [Fintype V]

/-- **Uniformity of the output sharing.** Assume:

* the gadget implements `f` for the encodings `encIn` and `encOut`;
* each set of at most `nO - 1` output positions is simulatable from no input shares;
* with all other shares fixed, each share of `encOut` is a bijective function of the secret;
* each secret has a sharing in `encIn`;
* `f` is surjective at the output `l`.

Then for each fixed input, the output sharing `l` is a uniformly random sharing of the output
secret. -/
theorem OutputsSimulatable.hasUniformOutput (hout : OutputsSimulatable G (nO - 1))
    (himp : Implements G encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l)
    (x : ι → Fin nI → V) :
    HasUniformOutput G x l encOut (f (fun i => encIn.decode (x i)) l) := by
  intro w
  let s := f (fun i => encIn.decode (x i)) l
  let c := count (fun r => G.output x r l)
  have hval : count (fun y : encOut.Sharing s => y.1) w =
      if encOut.decode w = s then 1 else 0 := by
    split
    · rename_i hw
      unfold count
      rw [Finset.card_eq_one]
      refine ⟨⟨w, hw⟩, ?_⟩
      ext y
      simp [Subtype.ext_iff]
    · rename_i hw
      rw [count_eq_zero_iff]
      exact fun y hy => hw (hy ▸ y.2)
  change c w * Fintype.card (encOut.Sharing s) =
    count (fun y : encOut.Sharing s => y.1) w * Fintype.card R
  rw [hval]
  split
  · rename_i hw
    have hc (y : encOut.Sharing s) : c y.1 = c w :=
      count_output_eq hout himp henc hin l hf y.2.symm hw.symm
    have hsum : ∑ y : encOut.Sharing s, c y.1 = Fintype.card R := by
      rw [← sum_count fun r => (⟨G.output x r l, himp x r l⟩ : encOut.Sharing s)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [c, count, Subtype.ext_iff]
    rw [Finset.sum_congr rfl fun y _ => hc y, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Nat.mul_comm] at hsum
    rw [hsum, Nat.one_mul]
  · rename_i hw
    rw [Nat.zero_mul, show c w = 0 from (count_eq_zero_iff _ _).mpr
      fun r hr => hw (hr ▸ himp x r l), Nat.zero_mul]

/-- **Each `nO - 1` shares of the output sharing `l` are jointly uniform**, for each fixed input.
The hypotheses are the hypotheses of `Masking.OutputsSimulatable.hasUniformOutput`. -/
theorem OutputsSimulatable.isUniform_restrict (hout : OutputsSimulatable G (nO - 1))
    (himp : Implements G encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l)
    (x : ι → Fin nI → V) (T : Finset (Fin nO)) (hT : T.card < nO) :
    IsUniform (fun r => T.restrict (G.output x r l)) := by
  intro v
  cases isEmpty_or_nonempty R with
  | inl hR => simp [count]
  | inr hR =>
    obtain ⟨r⟩ := hR
    have : Nonempty (encOut.Sharing (f (fun i => encIn.decode (x i)) l)) :=
      ⟨⟨G.output x r l, himp x r l⟩⟩
    have h := (hout.hasUniformOutput himp henc hin l hf x).comp (fun w => T.restrict w)
    exact h.isUniform (henc.isUniform_restrict _ T hT) v

/-- **The hypothesis on the output encoding follows from the other hypotheses** of
`Masking.OutputsSimulatable.hasUniformOutput` if the sample space is not empty.

The proof starts with an output tuple that occurs. The simulation of the other shares gives, for
each secret, a value of share `j` that decodes to this secret. The type `V` is finite. Thus share
`j` is a bijective function of the secret, and the tuple with each other share `j` occurs also. -/
theorem OutputsSimulatable.isShareBijective [Nonempty R] (hout : OutputsSimulatable G (nO - 1))
    (himp : Implements G encIn encOut f) (hin : encIn.IsSurjective) (l : κ)
    (hf : Function.Surjective fun s => f s l) : encOut.IsShareBijective := by
  classical
  let Occurs : (Fin nO → V) → Prop := fun w => ∃ x r, G.output x r l = w
  have hex (v : V) : ∃ z : ι → Fin nI → V, f (fun i => encIn.decode (z i)) l = v := by
    obtain ⟨s, hs⟩ := hf v
    choose z hz using fun i => hin (s i)
    exact ⟨z, by rw [funext hz]; exact hs⟩
  have step (w : Fin nO → V) (hw : Occurs w) (j : Fin nO) :
      (Function.Bijective fun a => encOut.decode (Function.update w j a)) ∧
        ∀ a, Occurs (Function.update w j a) := by
    obtain ⟨x, r, rfl⟩ := hw
    have hs (s : V) : ∃ a, Occurs (Function.update (G.output x r l) j a) ∧
        encOut.decode (Function.update (G.output x r l) j a) = s := by
      obtain ⟨z, hz⟩ := hex s
      obtain ⟨e, he⟩ :=
        (hout.sameDist_restrict l (Finset.univ.erase j) (by simp) x z).exists_equiv
      have hu : Function.update (G.output x r l) j (G.output z (e r) l j) =
          G.output z (e r) l := by
        funext i
        by_cases hi : i = j
        · subst i; simp
        · rw [Function.update_of_ne hi]
          exact (congrFun (he r) ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩).symm
      exact ⟨G.output z (e r) l j, ⟨z, e r, hu.symm⟩, by rw [hu]; exact (himp z (e r) l).trans hz⟩
    choose a ha using hs
    have hb : Function.Bijective fun a => encOut.decode (Function.update (G.output x r l) j a) :=
      Function.Surjective.bijective_of_finite fun s => ⟨a s, (ha s).2⟩
    refine ⟨hb, fun b => ?_⟩
    have hab := hb.injective (ha (encOut.decode (Function.update (G.output x r l) j b))).2
    exact hab ▸ (ha _).1
  intro j w
  obtain ⟨x₀, _⟩ := hex (w j)
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have all (D : Finset (Fin nO)) : Occurs (D.piecewise w (G.output x₀ r₀ l)) := by
    induction D using Finset.induction_on with
    | empty => exact ⟨x₀, r₀, by simp⟩
    | @insert i D _ ih =>
      rw [Finset.piecewise_insert]
      exact (step _ ih i).2 _
  exact (step w (by simpa using all Finset.univ) j).1

/-- **The case of equality.** The hypotheses are the hypotheses of
`Masking.OutputsSimulatable.hasUniformOutput`. Assume also that the output has one or more shares
and that the sample space has the smallest possible size, `|V| ^ (nO - 1)`.
Then for each fixed input, each sharing of the output secret comes from exactly one random value. -/
theorem OutputsSimulatable.bijective_output (hout : OutputsSimulatable G (nO - 1))
    (himp : Implements G encIn encOut f) (henc : encOut.IsShareBijective)
    (hin : encIn.IsSurjective) (l : κ) (hf : Function.Surjective fun s => f s l) (hO : 0 < nO)
    (hR : Fintype.card R = Fintype.card V ^ (nO - 1)) (x : ι → Fin nI → V) :
    Function.Bijective fun r =>
      (⟨G.output x r l, himp x r l⟩ :
        encOut.Sharing (f (fun i => encIn.decode (x i)) l)) := by
  have hcard := hR.trans (henc.card_sharing hO (f (fun i => encIn.decode (x i)) l)).symm
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun y => ?_, hcard⟩
  have hpos : 0 < Fintype.card (encOut.Sharing (f (fun i => encIn.decode (x i)) l)) :=
    Fintype.card_pos_iff.mpr ⟨y⟩
  have h := hout.hasUniformOutput himp henc hin l hf x y.1
  rw [hcard] at h
  have hy : count (fun z : encOut.Sharing (f (fun i => encIn.decode (x i)) l) => z.1) y.1 ≠ 0 :=
    fun h₀ => (count_eq_zero_iff _ _).mp h₀ y rfl
  have hc : count (fun r => G.output x r l) y.1 ≠ 0 := by
    rw [Nat.eq_of_mul_eq_mul_right hpos h]
    exact hy
  by_contra hne
  exact hc ((count_eq_zero_iff _ _).mpr fun r hr => hne ⟨r, Subtype.ext hr⟩)

/-- **The converse**, for a gadget with exactly one output sharing. Assume:

* the output sharing has one or more shares;
* with all other shares fixed, each share of `encOut` is a bijective function of the secret;
* for **each** input `x`, the output sharing is a uniformly random sharing of a secret `g x`.

Then each set of at most `nO - 1` output positions is simulatable from no input shares.
The gadget can implement a function, but the statement does not need this. -/
theorem outputsSimulatable_of_hasUniformOutput [Unique κ] (hO : 0 < nO)
    (henc : encOut.IsShareBijective) (g : (ι → Fin nI → V) → V)
    (h : ∀ x, HasUniformOutput G x default encOut (g x)) :
    OutputsSimulatable G (nO - 1) := by
  intro O hOc
  let T : Finset (Fin nO) := O.image Prod.snd
  have hT : T.card < nO := lt_of_le_of_lt (Finset.card_image_le.trans hOc) (by omega)
  have hidx (w : G.outWires O) : ∃ j : T, G.out default j.1 = w.1 := by
    obtain ⟨⟨l, j⟩, hj, hw⟩ := Finset.mem_image.mp w.2
    obtain rfl := Unique.eq_default l
    exact ⟨⟨j, Finset.mem_image_of_mem Prod.snd hj⟩, hw⟩
  choose idx hidx using hidx
  have hu : Simulatable (fun x r => T.restrict (G.output x r default)) (fun _ => ∅) := by
    apply simulatable_empty_of_isUniform
    intro x v
    have : Nonempty (encOut.Sharing (g x)) := by
      have : Nonempty V := ⟨g x⟩
      obtain ⟨a, ha⟩ := (henc ⟨0, hO⟩ (fun _ => g x)).surjective (g x)
      exact ⟨⟨_, ha⟩⟩
    exact ((h x).comp (fun w => T.restrict w)).isUniform (henc.isUniform_restrict _ T hT) v
  have hs := hu.comp (fun (v : T → V) (w : G.outWires O) => v (idx w))
  have he : G.obs (G.outWires O) =
      fun x r (w : G.outWires O) => T.restrict (G.output x r default) (idx w) := by
    funext x r w
    exact congrArg (fun z => G.wire z x r) (hidx w).symm
  rw [he]
  exact hs

end Outputs

/-! ### Refresh gadgets

A refresh gadget has one input sharing and one output sharing. It implements the identity. -/

section Refresh

variable [Fintype R] [DecidableEq W]

private theorem surjective_eval [Unique ι] :
    Function.Surjective fun s : ι → V => s default :=
  fun v => ⟨fun _ => v, rfl⟩

/-- **Boolean masking, all output shares.** A correct refresh of `n` shares that is
`(n - 1)`-SNI gives, for each fixed input, a uniformly random sharing of the secret. -/
theorem IsSNI.hasUniformOutput_xorRefresh {n k : ℕ}
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W} (hsni : IsSNI G (n - 1))
    (himp : Implements G (xorEncoding n k) (xorEncoding n k) (fun s => s))
    (x : Fin 1 → Fin n → BitVec k) :
    HasUniformOutput G x 0 (xorEncoding n k) (xorSum (x 0)) := by
  cases n with
  | zero =>
    intro w
    rw [count_of_subsingleton, count_of_subsingleton, Nat.mul_comm]
  | succ n =>
    exact hsni.outputsSimulatable.hasUniformOutput himp (xorEncoding_isShareBijective _ _)
      (xorEncoding_isSurjective n k) 0 surjective_eval x

/-- **Boolean masking, `n - 1` output shares.** Let `G` be a correct refresh of `n` shares that
is `(n - 1)`-SNI. For each fixed input, the output shares at the positions in `T` are jointly
uniform if `T` has less than `n` positions. -/
theorem IsSNI.isUniform_xorRefresh {n k : ℕ}
    {G : Gadget (Fin 1) (Fin 1) n n (BitVec k) R W} (hsni : IsSNI G (n - 1))
    (himp : Implements G (xorEncoding n k) (xorEncoding n k) (fun s => s))
    (x : Fin 1 → Fin n → BitVec k) (T : Finset (Fin n)) (hT : T.card < n) :
    IsUniform (fun r => T.restrict (G.output x r 0)) := by
  cases n with
  | zero => exact absurd hT (Nat.not_lt_zero _)
  | succ n =>
    exact hsni.outputsSimulatable.isUniform_restrict himp (xorEncoding_isShareBijective _ _)
      (xorEncoding_isSurjective n k) 0 surjective_eval x T hT

/-- **Masking in a finite commutative group.** Let `G` be a correct refresh of `n` additive
shares that is `(n - 1)`-SNI. For each fixed input, the output shares at the positions in `T`
are jointly uniform if `T` has less than `n` positions. -/
theorem IsSNI.isUniform_addRefresh {n : ℕ} [AddCommGroup V] [Fintype V] [DecidableEq V]
    {G : Gadget (Fin 1) (Fin 1) n n V R W} (hsni : IsSNI G (n - 1))
    (himp : Implements G (addEncoding n V) (addEncoding n V) (fun s => s))
    (x : Fin 1 → Fin n → V) (T : Finset (Fin n)) (hT : T.card < n) :
    IsUniform (fun r => T.restrict (G.output x r 0)) := by
  cases n with
  | zero => exact absurd hT (Nat.not_lt_zero _)
  | succ n =>
    exact hsni.outputsSimulatable.isUniform_restrict himp (addEncoding_isShareBijective _ _)
      (addEncoding_isSurjective n V) 0 surjective_eval x T hT

end Refresh

end Masking
