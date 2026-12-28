/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.B2AProgram
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The semantic gadget of the conversion of one bit

The conversion of Algorithm 6 (Schneider et al., PKC 2019) has the stages `1, …, n - 1`.
Stage `m + 1` has `m + 1` arithmetic shares `A l` as input. It computes

* the refresh `B l = A l - r l` for `l ≤ m`, and `B (m + 1) = r 0 + … + r m`;
* the shares `B l - 2 * (B l * x)`, where `x` is the Boolean share `m + 1`;
* the addition of `x` to the first share.

This file proves for each commutative ring that the semantic gadget is correct
(`Masking.B2ABit.sem_implements`). For each finite commutative ring, it proves that the gadget is
NI for each order (`Masking.B2ABit.sem_isNI`).

## The proof of non-interference

The proof is an induction on the stage. Let `P` be the probes on the last stage, and let this
stage be positive. A classification of the wires splits the proof into two cases. The predicate
`Wire.ReadsMask` is true for a random value, for a sum of random values, and for a function of the
last share `B (m + 1)`, which is the sum of all random values of the stage.

* If `ReadsMask` holds for a probe of `P`, the coupling does not change the random values of the
  stage. The simulation asks for the share `A l` for each other probe. These are at most `|P| - 1`
  shares. The Boolean share `x` is one more share.
* If `ReadsMask` holds for no probe of `P`, each probe is the input share `x` or reads one value
  `B l` with `l ≤ m`. The random value `r l` masks `B l`. The simulation asks for the Boolean
  share `x` only.

In the two cases, the stage uses at most `|P|` shares. A probe on the share `x` itself needs no
share `A l`. The proof counts one such share for it, which is not necessary but is permitted.

The proof is a derivation of this project. The proof of Proposition 3 in the reference uses a
simulator with other cases. For `|V| > 2`, the statement covers more inputs than Boolean shares:
the shares are arbitrary elements of the ring. The statement is for each order. This gives no
additional strength above the order `n - 1`: for `n` or more probes, a simulation can use all
shares of the input.
-/

@[expose] public section

namespace Masking

namespace B2ABit

open MaskedMatrix (Pair)

variable {V : Type*} [CommRing V] {n : ℕ}

/-! ### Values -/

/-- The sum of the first `l + 1` random values of a stage. -/
def maskSum (r : ℕ → V) (l : ℕ) : V := ∑ i ∈ Finset.range (l + 1), r i

/-- The refresh from `m + 1` shares `A` to `m + 2` shares. -/
def masked (A r : ℕ → V) (m l : ℕ) : V := if l ≤ m then A l - r l else maskSum r m

/-- The value `b - 2 * (b * x)`. -/
def twist (b x : V) : V := b - (b * x + b * x)

/-- The arithmetic shares after each stage. The random value `l` of stage `m` is `r m l`. -/
def shareOf (x : ℕ → V) (r : ℕ → ℕ → V) : ℕ → ℕ → V
  | 0, _ => x 0
  | m + 1, l => twist (masked (shareOf x r m) (r (m + 1)) m l) (x (m + 1)) +
      if l = 0 then x (m + 1) else 0

/-- The XOR of the first `m + 1` Boolean shares, in its arithmetic form. -/
def xorOf (x : ℕ → V) : ℕ → V
  | 0 => x 0
  | m + 1 => ringXor (xorOf x m) (x (m + 1))

/-- The refresh keeps the sum of the shares. -/
theorem sum_masked (A r : ℕ → V) (m : ℕ) :
    ∑ l ∈ Finset.range (m + 2), masked A r m l = ∑ l ∈ Finset.range (m + 1), A l := by
  rw [Finset.sum_range_succ]
  have h : ∑ l ∈ Finset.range (m + 1), masked A r m l =
      ∑ l ∈ Finset.range (m + 1), (A l - r l) :=
    Finset.sum_congr rfl fun l hl => by
      have := Finset.mem_range.mp hl
      simp [masked, show l ≤ m by omega]
  rw [h, Finset.sum_sub_distrib]
  simp [masked, maskSum]

/-- After stage `m`, the arithmetic shares are a sharing of the XOR of the first `m + 1` Boolean
shares. -/
theorem sum_shareOf (x : ℕ → V) (r : ℕ → ℕ → V) (m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), shareOf x r m l = xorOf x m := by
  induction m with
  | zero => simp [shareOf, xorOf]
  | succ m ih =>
    have ht : ∀ b y : V, twist b y = b * (1 - 2 * y) := fun b y => by unfold twist; ring
    simp only [shareOf, Finset.sum_add_distrib, ht]
    rw [← Finset.sum_mul, sum_masked, ih]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, ↓reduceIte, xorOf, ringXor]
    ring

theorem foldr_ringXor (l : List V) (a : V) :
    l.foldr ringXor a = ringXor (l.foldr ringXor 0) a := by
  induction l with
  | nil => simp
  | cons b l ih => rw [List.foldr_cons, ih, List.foldr_cons, ringXor_assoc]

theorem xorOf_eq (x : ℕ → V) (m : ℕ) :
    xorOf x m = (bitEncoding (m + 1) V).decode fun j => x j := by
  induction m with
  | zero => simp [xorOf, bitEncoding, List.ofFn_succ]
  | succ m ih =>
    simp only [bitEncoding] at ih ⊢
    rw [List.ofFn_succ', List.concat_eq_append, List.foldr_append, foldr_ringXor, xorOf, ih]
    simp

/-! ### Wires -/

/-- The wires of the conversion. The first number `m` is the index of the stage `m + 1`, and the
second number is the index of the share. For `out`, the first number is the index of the stage. -/
inductive Wire
  /-- The constant wire with the value zero. -/
  | zero
  /-- A Boolean share. -/
  | share (i : ℕ)
  /-- A random value. -/
  | rand (m l : ℕ)
  /-- The value `A l - r l`. -/
  | diff (m l : ℕ)
  /-- A partial sum of the random values. -/
  | sum (m l : ℕ)
  /-- The product `B l * x`. -/
  | prod (m l : ℕ)
  /-- The value `2 * (B l * x)`. -/
  | dbl (m l : ℕ)
  /-- The value `B l - 2 * (B l * x)`. -/
  | twist (m l : ℕ)
  /-- An arithmetic share after a stage. -/
  | out (m l : ℕ)
  deriving DecidableEq

namespace Wire

/-- The value of a wire. -/
def value (x : ℕ → V) (r : ℕ → ℕ → V) : Wire → V
  | .zero => 0
  | .share i => x i
  | .rand m l => r (m + 1) l
  | .diff m l => shareOf x r m l - r (m + 1) l
  | .sum m l => maskSum (r (m + 1)) l
  | .prod m l => masked (shareOf x r m) (r (m + 1)) m l * x (m + 1)
  | .dbl m l => masked (shareOf x r m) (r (m + 1)) m l * x (m + 1) +
      masked (shareOf x r m) (r (m + 1)) m l * x (m + 1)
  | .twist m l => B2ABit.twist (masked (shareOf x r m) (r (m + 1)) m l) (x (m + 1))
  | .out m l => shareOf x r m l

/-- The conversion with `n` shares has this wire. -/
def Valid (n : ℕ) : Wire → Prop
  | .zero => True
  | .share i => i < n
  | .rand m l | .diff m l | .sum m l => l ≤ m ∧ m + 1 < n
  | .prod m l | .dbl m l | .twist m l => l ≤ m + 1 ∧ m + 1 < n
  | .out m l => l ≤ m ∧ m < n

/-- The stage that computes a wire. -/
def level : Wire → ℕ
  | .zero => 0
  | .share i => i
  | .rand m _ | .diff m _ | .sum m _ | .prod m _ | .dbl m _ | .twist m _ => m + 1
  | .out m _ => m

/-- The case split of the proof of `simulate` for a wire of a positive stage. The predicate is true
for a random value, for a sum of random values, and for a function of the last share `B (m + 1)`.
This is an aid of the proof, not a description of the dependencies: for example, it is true for
the wire `out 0 0`, which has the value `x 0`. The proof uses it for positive stages only. -/
def ReadsMask : Wire → Prop
  | .zero | .share _ | .diff _ _ => False
  | .rand _ _ | .sum _ _ => True
  | .prod m l | .dbl m l | .twist m l => m < l
  | .out m l => m ≤ l

instance : DecidablePred ReadsMask := fun w => by
  cases w <;> unfold ReadsMask <;> infer_instance

/-- The index `l` of the masked share `B l` that a wire reads. For a wire that needs no share of
the earlier stage, the value is the placeholder `0`. -/
def idx : Wire → ℕ
  | .zero | .share _ | .rand _ _ | .sum _ _ => 0
  | .diff _ l | .prod _ l | .dbl _ l | .twist _ l | .out _ l => l

theorem level_le {w : Wire} (h : w.Valid n) : w.level ≤ n := by
  cases w <;> simp only [Valid, level] at h ⊢ <;> omega

end Wire

open Masking.B2ABit.Wire

/-- The arithmetic shares after stage `m` depend on the random values of the stages up to `m`. -/
theorem shareOf_congr {x : ℕ → V} {r r' : ℕ → ℕ → V} {m : ℕ} (h : ∀ i ≤ m, r i = r' i) :
    shareOf x r m = shareOf x r' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext l
    rw [shareOf, shareOf, ih fun i hi => h i (by omega), h (m + 1) le_rfl]

theorem value_congr {x : ℕ → V} {r r' : ℕ → ℕ → V} (w : Wire)
    (h : ∀ i ≤ w.level, r i = r' i) : w.value x r = w.value x r' := by
  cases w with
  | zero | share i => rfl
  | rand m l | sum m l => simp only [value, h (m + 1) le_rfl]
  | diff m l | prod m l | dbl m l | twist m l =>
    simp only [value, h (m + 1) le_rfl,
      shareOf_congr (x := x) fun i (hi : i ≤ m) => h i (Nat.le_succ_of_le hi)]
  | out m l => exact congrFun (shareOf_congr (m := m) h) l

/-- A wire of stage `m + 1` depends on the Boolean share `m + 1`, and on one new share `B l` or on
the random values of the stage. -/
theorem value_step {x y : ℕ → V} {r r' : ℕ → ℕ → V} {m : ℕ} {w : Wire} (hv : w.Valid n)
    (hl : w.level = m + 1) (hx : x (m + 1) = y (m + 1))
    (hB : ¬ w.ReadsMask → shareOf y r' m w.idx - r' (m + 1) w.idx =
      shareOf x r m w.idx - r (m + 1) w.idx)
    (hM : w.ReadsMask → r' (m + 1) = r (m + 1)) : w.value y r' = w.value x r := by
  have key (l : ℕ) (hl' : l ≤ m + 1)
      (hB : ¬ m < l → shareOf y r' m l - r' (m + 1) l = shareOf x r m l - r (m + 1) l)
      (hM : m < l → r' (m + 1) = r (m + 1)) :
      masked (shareOf y r' m) (r' (m + 1)) m l = masked (shareOf x r m) (r (m + 1)) m l := by
    unfold masked
    by_cases h : l ≤ m
    · rw [ite_eq_left h, ite_eq_left h]
      exact hB (by omega)
    · rw [ite_eq_right h, ite_eq_right h, hM (by omega)]
  cases w with
  | zero => simp [level] at hl
  | share i =>
    obtain rfl : i = m + 1 := hl
    exact hx.symm
  | rand a l | sum a l =>
    obtain rfl : a = m := Nat.succ.inj hl
    simp only [value, hM trivial]
  | diff a l =>
    obtain rfl : a = m := Nat.succ.inj hl
    exact hB id
  | prod a l | dbl a l | twist a l =>
    obtain rfl : a = m := Nat.succ.inj hl
    simp only [value, key l hv.1 hB hM, hx]
  | out a l =>
    obtain rfl : a = m + 1 := hl
    simp only [value, shareOf, key l hv.1 (fun h => hB fun h' => h h') (fun h => hM h), hx]

/-! ### Inputs and random values of the gadget -/

/-- The Boolean shares as a function on the natural numbers. -/
def extX (x : Fin n → V) (i : ℕ) : V := if h : i < n then x ⟨i, h⟩ else 0

/-- The random values as a function on the natural numbers. The pair `(l, m)` is the random value
`l` of stage `m`. -/
def extR (r : Pair n → V) (m l : ℕ) : V :=
  if h : l < m ∧ m < n then r ⟨(⟨l, h.1.trans h.2⟩, ⟨m, h.2⟩), h.1⟩ else 0

/-- The bijection `e` does not change the random values after stage `m`. The new random values
up to stage `m` depend on the old random values up to stage `m`. -/
structure Causal (m : ℕ) (e : Equiv.Perm (Pair n → V)) : Prop where
  /-- The later random values do not change. -/
  fix : ∀ r i, m < i → extR (e r) i = extR r i
  /-- The new random values depend on the earlier random values only. -/
  mono : ∀ r r', (∀ i ≤ m, extR r i = extR r' i) → ∀ i ≤ m, extR (e r) i = extR (e r') i

theorem Causal.succ {m : ℕ} {e : Equiv.Perm (Pair n → V)} (h : Causal m e) : Causal (m + 1) e where
  fix r i hi := h.fix r i (by omega)
  mono r r' hr i hi := by
    rcases Nat.lt_or_ge m i with hlt | hle
    · rw [h.fix r i hlt, h.fix r' i hlt]
      exact hr i hi
    · exact h.mono r r' (fun i hi => hr i (by omega)) i hle

/-- Add `δ r l` to the random value `l` of stage `m`, where `δ` does not read stage `m`. -/
def shiftStage (m : ℕ) (δ : (Pair n → V) → ℕ → V)
    (hδ : ∀ r r', (∀ p : Pair n, p.1.2.val ≠ m → r p = r' p) → δ r = δ r') :
    Equiv.Perm (Pair n → V) where
  toFun r p := if p.1.2.val = m then r p + δ r p.1.1 else r p
  invFun r p := if p.1.2.val = m then r p - δ r p.1.1 else r p
  left_inv r := by
    have h := hδ (fun p => if p.1.2.val = m then r p + δ r p.1.1 else r p) r
      fun p hp => ite_eq_right hp
    funext p
    by_cases hp : p.1.2.val = m <;> simp [hp, h]
  right_inv r := by
    have h := hδ (fun p => if p.1.2.val = m then r p - δ r p.1.1 else r p) r
      fun p hp => ite_eq_right hp
    funext p
    by_cases hp : p.1.2.val = m <;> simp [hp, h]

section Shift

variable {m : ℕ} {δ : (Pair n → V) → ℕ → V}
  {hδ : ∀ r r', (∀ p : Pair n, p.1.2.val ≠ m → r p = r' p) → δ r = δ r'}

theorem extR_shift_of_ne (r : Pair n → V) {i : ℕ} (hi : i ≠ m) :
    extR (shiftStage m δ hδ r) i = extR r i := by
  funext l
  unfold extR
  split
  · exact ite_eq_right hi
  · rfl

theorem extR_shift_self (r : Pair n → V) {l : ℕ} (hl : l < m) (hm : m < n) :
    extR (shiftStage m δ hδ r) m l = extR r m l + δ r l := by
  simp [extR, hl, hm, shiftStage]

end Shift

/-! ### Non-interference -/

/-- The simulation of the probes up to stage `m`. -/
theorem simulate (m : ℕ) (P : Finset Wire) (hP : ∀ w ∈ P, w.Valid n ∧ w.level ≤ m) :
    ∃ S : Finset (Fin n), S.card ≤ P.card ∧ ∀ x y : Fin n → V, (∀ i ∈ S, x i = y i) →
      ∃ e : Equiv.Perm (Pair n → V), Causal m e ∧
        ∀ r, ∀ w ∈ P, w.value (extX y) (extR (e r)) = w.value (extX x) (extR r) := by
  classical
  induction m generalizing P with
  | zero =>
    have base (x y : Fin n → V) (h : extX x 0 = extX y 0) (w : Wire) (hw : w ∈ P)
        (r : Pair n → V) : w.value (extX y) (extR r) = w.value (extX x) (extR r) := by
      obtain ⟨hv, hl⟩ := hP w hw
      cases w with
      | zero => rfl
      | share i =>
        obtain rfl : i = 0 := Nat.le_zero.mp hl
        exact h.symm
      | out a l =>
        obtain rfl : a = 0 := Nat.le_zero.mp hl
        exact h.symm
      | rand a l | diff a l | sum a l | prod a l | dbl a l | twist a l =>
        exact absurd hl (Nat.not_succ_le_zero a)
    have refl : Causal 0 (Equiv.refl (Pair n → V)) := ⟨fun _ _ _ => rfl, fun _ _ h => h⟩
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, le_rfl, fun x y _ => ⟨Equiv.refl _, refl, by simp⟩⟩
    · by_cases hn : 0 < n
      · refine ⟨{⟨0, hn⟩}, by simpa using hne.card_pos, fun x y hxy =>
          ⟨Equiv.refl _, refl, fun r w hw => base x y ?_ w hw r⟩⟩
        simpa [extX, hn] using hxy ⟨0, hn⟩ (by simp)
      · refine ⟨∅, Nat.zero_le _, fun x y _ =>
          ⟨Equiv.refl _, refl, fun r w hw => base x y ?_ w hw r⟩⟩
        simp [extX, hn]
  | succ m ih =>
    let P₁ := P.filter fun w => w.level ≤ m
    let P₂ := P.filter fun w => ¬ w.level ≤ m
    have hcard : P₁.card + P₂.card = P.card := Finset.card_filter_add_card_filter_not _
    have h₁ : ∀ w ∈ P₁, w.Valid n ∧ w.level ≤ m := fun w hw =>
      ⟨(hP w (Finset.mem_filter.mp hw).1).1, (Finset.mem_filter.mp hw).2⟩
    have h₂ : ∀ w ∈ P₂, w.Valid n ∧ w.level = m + 1 := fun w hw => by
      obtain ⟨hw, hl⟩ := Finset.mem_filter.mp hw
      have := (hP w hw).2
      exact ⟨(hP w hw).1, by omega⟩
    have split : ∀ w ∈ P, w ∈ P₁ ∨ w ∈ P₂ := fun w hw => by
      by_cases h : w.level ≤ m
      · exact .inl (Finset.mem_filter.mpr ⟨hw, h⟩)
      · exact .inr (Finset.mem_filter.mpr ⟨hw, h⟩)
    rcases P₂.eq_empty_or_nonempty with hempty | ⟨w₂, hw₂⟩
    · -- There is no probe on the last stage.
      obtain ⟨S, hS, hs⟩ := ih P₁ h₁
      refine ⟨S, by omega, fun x y hxy => ?_⟩
      obtain ⟨e, he, hw⟩ := hs x y hxy
      refine ⟨e, he.succ, fun r w hwP => hw r w ((split w hwP).resolve_right ?_)⟩
      simp [hempty]
    have hpos : 0 < P₂.card := Finset.card_pos.mpr ⟨w₂, hw₂⟩
    have hmn : m + 1 < n := by
      obtain ⟨hv, hl⟩ := h₂ w₂ hw₂
      cases w₂ <;> simp only [Valid, level] at hv hl <;> omega
    have hidx : ∀ w ∈ P₂, ¬ w.ReadsMask → w.idx ≤ m := by
      intro w hw hr
      obtain ⟨hv, hl⟩ := h₂ w hw
      cases w <;> simp only [Valid, level, ReadsMask, idx] at hv hl hr ⊢ <;> omega
    have agree {x y : Fin n → V} {S : Finset (Fin n)}
        (h : ∀ i ∈ insert ⟨m + 1, hmn⟩ S, x i = y i) :
        extX x (m + 1) = extX y (m + 1) ∧ ∀ i ∈ S, x i = y i :=
      ⟨by simpa [extX, hmn] using h _ (Finset.mem_insert_self _ _),
        fun i hi => h i (Finset.mem_insert_of_mem hi)⟩
    by_cases hmask : ∃ w ∈ P₂, w.ReadsMask
    · -- A probe reads the random values: ask for the shares of the other probes.
      obtain ⟨w₀, hw₀, hr₀⟩ := hmask
      let F := P₂.filter fun w => ¬ w.ReadsMask
      let J := F.image fun w => Wire.out m w.idx
      have hF : F.card < P₂.card := Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨w₀, hw₀, fun h => h hr₀⟩)
      have hJ : J.card ≤ F.card := Finset.card_image_le
      obtain ⟨S, hS, hs⟩ := ih (P₁ ∪ J) (by
        intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · exact h₁ w hw
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨hv, hr⟩ := Finset.mem_filter.mp hv
          exact ⟨⟨hidx v hv hr, by omega⟩, le_rfl⟩)
      have hu := Finset.card_union_le P₁ J
      have hi := Finset.card_insert_le (⟨m + 1, hmn⟩ : Fin n) S
      refine ⟨insert ⟨m + 1, hmn⟩ S, by omega, fun x y hxy => ?_⟩
      obtain ⟨hx, hxy⟩ := agree hxy
      obtain ⟨e, he, hw⟩ := hs x y hxy
      refine ⟨e, he.succ, fun r w hwP => ?_⟩
      rcases split w hwP with h | h
      · exact hw r w (Finset.mem_union_left _ h)
      · have hfix := he.fix r (m + 1) (Nat.lt_succ_self m)
        refine value_step (h₂ w h).1 (h₂ w h).2 hx (fun hr => ?_) fun _ => hfix
        rw [hfix]
        exact congrArg (· - _) (hw r (.out m w.idx) (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h, hr⟩))))
    · -- Each probe reads one masked share: change the masks.
      obtain ⟨S, hS, hs⟩ := ih P₁ h₁
      have hi := Finset.card_insert_le (⟨m + 1, hmn⟩ : Fin n) S
      refine ⟨insert ⟨m + 1, hmn⟩ S, by omega, fun x y hxy => ?_⟩
      obtain ⟨hx, hxy⟩ := agree hxy
      obtain ⟨e, he, hw⟩ := hs x y hxy
      let δ := fun (r : Pair n → V) (l : ℕ) =>
        shareOf (extX y) (extR (e r)) m l - shareOf (extX x) (extR r) m l
      have hδ : ∀ r r', (∀ p : Pair n, p.1.2.val ≠ m + 1 → r p = r' p) → δ r = δ r' := by
        intro r r' h
        have hr : ∀ i ≤ m, extR r i = extR r' i := by
          intro i hi
          funext l
          unfold extR
          split
          · exact h _ (Nat.ne_of_lt (Nat.lt_succ_of_le hi))
          · rfl
        funext l
        simp only [δ, shareOf_congr (x := extX x) hr,
          shareOf_congr (x := extX y) (he.mono r r' hr)]
      let g := shiftStage (m + 1) δ hδ
      have hg : ∀ r, ∀ i ≤ m, extR (g r) i = extR r i := fun r i hi =>
        extR_shift_of_ne r (by omega)
      have hlast : ∀ r, ∀ l ≤ m, extR (g r) (m + 1) l = extR r (m + 1) l + δ r l :=
        fun r l hl => extR_shift_self r (by omega) hmn
      refine ⟨g.trans e, ⟨fun r i hi => ?_, fun r r' hr i hi => ?_⟩, fun r w hwP => ?_⟩
      · exact (he.fix (g r) i (by omega)).trans (extR_shift_of_ne r (by omega))
      · refine he.succ.mono (g r) (g r') (fun j hj => ?_) i hi
        rcases Nat.lt_or_ge m j with hlt | hle
        · obtain rfl : j = m + 1 := by omega
          have hd : δ r = δ r' := by
            funext l
            simp only [δ, shareOf_congr (x := extX x) fun i (hi : i ≤ m) => hr i (by omega),
              shareOf_congr (x := extX y) (he.mono r r' fun i hi => hr i (by omega))]
          funext l
          by_cases hl : l ≤ m
          · rw [hlast r l hl, hlast r' l hl, hr (m + 1) le_rfl, hd]
          · simp [extR, show ¬ l < m + 1 by omega]
        · rw [hg r j hle, hg r' j hle]
          exact hr j hj
      · change w.value (extX y) (extR (e (g r))) = _
        rcases split w hwP with h | h
        · exact (hw (g r) w h).trans
            (value_congr w fun i hi => hg r i (hi.trans (h₁ w h).2))
        · refine value_step (h₂ w h).1 (h₂ w h).2 hx (fun hr => ?_)
            fun hr => absurd ⟨w, h, hr⟩ hmask
          rw [shareOf_congr (x := extX y) (he.mono (g r) r (hg r)),
            he.fix (g r) (m + 1) (Nat.lt_succ_self m), hlast r _ (hidx w h hr)]
          simp only [δ]
          ring

/-- The semantic gadget of the conversion of one bit without the final refresh. -/
def sem (n : ℕ) (V : Type*) [CommRing V] :
    Gadget (Fin 1) (Fin 1) n n V (Pair n → V) {w : Wire // w.Valid n} where
  wire w x r := w.1.value (extX (x 0)) (extR r)
  out _ j := ⟨.out (n - 1) j, by
    have := j.isLt
    exact ⟨by omega, by omega⟩⟩

/-- Each random value is the value of a wire. -/
theorem exists_rand_wire (p : Pair n) :
    ∃ w : {w : Wire // w.Valid n}, ∀ x r, (sem n V).wire w x r = r p := by
  obtain ⟨⟨i, ⟨_ | m, hm⟩⟩, hp⟩ := p
  · exact absurd hp (Nat.not_lt_zero i.val)
  · exact ⟨⟨.rand m i, Nat.le_of_lt_succ hp, hm⟩, fun _ _ => dite_eq_left ⟨hp, hm⟩⟩

/-- The conversion without the final refresh is NI for each order. The Boolean shares are
arbitrary elements of a finite commutative ring. -/
theorem sem_isNI (n : ℕ) (V : Type*) [CommRing V] [Fintype V] [DecidableEq V] (t : ℕ) :
    IsNI (sem n V) t := by
  intro P _
  obtain ⟨S, hS, hs⟩ := simulate (V := V) n (P.map (Function.Embedding.subtype _)) (by
    intro w hw
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨w.2, level_le w.2⟩)
  rw [Finset.card_map] at hS
  refine ⟨fun _ => S, fun _ => hS, fun x y hxy => ?_⟩
  obtain ⟨e, _, he⟩ := hs (x 0) (y 0) (hxy 0)
  refine sameDist_of_equiv e fun r => ?_
  funext w
  exact he r w.1.1 (Finset.mem_map_of_mem _ w.2)

/-- Correctness: the arithmetic shares are a sharing of the XOR of the Boolean shares. -/
theorem sem_implements (n : ℕ) (V : Type*) [CommRing V] :
    Implements (sem n V) (bitEncoding n V) (addEncoding n V) (fun s => s) := by
  intro x r k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  cases n with
  | zero => simp [addEncoding, bitEncoding]
  | succ m =>
    have h := sum_shareOf (extX (x 0)) (extR r) m
    rw [xorOf_eq, ← Fin.sum_univ_eq_sum_range] at h
    refine Eq.trans h (congrArg (bitEncoding (m + 1) V).decode (funext fun j => ?_))
    simp [extX, j.isLt]

end B2ABit

end Masking
