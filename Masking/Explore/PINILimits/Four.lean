/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Gates
public import Masking.Explore.PINILimits.TwoBits
public import Masking.Explore.PINILimits.Uses
import Masking.Explore.PINILimits.Parallel
public import Masking.Security.MixedPINI.Conversions
import Mathlib.Tactic.FinCases

/-!
# Gate lower bounds for two-share PINI conversions

We track the functions of the two input shares and the random tape on all wires.
After two gates, either one share still occurs only in deterministic functions of
itself, or the two gates have one of two binary forms. The first case allows an
arbitrary deterministic transformation of that share, including a right shift.
In the second case we test correctness on tapes with all coordinates equal.
Only the last gate can shift. A positive shift cannot give a surjective output.
All remaining operations commute with taking the low two bits.

At width at least three a further gate is necessary. An output pair cannot
use just one final binary gate after separate processing of the shares.
This remains true when a surjective change of tape at each input separates
the earlier wires. It handles arbitrary shifts, including shifts of masked
intermediates. For a first mask followed by a binary gate on the other input,
take the first mask as a new random coordinate. The remaining case has two
parallel masks and uses the finite tests in `Parallel`.
-/

@[expose] public section

namespace Masking.PINILimits

open Cslib.Circuits TwoBits

variable {k m n g : ℕ}

private abbrev Val (k m : ℕ) := BitVec k → BitVec k → (Fin m → BitVec k) → BitVec k

private theorem join_comm (d : Bool) (x y : BitVec k) : join d x y = join d y x := by
  cases d <;> simp [join, add_comm, BitVec.xor_comm]

private theorem join_cancel (d : Bool) (x y z : BitVec k) (h : join d x y = join d x z) :
    y = z := by
  cases d
  · exact add_left_cancel h
  · exact (BitVec.xor_right_inj x).mp h

private theorem join_low (hk : 2 ≤ k) (d : Bool) (x y : BitVec k) :
    (join d x y).setWidth 2 = join d (x.setWidth 2) (y.setWidth 2) := by
  cases d <;> simp [join, BitVec.setWidth_add _ _ hk]

private theorem lift_low (hk : 2 ≤ k) (x : BitVec 2) : (x.setWidth k).setWidth 2 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ hk, BitVec.setWidth_eq]

private def Fixed (f : Val k m) : Prop := ∀ a b r, f a b r = f a 0 r

private def Single (f : Val k m) : Prop := Fixed f ∨ Fixed (flip f)

private def Det (f : Val k m) : Prop := ∀ a b r, f a b r = f a b 0

private def Moves (f : Val k m) : Prop := ∀ a b r b', ∃ r', f a b' r' = f a b r

private def Safe (f : Val k m) : Prop := Moves f ∨ Moves (flip f)

private theorem Safe.flipArgs {f : Val k m} (h : Safe f) : Safe (flip f) := Or.symm h

private theorem Safe.single {f : Val k m} (h : Safe f) (hd : Det f) : Single f := by
  have fixed {u : Val k m} (hm : Moves u) (he : Det u) : Fixed u := by
    intro a b r
    obtain ⟨s, hs⟩ := hm a b r 0
    exact hs.symm.trans ((he _ _ _).trans (he a 0 r).symm)
  exact h.imp (fun hm => fixed hm hd) (fun hm => fixed hm (fun a b => hd b a))

private structure Pair (d : Bool) (f v : Val k m) : Prop where
  correct : ∀ a b r, join d (f a b r) (v a b r) = join (!d) a b
  fst : Safe f
  snd : Safe v

variable {d : Bool} {f v : BitVec k → BitVec k → (Fin m → BitVec k) → BitVec k}

private theorem Pair.symm (h : Pair d f v) : Pair d v f :=
  ⟨fun a b r => (join_comm _ _ _).trans (h.correct a b r), h.snd, h.fst⟩

private theorem Pair.flipArgs (h : Pair d f v) : Pair d (flip f) (flip v) :=
  ⟨fun a b r => (h.correct b a r).trans (join_comm _ _ _), h.fst.flipArgs, h.snd.flipArgs⟩

private theorem Pair.range (h : Pair d f v) (z : BitVec k) : ∃ a b r, v a b r = z := by
  let s := join d (f 0 0 0) z
  obtain ⟨a, b, r, he, hs⟩ : ∃ a b r, f a b r = f 0 0 0 ∧ join (!d) a b = s := by
    rcases h.fst with h₁ | h₁
    · obtain ⟨r, hr⟩ := h₁ 0 0 0 s
      exact ⟨0, s, r, hr, by cases d <;> simp [join]⟩
    · obtain ⟨r, hr⟩ := h₁ 0 0 0 s
      exact ⟨s, 0, r, hr, by cases d <;> simp [join]⟩
  refine ⟨a, b, r, join_cancel d (f a b r) _ _ ?_⟩
  rw [h.correct, hs, he]

private theorem Pair.distinct (hk : 2 ≤ k) (h : Pair d f f) : False := by
  have e := congrArg (BitVec.setWidth 2) (h.correct 0 1 0)
  have h₀ : (0 : BitVec k).setWidth 2 = 0 := BitVec.setWidth_ofNat_of_le hk 0
  have h₁ : (1 : BitVec k).setWidth 2 = 1 := BitVec.setWidth_ofNat_of_le hk 1
  rw [join_low hk, join_low hk, h₀, h₁] at e
  have bad : ∀ x : BitVec 2, join d x x ≠ join (!d) 0 1 := by cases d <;> decide
  exact bad _ e

private theorem Single.rect (h : Single f) (d : Bool) :
    join d (f 0 0 0) (f 1 1 0) = join d (f 1 0 0) (f 0 1 0) := by
  rcases h with h | h
  · rw [h 1 1, h 0 1, join_comm]
  · unfold Fixed flip at h
    rw [h 1 1, h 0 1]

private theorem Pair.separate (hk : 2 ≤ k) (h : Pair d f v) (hf : Single f)
    (hv : Single v) : False := by
  have shuffle (x y z w : BitVec k) :
      join d (join d x y) (join d z w) = join d (join d x z) (join d y w) := by
    cases d <;> simp only [join, Bool.false_eq_true, ↓reduceIte] <;> ac_rfl
  have e : join d (join (!d) (0 : BitVec k) 0) (join (!d) 1 1) =
      join d (join (!d) 1 0) (join (!d) 0 1) := by
    rw [← h.correct 0 0 0, ← h.correct 1 1 0, ← h.correct 1 0 0, ← h.correct 0 1 0,
      shuffle, hf.rect d, hv.rect d, shuffle (f 1 0 0)]
  have el := congrArg (BitVec.setWidth 2) e
  have h₀ : (0 : BitVec k).setWidth 2 = 0 := BitVec.setWidth_ofNat_of_le hk 0
  have h₁ : (1 : BitVec k).setWidth 2 = 1 := BitVec.setWidth_ofNat_of_le hk 1
  simp only [join_low hk, h₀, h₁] at el
  cases d <;> revert el <;> decide

private theorem Pair.random (hk : 2 ≤ k) (h : Pair d f v) (he : Det f) : False := by
  have hd : Det v := by
    intro a b r
    apply join_cancel d (f a b r)
    rw [h.correct, he, h.correct]
  exact h.separate hk (h.fst.single he) (h.snd.single hd)

/-! ## Gate functions -/

private def rev (o : Bin) : Bin := if o = 4 then 5 else if o = 5 then 4 else o

private theorem run_rev (o : Bin) (x y : BitVec k) : run o x y = run (rev o) y x := by
  fin_cases o <;> simp [rev, run, BitVec.xor_comm, BitVec.and_comm, BitVec.or_comm, add_comm]

private theorem run_low (hk : 2 ≤ k) (o : Bin) (x y : BitVec k) :
    (run o x y).setWidth 2 = run o (x.setWidth 2) (y.setWidth 2) := by
  have sub (a b : BitVec k) : (a - b).setWidth 2 = a.setWidth 2 - b.setWidth 2 := by
    rw [eq_sub_iff_add_eq, ← BitVec.setWidth_add _ _ hk, sub_add_cancel]
  fin_cases o <;> simp [run, sub, BitVec.setWidth_add _ _ hk]

private def combine (o : Bin) (x y : Val k m) : Val k m :=
  fun a b r => run o (x a b r) (y a b r)

private theorem combine_rev (o : Bin) (x y : Val k m) :
    combine o x y = combine (rev o) y x := by
  funext a b r
  exact run_rev o _ _

private def Raw (f : Val k m) : Prop :=
  f = (fun a _ _ => a) ∨ f = (fun _ b _ => b) ∨ ∃ i, f = fun _ _ r => r i

private def Extend (P : Val k m → Prop) (u f : Val k m) : Prop := P f ∨ f = u

private inductive Step (P : Val k m → Prop) : Val k m → Prop
  | copy {x} (hx : P x) : Step P x
  | const (v : BitVec k) : Step P (fun _ _ _ => v)
  | neg {x} (hx : P x) : Step P (fun a b r => -x a b r)
  | inv {x} (hx : P x) : Step P (fun a b r => ~~~(x a b r))
  | shl (j : ℕ) {x} (hx : P x) : Step P (fun a b r => x a b r <<< j)
  | shr (j : ℕ) {x} (hx : P x) : Step P (fun a b r => x a b r >>> j)
  | binary (o : Bin) {x y} (hx : P x) (hy : P y) : Step P (combine o x y)

private theorem Step.map {P Q : Val k m → Prop} (h : Step P f)
    (hi : ∀ x, P x → Q x) : Step Q f := by
  cases h with
  | copy hx => exact .copy (hi _ hx)
  | const c => exact .const c
  | neg hx => exact .neg (hi _ hx)
  | inv hx => exact .inv (hi _ hx)
  | shl j hx => exact .shl j (hi _ hx)
  | shr j hx => exact .shr j (hi _ hx)
  | binary o hx hy => exact .binary o (hi _ hx) (hi _ hy)

private theorem Step.flipArgs {P Q : Val k m → Prop} (h : Step P f)
    (hi : ∀ x, P x → Q (flip x)) : Step Q (flip f) := by
  cases h with
  | copy hx => exact .copy (hi _ hx)
  | const c => exact .const c
  | neg hx => exact .neg (hi _ hx)
  | inv hx => exact .inv (hi _ hx)
  | shl j hx => exact .shl j (hi _ hx)
  | shr j hx => exact .shr j (hi _ hx)
  | binary o hx hy => exact .binary o (hi _ hx) (hi _ hy)

private theorem Step.casesOp {P : Val k m → Prop} {C : Val k m → Prop} (h : Step P f)
    (hc : ∀ z, C (fun _ _ _ => z))
    (hu : ∀ x, P x → ∀ u : BitVec k → BitVec k, C (fun a b r => u (x a b r)))
    (hb : ∀ o x y, P x → P y → C (combine o x y)) : C f := by
  cases h with
  | copy hx => exact hu _ hx id
  | const c => exact hc c
  | neg hx => exact hu _ hx (-·)
  | inv hx => exact hu _ hx (~~~·)
  | shl j hx => exact hu _ hx (· <<< j)
  | shr j hx => exact hu _ hx (· >>> j)
  | binary o hx hy => exact hb o _ _ hx hy

/-! ## One share occurs only in deterministic functions of itself -/

private def Plain (x : Val k m) : Prop := Fixed x ∨ (Fixed (flip x) ∧ Det x)

private abbrev Fits (d : Bool) (o : Bin) (y z a x w : BitVec 2) : Prop :=
  join d (run o x y) w = join (!d) a 0 ∧
  join d (run o x z) w = join (!d) a 1 ∧
  ∀ b, ∃ t, join d (run o x t) w = join (!d) a b

-- The two values y and z are the low bits of the deterministic argument at 0 and 1.
-- Either a first share or an output value cannot occur.
private theorem obstruction (d : Bool) (o : Bin) : ∀ y z : BitVec 2,
    (∃ a, ∀ x w, ¬ Fits d o y z a x w) ∨ (∃ w, ∀ a x, ¬ Fits d o y z a x w) := by
  cases d <;> fin_cases o <;> decide +kernel

private theorem no_plain_binary (hk : 2 ≤ k) (o : Bin) {x y : Val k m}
    (hx : Fixed x) (hy : Fixed (flip y)) (hd : Det y) (hv : Fixed v)
    (h : Pair d (combine o x y) v) : False := by
  let Y (b : BitVec 2) := (y 0 (b.setWidth k) 0).setWidth 2
  have test (a : BitVec k) (r : Fin m → BitVec k) (b : BitVec 2) :
      join d (run o ((x a 0 r).setWidth 2) (Y b)) ((v a 0 r).setWidth 2) =
        join (!d) (a.setWidth 2) b := by
    have e := congrArg (BitVec.setWidth 2) (h.correct a (b.setWidth k) r)
    have he : y a (b.setWidth k) r = y 0 (b.setWidth k) 0 :=
      (hy (b.setWidth k) a r).trans (hd _ _ _)
    simpa only [combine, join_low hk, run_low hk, hx a (b.setWidth k), hv a (b.setWidth k),
      he, lift_low hk] using e
  have fits (a : BitVec k) (r : Fin m → BitVec k) :
      Fits d o (Y 0) (Y 1) (a.setWidth 2) ((x a 0 r).setWidth 2) ((v a 0 r).setWidth 2) :=
    ⟨test a r 0, test a r 1, fun b => ⟨Y b, test a r b⟩⟩
  rcases obstruction d o (Y 0) (Y 1) with ⟨a, ha⟩ | ⟨w, hw⟩
  · have e := fits (a.setWidth k) 0
    rw [lift_low hk] at e
    exact ha _ _ e
  · obtain ⟨a, b, r, e⟩ := h.range (w.setWidth k)
    rw [hv] at e
    have t := fits a r
    rw [e, lift_low hk] at t
    exact hw _ _ t

private theorem no_plain (hk : 2 ≤ k) (hf : Step Plain f) (hv : Plain v) (h : Pair d f v) :
    False := by
  rcases hv with hv | hv
  · revert h
    refine hf.casesOp (C := fun u => Pair d u v → False) ?_ ?_ ?_
    · exact fun _ h => h.random hk (fun _ _ _ => rfl)
    · intro x hx u h
      apply h.separate hk _ (.inl hv)
      rcases hx with hx | hx
      · exact .inl fun a b r => congrArg u (hx a b r)
      · exact .inr fun a b r => congrArg u (hx.1 a b r)
    · intro o x y hx hy h
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact h.separate hk (.inl fun a b r => congrArg₂ (run o) (hx a b r) (hy a b r)) (.inl hv)
      · exact no_plain_binary hk o hx hy.1 hy.2 hv h
      · rw [combine_rev] at h
        exact no_plain_binary hk _ hy hx.1 hx.2 hv h
      · exact h.random hk (fun a b r => congrArg₂ (run o) (hx.2 a b r) (hy.2 a b r))
  · exact h.symm.random hk hv.2

/-! ## Two binary gates before the last gate -/

private def Sample (p q : Bin) (chain : Bool) (i : Fin 5) (f : Val k m) : Prop :=
  ∀ a b r : BitVec 2,
    (f (a.setWidth k) (b.setWidth k) (fun _ => r.setWidth k)).setWidth 2 =
      pick p q chain i a b r

private def Prior (p q : Bin) (chain : Bool) (f : Val k m) : Prop :=
  ∃ i, Sample p q chain i f ∧ (3 ≤ i.val → Det f)

private theorem Raw.prior (hk : 2 ≤ k) (p q : Bin) (chain : Bool) (h : Raw f) :
    Prior p q chain f := by
  rcases h with rfl | rfl | ⟨i, rfl⟩
  · exact ⟨3, fun a _ _ => lift_low hk a, fun _ _ _ _ => rfl⟩
  · exact ⟨4, fun _ b _ => lift_low hk b, fun _ _ _ _ => rfl⟩
  · exact ⟨0, fun _ _ r => lift_low hk r, fun ht => False.elim ((by decide : ¬ 3 ≤ (0 : Fin 5).val) ht)⟩

private def Mask (p : Bin) (i : Fin m) : Val k m := fun a _ r => run p a (r i)

private theorem mask_prior (hk : 2 ≤ k) (p q : Bin) (chain : Bool) (i : Fin m) :
    Prior (k := k) p q chain (Mask p i) := by
  refine ⟨1, ?_, fun ht => False.elim ((by decide : ¬ 3 ≤ (1 : Fin 5).val) ht)⟩
  intro a b r
  exact (run_low hk p _ _).trans (congrArg₂ (run p) (lift_low hk a) (lift_low hk r))

private theorem no_prior (hk : 2 ≤ k) (p q : Bin) (chain : Bool)
    (hc : chain = true → p ≠ 1 ∧ p ≠ 2)
    (hf : Step (Prior p q chain) f) (hv : Prior p q chain v) (h : Pair d f v) : False := by
  obtain ⟨z, hz, hd⟩ := hv
  have hlt : z.val < 3 := lt_of_not_ge (fun he => h.symm.random hk (hd he))
  have last (u : Val k m) (hu : Pair d u v) (i j : Fin 5) (l : Fin 8)
      (he : ∀ a b r : BitVec 2,
        (u (a.setWidth k) (b.setWidth k) (fun _ => r.setWidth k)).setWidth 2 =
          lastOp l (pick p q chain i a b r) (pick p q chain j a b r)) : False := by
    apply diagonal d chain p hc q i j l ⟨z.val, hlt⟩
    intro a b r
    have e := congrArg (BitVec.setWidth 2)
      (hu.correct (a.setWidth k) (b.setWidth k) (fun _ => r.setWidth k))
    rw [join_low hk, join_low hk, lift_low hk, lift_low hk, he, hz] at e
    exact e
  have copy (x : Val k m) (hx : Prior p q chain x) (he : Pair d x v) : False := by
    obtain ⟨i, hi, _⟩ := hx
    apply last x he i i 1
    intro a b r
    change _ = _ &&& _
    rw [hi, BitVec.and_self]
  cases hf with
  | copy hx => exact copy _ hx h
  | const => exact h.random hk (fun _ _ _ => rfl)
  | @neg x hx =>
    obtain ⟨i, hi, _⟩ := hx
    apply last _ h i i 6
    intro a b r
    exact (BitVec.setWidth_neg_of_le hk).trans (congrArg Neg.neg (hi a b r))
  | @inv x hx =>
    obtain ⟨i, hi, _⟩ := hx
    apply last _ h i i 7
    intro a b r
    rw [BitVec.setWidth_not hk, hi]
    rfl
  | @shl j x hx =>
    cases j with
    | zero => exact copy x hx (by simpa using h)
    | succ j =>
      obtain ⟨a,b,r,e⟩ := h.symm.range (BitVec.allOnes k)
      have he := congrArg (fun t => t.getLsbD 0) e
      simp [show 0 < k by omega] at he
  | @shr j x hx =>
    cases j with
    | zero => exact copy x hx (by simpa using h)
    | succ j =>
      obtain ⟨a,b,r,e⟩ := h.symm.range (BitVec.allOnes k)
      have he := congrArg (fun t => t.getLsbD (k - 1)) e
      simp [show k - 1 < k by omega, BitVec.getLsbD_of_ge _ _
        (show k ≤ (j + 1) + (k - 1) by omega)] at he
  | @binary o x y hx hy =>
    obtain ⟨i, hi, _⟩ := hx
    obtain ⟨j, hj, _⟩ := hy
    apply last _ h i j ⟨o.val, by omega⟩
    intro a b r
    simp only [lastOp, dite_eq_left o.isLt]
    exact (run_low hk o _ _).trans (congrArg₂ (run o) (hi a b r) (hj a b r))

/-! ## The first two gates -/

private def Simple (x : Val k m) : Prop :=
  (Det x ∧ Single x) ∨ (Fixed x ∧ Fixed (flip x))

private theorem Simple.plain (h : Simple f) : Plain f := by
  rcases h with ⟨hd, hl | hr⟩ | h
  · exact .inl hl
  · exact .inr ⟨hr, hd⟩
  · exact .inl h.1

private theorem Simple.flipArgs (h : Simple f) : Simple (flip f) := by
  rcases h with h | h
  · exact .inl ⟨fun a b => h.1 b a, Or.symm h.2⟩
  · exact .inr ⟨h.2, h.1⟩

private theorem Simple.single (h : Simple f) : Single f :=
  h.elim And.right fun e => .inl e.1

private theorem Raw.simple (h : Raw f) : Simple f := by
  rcases h with rfl | rfl | ⟨i, rfl⟩
  · exact .inl ⟨fun _ _ _ => rfl, .inl fun _ _ _ => rfl⟩
  · exact .inl ⟨fun _ _ _ => rfl, .inr fun _ _ _ => rfl⟩
  · exact .inr ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem Raw.flipArgs (h : Raw f) : Raw (flip f) := by
  rcases h with rfl | rfl | ⟨i, rfl⟩
  · exact .inr (.inl rfl)
  · exact .inl rfl
  · exact .inr (.inr ⟨i, rfl⟩)

private theorem Single.unary (h : Single f) (u : BitVec k → BitVec k) :
    Single fun a b r => u (f a b r) :=
  h.imp (fun e a b r => congrArg u (e a b r)) (fun e a b r => congrArg u (e a b r))

private theorem simple_step (h : Step Simple f) (hs : Safe f) : Single f := by
  revert hs
  refine h.casesOp (C := fun x => Safe x → Single x) ?_ ?_ ?_
  · exact fun _ _ => .inl fun _ _ _ => rfl
  · exact fun _ hx u _ => hx.single.unary u
  · intro o x y hx hy hs
    have mix (p : Bin) {u w : Val k m} (hu : Fixed u ∧ Fixed (flip u)) (hw : Single w) :
        Single (combine p u w) :=
      hw.imp (fun he a b r => congrArg₂ (run p) (hu.1 a b r) (he a b r))
        (fun he a b r => congrArg₂ (run p) (hu.2 a b r) (he a b r))
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · exact hs.single fun a b r => congrArg₂ (run o) (hx.1 a b r) (hy.1 a b r)
      · rw [combine_rev]
        exact mix _ hy hx.2
    · exact mix _ hx hy.single

private def First (f : Val k m) : Prop :=
  Simple f ∨ (∃ p i, f = Mask p i) ∨ ∃ p i, flip f = Mask p i

private theorem first_step (h : Step Raw f) (hs : Safe f) : First f := by
  have det {x : Val k m} (hd : Det x) (hs : Safe x) : First x :=
    .inl (.inl ⟨hd, hs.single hd⟩)
  revert hs
  refine h.casesOp (C := fun x => Safe x → First x) ?_ ?_ ?_
  · exact fun _ => det fun _ _ _ => rfl
  · rintro x (rfl | rfl | ⟨i,rfl⟩) u
    · exact det fun _ _ _ => rfl
    · exact det fun _ _ _ => rfl
    · exact fun _ => .inl (.inr ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
  · rintro o x y (rfl | rfl | ⟨i,rfl⟩) (rfl | rfl | ⟨j,rfl⟩)
    · exact det fun _ _ _ => rfl
    · exact det fun _ _ _ => rfl
    · exact fun _ => .inr (.inl ⟨o,j,rfl⟩)
    · exact det fun _ _ _ => rfl
    · exact det fun _ _ _ => rfl
    · exact fun _ => .inr (.inr ⟨o,j,rfl⟩)
    · rw [combine_rev]
      exact fun _ => .inr (.inl ⟨rev o,i,rfl⟩)
    · rw [combine_rev]
      exact fun _ => .inr (.inr ⟨rev o,i,rfl⟩)
    · exact fun _ => .inl (.inr ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)

private def Second (p : Bin) (f : Val k m) : Prop :=
  Plain f ∨ ∃ q chain, (chain = true → p ≠ 1 ∧ p ≠ 2) ∧ Prior p q chain f

private theorem safe_chain (hk : 2 ≤ k) (p o : Bin) (i : Fin m)
    (hs : Safe (combine o (Mask (k := k) p i) (fun _ b _ => b))) : p ≠ 1 ∧ p ≠ 2 := by
  have check : ∀ p o : Bin,
      ((∀ a b r b' : BitVec 2, ∃ s, run o (run p a s) b' = run o (run p a r) b) ∨
       (∀ a b r a' : BitVec 2, ∃ s, run o (run p a' s) b = run o (run p a r) b)) →
      p ≠ 1 ∧ p ≠ 2 := by decide +kernel
  apply check p o
  rcases hs with h | h
  · left
    intro a b r b'
    obtain ⟨s,he⟩ := h (a.setWidth k) (b.setWidth k) (fun _ => r.setWidth k) (b'.setWidth k)
    exact ⟨(s i).setWidth 2, by
      simpa only [combine, Mask, run_low hk, lift_low hk] using congrArg (BitVec.setWidth 2) he⟩
  · right
    intro a b r a'
    obtain ⟨s,he⟩ := h (b.setWidth k) (a.setWidth k) (fun _ => r.setWidth k) (a'.setWidth k)
    exact ⟨(s i).setWidth 2, by
      simpa only [flip, combine, Mask, run_low hk, lift_low hk] using congrArg (BitVec.setWidth 2) he⟩

private theorem second_right (hk : 2 ≤ k) (p : Bin) (i : Fin m) (o : Bin)
    (x : Val k m) (hx : Extend Raw (Mask p i) x)
    (hs : Safe (combine o x (fun _ b _ => b))) :
    Second p (combine o x (fun _ b _ => b)) := by
  rcases hx with (rfl | rfl | ⟨j, rfl⟩) | rfl
  · exact .inl (Simple.plain (.inl ⟨fun _ _ _ => rfl, hs.single (fun _ _ _ => rfl)⟩))
  · exact .inl (.inr ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
  · refine .inr ⟨o, false, by simp, 2, ?_, fun ht => False.elim ((by decide : ¬ 3 ≤ (2 : Fin 5).val) ht)⟩
    intro a b r
    exact (run_low hk o _ _).trans (congrArg₂ (run o) (lift_low hk r) (lift_low hk b))
  · refine .inr ⟨o, true, fun _ => safe_chain hk p o i hs, 2, ?_,
      fun ht => False.elim ((by decide : ¬ 3 ≤ (2 : Fin 5).val) ht)⟩
    intro a b r
    exact (run_low hk o _ _).trans (congrArg₂ (run o)
      ((run_low hk p _ _).trans (congrArg₂ (run p) (lift_low hk a) (lift_low hk r)))
      (lift_low hk b))

private theorem second_step (hk : 2 ≤ k) (p : Bin) (i : Fin m)
    (h : Step (Extend Raw (Mask p i)) f) (hs : Safe f) : Second p f := by
  have old (x : Val k m) (hx : Extend Raw (Mask p i) x) :
      Fixed x ∨ x = (fun _ b _ => b) := by
    rcases hx with (rfl | rfl | ⟨j,rfl⟩) | rfl
    · exact .inl fun _ _ _ => rfl
    · exact .inr rfl
    · exact .inl fun _ _ _ => rfl
    · exact .inl fun _ _ _ => rfl
  revert hs
  refine h.casesOp (C := fun x => Safe x → Second p x) ?_ ?_ ?_
  · exact fun _ _ => .inl (.inl fun _ _ _ => rfl)
  · intro x hx u _
    rcases old _ hx with h | rfl
    · exact .inl (.inl fun a b r => congrArg u (h a b r))
    · exact .inl (.inr ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
  · intro o x y hx hy
    rcases old _ hx with ex | rfl
    · rcases old _ hy with ey | rfl
      · exact fun _ => .inl (.inl fun a b r => congrArg₂ (run o) (ex a b r) (ey a b r))
      · exact second_right hk p i o x hx
    · rw [combine_rev]
      exact second_right hk p i _ y hy

private def Blocked (d : Bool) (P : Val k m → Prop) : Prop :=
  ∀ ⦃u w⦄, Step P u → P w → Pair d u w → False

private theorem Blocked.mono {P Q : Val k m → Prop} (h : Blocked d Q)
    (hp : ∀ u, P u → Q u) : Blocked d P :=
  fun ⦃_ _⦄ hu hw he => h (hu.map hp) (hp _ hw) he

private theorem Blocked.flipArgs {P Q : Val k m → Prop} (h : Blocked d Q)
    (hp : ∀ u, P u → Q (flip u)) : Blocked d P :=
  fun ⦃_ _⦄ hu hw he => h (hu.flipArgs hp) (hp _ hw) he.flipArgs

private theorem blocked_mask (hk : 2 ≤ k) (d : Bool) (p : Bin) (i : Fin m)
    (h : Step (Extend Raw (Mask p i)) f) (hs : Safe f) :
    Blocked d (Extend (Extend Raw (Mask p i)) f) := by
  rcases second_step hk p i h hs with ha | ⟨q,t,hc,ha⟩
  · apply Blocked.mono (Q := Plain) (fun ⦃_ _⦄ => no_plain hk)
    rintro u ((h | rfl) | rfl)
    · exact h.simple.plain
    · exact .inl fun _ _ _ => rfl
    · exact ha
  · apply Blocked.mono (Q := Prior p q t) (fun ⦃_ _⦄ => no_prior hk p q t hc)
    rintro u ((h | rfl) | rfl)
    · exact h.prior hk p q t
    · exact mask_prior hk p q t i
    · exact ha

private theorem blocked (hk : 2 ≤ k) (d : Bool) (hf : Step Raw f) (sf : Safe f)
    (hv : Step (Extend Raw f) v) (sv : Safe v) :
    Blocked d (Extend (Extend Raw f) v) := by
  rcases first_step hf sf with hs | ⟨p,i,rfl⟩ | ⟨p,i,he⟩
  · have hp (x : Val k m) (hx : Extend Raw f x) : Simple x :=
      hx.elim Raw.simple (fun e => e.symm ▸ hs)
    rcases simple_step (hv.map hp) sv with hl | hr
    · apply Blocked.mono (Q := Plain) (fun ⦃_ _⦄ => no_plain hk)
      rintro x (h | rfl)
      · exact (hp _ h).plain
      · exact .inl hl
    · apply Blocked.flipArgs (Q := Plain) (fun ⦃_ _⦄ => no_plain hk)
      rintro x (h | rfl)
      · exact (hp _ h).flipArgs.plain
      · exact .inl hr
  · exact blocked_mask hk d p i hv sv
  · have hp (x : Val k m) (hx : Extend Raw f x) : Extend Raw (Mask p i) (flip x) :=
      hx.imp Raw.flipArgs (fun e => (congrArg flip e).trans he)
    apply Blocked.flipArgs (blocked_mask hk d p i (hv.flipArgs hp) sv.flipArgs)
    exact fun x hx => hx.imp (hp x) (congrArg flip)

/-! ## Programs with at most three gates -/

private inductive Pool (k m : ℕ) : ℕ → (Val k m → Prop) → Prop
  | empty : Pool k m 0 Raw
  | add {g P x} (prev : Pool k m g P) (step : Step P x) (safe : Safe x) :
      Pool k m (g + 1) (Extend P x)

private theorem Pool.first {P} (h : Pool k m g P) : P (fun a _ _ => a) := by
  induction h with
  | empty => exact .inl rfl
  | add _ _ _ ih => exact .inl ih

private theorem Pool.pad {P} (h : Pool k m g P) {t : ℕ} (ht : g ≤ t) :
    ∃ Q, Pool k m t Q ∧ ∀ x, P x → Q x := by
  induction ht with
  | refl => exact ⟨P, h, fun _ hx => hx⟩
  | step _ ih =>
    obtain ⟨Q,hq,hi⟩ := ih
    exact ⟨_, hq.add (.copy hq.first) (.inl fun _ _ r _ => ⟨r, rfl⟩),
      fun x hx => .inl (hi x hx)⟩

private theorem Pool.exclude (hk : 2 ≤ k) {P} (hp : Pool k m 3 P) (hf : P f) (hv : P v)
    (he : Pair d f v) : False := by
  cases hp with
  | add h₂ h₃ _ =>
    cases h₂ with
    | add h₁ hy sy =>
      cases h₁ with
      | add h₀ hx sx =>
        cases h₀
        have ex := blocked hk d hx sx hy sy
        rcases hf with hf | rfl <;> rcases hv with hv | rfl
        · exact ex (.copy hf) hv he
        · exact ex h₃ hf he.symm
        · exact ex h₃ hv he
        · exact he.distinct hk

private def traceFn (p : Program (wordSignature k) n g) (z : Fin n → Val k m)
    (w : Wire n g) : Val k m :=
  fun a b r => p.trace (wordInterp k) (fun j => z j a b r) w

private theorem gate_step {P : Val k m → Prop} (o : WordOp k)
    (args : Fin ((wordSignature k).Arity o) → Val k m) (h : ∀ i, P (args i)) :
    Step P (fun a b r => wordInterp k o (fun i => args i a b r)) := by
  cases o with
  | const v => exact .const v
  | not => exact .inv (h 0)
  | neg => exact .neg (h 0)
  | shl j => exact .shl j (h 0)
  | shr j => exact .shr j (h 0)
  | xor => exact .binary 0 (h 0) (h 1)
  | and => exact .binary 1 (h 0) (h 1)
  | or => exact .binary 2 (h 0) (h 1)
  | add => exact .binary 3 (h 0) (h 1)
  | sub => exact .binary 4 (h 0) (h 1)

private theorem pool_of_trace (p : Program (wordSignature k) n g) (z : Fin n → Val k m)
    (hz : ∀ i, Raw (z i)) (hs : ∀ w, Safe (traceFn p z w)) :
    ∃ P, Pool k m g P ∧ ∀ w, P (traceFn p z w) := by
  induction p with
  | empty =>
    refine ⟨Raw, .empty, ?_⟩
    rintro (i | j)
    · exact hz i
    · exact j.elim0
  | @gate g p l ih =>
    have prior (w : Wire n g) : traceFn (p.gate l) z w.castSucc = traceFn p z w := by
      funext a b r
      exact Program.trace_gate_castSucc _ _ _ _ _
    obtain ⟨P, hp, hw⟩ := ih fun w => (prior w) ▸ hs w.castSucc
    have step : Step P (traceFn (p.gate l) z (.gate (Fin.last g))) := by
      have e : traceFn (p.gate l) z (.gate (Fin.last g)) =
          (fun a b r => wordInterp k l.op (fun i => traceFn p z (l.wires i) a b r)) := by
        funext a b r
        exact Program.eval_gate_last _ _ _ _
      rw [e]
      exact gate_step l.op (fun i => traceFn p z (l.wires i)) (fun i => hw _)
    refine ⟨_, hp.add step (hs _), fun w => ?_⟩
    induction w using Wire.lastCases with
    | castSucc w => exact .inl ((prior w).symm ▸ hw w)
    | last => exact .inr rfl

private def input (c : A2BCircuit k) (i : Fin c.inputCount) : Val k c.randCount :=
  fun a b r => c.inputVec (fun _ => ![a,b]) r i

private theorem raw_input (c : A2BCircuit k) (i : Fin c.inputCount) : Raw (input c i) := by
  unfold input MaskedCircuit.inputVec
  cases c.src i with
  | inl ij =>
    obtain ⟨_,j⟩ := ij
    fin_cases j
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | inr j => exact .inr (.inr ⟨j,rfl⟩)

private theorem safe_trace (c : A2BCircuit k) (h : IsPINI (c.toGadget (wordInterp k)) 1)
    (w : Wire c.inputCount c.size) : Safe (traceFn c.program (input c) w) := by
  obtain ⟨S, hc, hs⟩ := ((isPINI_one_iff_wire _).mp h).1 (some w)
  by_cases h₁ : (1 : Fin 2) ∈ S
  · right
    intro a b r b'
    obtain ⟨e, he⟩ := (hs (fun _ => ![b,a]) (fun _ => ![b',a]) (by
      intro _ j hj
      rw [Finset.card_le_one.mp hc _ hj _ h₁]
      rfl)).exists_equiv
    exact ⟨e r, he r⟩
  · left
    intro a b r b'
    obtain ⟨e, he⟩ := (hs (fun _ => ![a,b]) (fun _ => ![a,b']) (by
      intro _ j hj
      fin_cases j
      · rfl
      · exact (h₁ hj).elim)).exists_equiv
    exact ⟨e r, he r⟩

private theorem four_le (hk : 2 ≤ k) (d : Bool) (c : A2BCircuit k) (hw : c.WellFormed)
    (hc : ∀ x r, join d ((c.toGadget (wordInterp k)).output x r 0 0)
      ((c.toGadget (wordInterp k)).output x r 0 1) = join (!d) (x 0 0) (x 0 1))
    (h : IsPINI (c.toGadget (wordInterp k)) 1) : 4 ≤ c.size := by
  by_contra hn
  obtain ⟨w, ew⟩ := Option.isSome_iff_exists.mp (hw 0 0)
  obtain ⟨v, ev⟩ := Option.isSome_iff_exists.mp (hw 0 1)
  have hs := safe_trace c h
  obtain ⟨_, hp, hwires⟩ := pool_of_trace c.program (input c) (raw_input c) hs
  obtain ⟨_, hq, hi⟩ := hp.pad (show c.size ≤ 3 by omega)
  refine hq.exclude hk (hi _ (hwires w)) (hi _ (hwires v)) (d := d) ⟨?_, hs w, hs v⟩
  intro a b r
  have e := hc (fun _ => ![a,b]) r
  simp only [Gadget.output_apply, MaskedCircuit.toGadget_out, ew, ev] at e
  exact e

/-- At width at least two every two-share 1-PINI A2B circuit has at least four gates. -/
theorem four_le_size_of_isPINI_a2b (hk : 2 ≤ k) (c : A2BCircuit k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) 1) : 4 ≤ c.size :=
  four_le hk true c hw (A2BCircuit.out_xor_out hc) h

/-- At width at least two every two-share 1-PINI B2A circuit has at least four gates. -/
theorem four_le_size_of_isPINI_b2a (hk : 2 ≤ k) (c : A2BCircuit k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) 1) : 4 ≤ c.size := by
  refine four_le hk false c hw ?_ h
  intro x r
  have e := hc x r 0
  simp only [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two] at e
  exact e

/-- Four is the least number of gates of a two-share 1-PINI A2B circuit of width two. -/
theorem isLeast_size_isPINI_a2b_two :
    IsLeast {g : ℕ | ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2)) (xorEncoding 2 2)
        (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 2)) 1 ∧ c.size = g} 4 := by
  obtain ⟨c,hw,hc,h,he,_⟩ := exists_isPINI_a2b_two
  refine ⟨⟨c,hw,hc,h,he⟩, ?_⟩
  rintro _ ⟨u,hu,hI,hs,rfl⟩
  exact four_le_size_of_isPINI_a2b le_rfl u hu hI hs

/-- Four is the least number of gates of a two-share 1-PINI B2A circuit of width two. -/
theorem isLeast_size_isPINI_b2a_two :
    IsLeast {g : ℕ | ∃ c : A2BCircuit 2, c.WellFormed ∧
      Implements (c.toGadget (wordInterp 2)) (xorEncoding 2 2) (addEncoding 2 (BitVec 2))
        (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 2)) 1 ∧ c.size = g} 4 := by
  obtain ⟨c,hw,hc,h,he,_⟩ := exists_isPINI_b2a_two
  refine ⟨⟨c,hw,hc,h,he⟩, ?_⟩
  rintro _ ⟨u,hu,hI,hs,rfl⟩
  exact four_le_size_of_isPINI_b2a le_rfl u hu hI hs

/-! ## One binary gate after separate processing of the two shares -/

private theorem no_rows (hk : 3 ≤ k) {x y : Val k m} (o : Bin)
    (hx : Fixed x) (hy : Fixed (flip y)) (hv : Fixed v)
    (h : Pair d (combine o x y) v) : False := by
  obtain ⟨a,b,r,e⟩ := h.range 1
  let c := join (!d) a 1
  rw [hv] at e
  have one : (1 : BitVec k).setWidth 3 = 1 := BitVec.setWidth_ofNat_of_le hk 1
  apply ThreeBits.no_rows d o ((x a 0 r).setWidth 3)
    ((x c 0 r).setWidth 3) ((v c 0 r).setWidth 3)
  intro z
  obtain ⟨t, ht⟩ : ∃ t, join (!d) a t = z.setWidth k := by
    cases d
    · exact ⟨a ^^^ z.setWidth k, by simp [join, ← BitVec.xor_assoc]⟩
    · exact ⟨z.setWidth k - a, by simp [join]⟩
  have hc : join (!d) c t = join (!d) (z.setWidth k) 1 := by
    rw [← ht]
    unfold c
    cases d <;> simp only [join, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
      ac_rfl
  have row (u : BitVec k) : join d (run o (x u 0 r) (y 0 t r)) (v u 0 r) = join (!d) u t := by
    have h' := h.correct u t r
    simpa only [combine, hx u t, hv u t, show y u t r = y 0 t r from hy t u r] using h'
  have h₁ := row a
  have h₂ := row c
  rw [e, ht] at h₁
  rw [hc] at h₂
  refine ⟨(y 0 t r).setWidth 3, ?_, ?_⟩
  · simpa only [ThreeBits.run_low hk, ThreeBits.join_low hk, ThreeBits.lift_low hk, one]
      using congrArg (BitVec.setWidth 3) h₁
  · simpa only [ThreeBits.run_low hk, ThreeBits.join_low hk, ThreeBits.lift_low hk, one]
      using congrArg (BitVec.setWidth 3) h₂

private theorem single_last (hk : 3 ≤ k) {x y : Val k m} (o : Bin)
    (hx : Single x) (hy : Single y) (hv : Single v)
    (h : Pair d (combine o x y) v) : False := by
  have oneSide {x y v : Val k m} (p : Bin) (hx : Single x) (hy : Single y) (hv : Fixed v)
      (he : Pair d (combine p x y) v) : False := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact he.separate (by omega)
        (.inl fun a b r => congrArg₂ (run p) (hx a b r) (hy a b r)) (.inl hv)
    · exact no_rows hk p hx hy hv he
    · rw [combine_rev] at he
      exact no_rows hk _ hy hx hv he
    · exact he.separate (by omega)
        (.inr fun a b r => congrArg₂ (run p) (hx a b r) (hy a b r)) (.inl hv)
  rcases hv with hv | hv
  · exact oneSide o hx hy hv h
  · exact oneSide (x := flip x) (y := flip y) o hx.symm hy.symm hv h.flipArgs

private theorem blocked_single (hk : 3 ≤ k) (d : Bool) : Blocked (k := k) (m := m) d Single := by
  intro u w hu hw
  refine hu.casesOp (C := fun z => Pair d z w → False) ?_ ?_ ?_
  · exact fun _ h => h.random (by omega) (fun _ _ _ => rfl)
  · exact fun _ hx l h => h.separate (by omega) (hx.unary l) hw
  · exact fun o _ _ hx hy => single_last hk o hx hy hw

/-! ## Changes of the tape that preserve all supports -/

private abbrev Tape (k m : ℕ) := Fin m → BitVec k

private abbrev Change (k m n : ℕ) := BitVec k → BitVec k → Tape k n → Tape k m

private def pull (e : Change k m n) (x : Val k m) : Val k n :=
  fun a b r => x a b (e a b r)

private def Covers (e : Change k m n) : Prop := ∀ a b, Function.Surjective (e a b)

private theorem Safe.pull {e : Change k m n} (he : Covers e) (hf : Safe f) :
    Safe (pull e f) := by
  rcases hf with hf | hf
  · left
    intro a b r c
    obtain ⟨s,hs⟩ := hf a b (e a b r) c
    obtain ⟨t,ht⟩ := he a c s
    exact ⟨t, by simpa only [PINILimits.pull, ht] using hs⟩
  · right
    intro b a r c
    obtain ⟨s,hs⟩ := hf b a (e a b r) c
    obtain ⟨t,ht⟩ := he c b s
    exact ⟨t, by simpa only [flip, PINILimits.pull, ht] using hs⟩

private theorem Step.pull {P : Val k m → Prop} {Q : Val k n → Prop} (e : Change k m n)
    (h : Step P f) (hi : ∀ x, P x → Q (pull e x)) : Step Q (pull e f) := by
  cases h with
  | copy hx => exact .copy (hi _ hx)
  | const c => exact .const c
  | neg hx => exact .neg (hi _ hx)
  | inv hx => exact .inv (hi _ hx)
  | shl j hx => exact .shl j (hi _ hx)
  | shr j hx => exact .shr j (hi _ hx)
  | binary o hx hy => exact .binary o (hi _ hx) (hi _ hy)

private theorem Blocked.pull {P : Val k m → Prop} {Q : Val k n → Prop} (h : Blocked d Q)
    {e : Change k m n} (he : Covers e) (hi : ∀ x, P x → Q (pull e x)) : Blocked d P :=
  fun ⦃_ _⦄ hu hv hp => h (hu.pull e hi) (hi _ hv)
    ⟨fun a b r => hp.correct a b (e a b r), hp.fst.pull he, hp.snd.pull he⟩

private theorem blocked_change (hk : 3 ≤ k) (d : Bool) (hu : Fixed f) (hm : Moves (flip f))
    {P : Val k m → Prop} (hp : ∀ z, P z → Plain z) (o : Bin) (y : Val k m)
    (hy : Fixed (flip y)) (hd : Det y) :
    Blocked d (Extend P (combine o f y)) := by
  have change (a c : BitVec k) (r : Tape k m) :
      ∃ s, f a 0 s = f c 0 r ∧ (a = c → s = r) := by
    by_cases h : a = c
    · exact ⟨r, h ▸ rfl, fun _ => rfl⟩
    obtain ⟨s,hs⟩ := hm 0 c r a
    exact ⟨s, hs, fun e => (h e).elim⟩
  choose g hg using change
  let e : Change k m (m+1) := fun a _ r => g a (r 0) (Fin.tail r)
  have he : Covers e := by
    intro a b r
    refine ⟨Fin.cons a r, ?_⟩
    simp only [e, Fin.cons_zero, Fin.tail_cons]
    exact (hg a a r).2 rfl
  have right (z : Val k m) (hz : Fixed (flip z)) (ht : Det z) :
      Fixed (flip (pull e z)) := by
    intro b a r
    exact (ht a b _).trans ((hz b a 0).trans (ht 0 b _).symm)
  apply (blocked_single hk d).pull he
  rintro z (hz | rfl)
  · rcases hp _ hz with ha | ⟨hb,ht⟩
    · exact .inl fun a b r => ha a b _
    · exact .inr (right z hb ht)
  · right
    intro b a r
    have eq (c : BitVec k) : pull e f c b r = f (r 0) 0 (Fin.tail r) :=
      (hu c b _).trans (hg c (r 0) _).1
    exact congrArg₂ (run o) ((eq a).trans (eq 0).symm) (right y hy hd b a r)

private def Regular (o : Bin) : Prop := o ≠ 1 ∧ o ≠ 2

private theorem onto (o : Bin) (ho : Regular o) (x : BitVec k) :
    Function.Surjective (run o x) := by
  fin_cases o
  · exact fun z => ⟨x ^^^ z, by simp [run, ← BitVec.xor_assoc]⟩
  · exact (ho.1 rfl).elim
  · exact (ho.2 rfl).elim
  · exact fun z => ⟨z - x, by simp [run]⟩
  · exact fun z => ⟨x - z, by simp [run]⟩
  · exact fun z => ⟨z + x, by simp [run]⟩

private theorem recover_input (o : Bin) :
    ∃ b : BitVec k, Function.Injective (fun x => run o x b) := by
  fin_cases o
  · exact ⟨0, by simp [run, Function.Injective]⟩
  · exact ⟨BitVec.allOnes k, by simp [run, Function.Injective]⟩
  · exact ⟨0, by simp [run, Function.Injective]⟩
  · exact ⟨0, by simp [run, Function.Injective]⟩
  · exact ⟨0, by simp [run, Function.Injective]⟩
  · exact ⟨0, by simp [run, Function.Injective]⟩

private def FlatAt (x : Val k m) : Prop := ∃ c, ∀ r, x c 0 r = x c 0 0

private def Basic (x : Val k m) : Prop := Fixed x ∧ (Moves (flip x) ∨ FlatAt x)

private abbrev secondInput : Val k m := fun _ b _ => b

private def Ready (P : Val k m → Prop) : Prop :=
  (∀ z, P z → Fixed z ∨ z = secondInput) ∨
  (∀ z, P z → Basic z ∨ (Fixed (flip z) ∧ Det z))

private theorem Ready.plain {P : Val k m → Prop} (h : Ready P)
    (z : Val k m) (hz : P z) : Plain z := by
  rcases h with h | h
  · rcases h z hz with e | rfl
    · exact .inl e
    · exact .inr ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact (h z hz).imp_left And.left

private theorem mask_basic (p : Bin) (i : Fin m) : Basic (k := k) (Mask p i) := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  by_cases h : Regular p
  · left
    intro b a r c
    obtain ⟨z,hz⟩ := onto p h c (run p a (r i))
    exact ⟨fun _ => z, hz⟩
  · unfold Regular at h
    push Not at h
    by_cases e : p = 1
    · subst p
      exact .inr ⟨0, fun r => by simp [Mask, run]⟩
    · rw [h e]
      exact .inr ⟨BitVec.allOnes k, fun r => by simp [Mask, run]⟩

private theorem fixed_gate {x y : Val k m} (hx : Fixed x) (hy : Det y)
    (o : Bin) (ho : ¬Regular o) (hs : Moves (combine o x y)) :
    Fixed (combine o x y) := by
  intro a b r
  obtain ⟨s,hs'⟩ := hs a b r 0
  obtain ⟨t,ht⟩ := hs a 0 r b
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun z => z.getLsbD i) hs'
  have hh := congrArg (fun z => z.getLsbD i) ht
  have h' : o = 1 ∨ o = 2 := by
    unfold Regular at ho
    tauto
  rcases h' with rfl | rfl
  · have bit : ∀ u v w c d : Bool, (v && d) = (u && c) → (w && c) = (u && d) →
        (u && c) = (u && d) := by decide
    have op (a b : BitVec k) : run 1 a b = a &&& b := rfl
    simp only [combine, op, hx a b r, hy a 0 s, hy a 0 r, hy a b r, hy a b t,
      BitVec.getLsbD_and] at h hh ⊢
    exact bit _ _ _ _ _ h hh
  · have bit : ∀ u v w c d : Bool, (v || d) = (u || c) → (w || c) = (u || d) →
        (u || c) = (u || d) := by decide
    have op (a b : BitVec k) : run 2 a b = a ||| b := rfl
    simp only [combine, op, hx a b r, hy a 0 s, hy a 0 r, hy a b r, hy a b t,
      BitVec.getLsbD_or] at h hh ⊢
    exact bit _ _ _ _ _ h hh

private def TwoLeft (d : Bool) (P : Val k m → Prop) :=
  ∀ ⦃z⦄, Step P z → Safe z → Blocked d (Extend P z)

private theorem TwoLeft.mono {P Q : Val k m → Prop} (h : TwoLeft d Q)
    (hp : ∀ x, P x → Q x) : TwoLeft d P :=
  fun ⦃_⦄ hz hs => (h (hz.map hp) hs).mono fun x hx => hx.imp_left (hp x)

private theorem TwoLeft.flipArgs {P Q : Val k m → Prop} (h : TwoLeft d Q)
    (hp : ∀ x, P x → Q (flip x)) : TwoLeft d P :=
  fun ⦃_⦄ hz hs => (h (hz.flipArgs hp) hs.flipArgs).flipArgs
    fun x hx => hx.imp (hp x) (congrArg flip)

private theorem TwoLeft.pull {P : Val k m → Prop} {Q : Val k n → Prop} (h : TwoLeft d Q)
    {e : Change k m n} (he : Covers e) (hp : ∀ x, P x → Q (pull e x)) : TwoLeft d P :=
  fun ⦃_⦄ hz hs => (h (hz.pull e hp) (hs.pull he)).pull he
    fun x hx => hx.imp (hp x) (congrArg (PINILimits.pull e))

private theorem two_single (hk : 3 ≤ k) {P : Val k m → Prop} (d : Bool)
    (hp : ∀ z, P z → Single z) (hf : Single f) : Blocked d (Extend P f) :=
  (blocked_single hk d).mono fun z hz => hz.elim (hp z) fun e => e.symm ▸ hf

private theorem ready_binary (hk : 3 ≤ k) {P : Val k m → Prop} (d : Bool)
    (hp : Ready P) {x y : Val k m} (o : Bin) (px : P x) (py : P y) (hx : Fixed x)
    (hy : Fixed (flip y)) (hd : Det y) (hs : Safe (combine o x y)) :
    Blocked d (Extend P (combine o x y)) := by
  have basic : y = secondInput ∨ Moves (flip x) ∨ FlatAt x ∨ Fixed y := by
    rcases hp with hp | hp
    · rcases hp y py with ha | hb
      · exact .inr (.inr (.inr ha))
      · exact .inl hb
    · rcases hp x px with ⟨_,h | h⟩ | ⟨_,h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inl ⟨0, h 0 0⟩))
  have single := two_single hk d (P := P) (f := combine o x y)
    (fun z hz => (hp.plain z hz).imp_right And.left)
  have move := fun h => blocked_change hk d hx h hp.plain o y hy hd
  rcases hs with hs | hs
  · by_cases ho : Regular o
    · rcases basic with rfl | hm | ⟨u,hu⟩ | hf
      · apply move
        intro b a r c
        obtain ⟨z,hz⟩ := recover_input (k := k) o
        obtain ⟨t,ht⟩ := onto o ho (x c 0 r) (run o (x a 0 r) z)
        obtain ⟨s,he⟩ := hs c t r z
        change run o (x c z s) z = run o (x c t r) t at he
        rw [hx c z, hx c t] at he
        exact ⟨s, (hx c b s).trans ((hz (he.trans ht)).trans (hx a b r).symm)⟩
      · exact move hm
      · apply single
        left
        intro a b r
        obtain ⟨s,he⟩ := hs u b r 0
        have ey : y a b r = y a 0 r := by
          have inj := Finite.injective_iff_surjective.mpr (onto o ho (x u 0 0))
          have h0 : y u b r = y u 0 r := by
            apply inj
            unfold combine at he
            rw [hx u b, hu s, hu r, hd u 0 s] at he
            rw [hd u 0 r]
            exact he.symm
          exact (hy b a r).trans (((hy b u r).symm.trans h0).trans
            ((hy 0 u r).trans (hy 0 a r).symm))
        exact congrArg₂ (run o) (hx a b r) ey
      · exact single (.inl fun a b r => congrArg₂ (run o) (hx a b r) (hf a b r))
    · exact single (.inl (fixed_gate hx hd o ho hs))
  · rcases basic with rfl | hm | ⟨u,hu⟩ | hf
    · apply move
      intro b a r c
      obtain ⟨z,hz⟩ := recover_input (k := k) o
      obtain ⟨s,he⟩ := hs z a r c
      refine ⟨s, ?_⟩
      change run o (x c z s) z = run o (x a z r) z at he
      rw [hx c z, hx a z] at he
      exact (hx c b s).trans ((hz he).trans (hx a b r).symm)
    · exact move hm
    · apply single
      right
      intro b a r
      obtain ⟨s,he⟩ := hs b a r u
      obtain ⟨t,ht⟩ := hs b 0 r u
      have same : combine o x y u b s = combine o x y u b t := by
        unfold combine
        rw [hx u b, hx u b t, hu s, hu t, hd u b s, hd u b t]
      exact he.symm.trans (same.trans ht)
    · exact single (.inl fun a b r => congrArg₂ (run o) (hx a b r) (hf a b r))

private theorem ready_two (hk : 3 ≤ k) {P : Val k m → Prop} (d : Bool)
    (hp : Ready P) : TwoLeft d P := by
  have single (z) (hz : P z) : Single z := (hp.plain z hz).imp_right And.left
  intro z hz
  refine hz.casesOp (C := fun u => Safe u → Blocked d (Extend P u)) ?_ ?_ ?_
  · exact fun _ _ => two_single hk d single (.inl fun _ _ _ => rfl)
  · exact fun x hx l _ => two_single hk d single ((single x hx).unary l)
  · intro o x y hx hy hs
    rcases hp.plain x hx with ex | ⟨ex,dx⟩ <;> rcases hp.plain y hy with ey | ⟨ey,dy⟩
    · exact two_single hk d single (.inl fun a b r => congrArg₂ (run o) (ex a b r) (ey a b r))
    · exact ready_binary hk d hp o hx hy ex ey dy hs
    · rw [combine_rev] at hs ⊢
      exact ready_binary hk d hp _ hy hx ey ex dx hs
    · exact two_single hk d single (.inr fun a b r => congrArg₂ (run o) (ex a b r) (ey a b r))

/-! ## Two masks, one for each share -/

private abbrev firstInput : Val k m := fun a _ _ => a

private def Both (p q : Bin) (i j : Fin m) (z : Val k m) : Prop :=
  Raw z ∨ z = Mask p i ∨ z = flip (Mask q j)

private def mixed (p q : Bin) (i j : Fin m) (t : Fin 3) (o : Bin) : Val k m :=
  fun a b r => Parallel.mix t o a b (run p a (r i)) (run q b (r j))

private def selected (p q : Bin) (i j : Fin m) (w : Val k m) (v : Fin 4) (z : Fin m) :
    Val k m := fun a b r => Parallel.partner v (r z) (run p a (r i)) (run q b (r j)) (w a b r)

private def finalGate (p q : Bin) (i j : Fin m) (w : Val k m) (u : Fin 11) (l : Bin)
    (s : Fin m) : Val k m := fun a b r =>
  Parallel.last u l a b (r s) (run p a (r i)) (run q b (r j)) (w a b r)

section ParallelGates

variable {p q : Bin} {i j : Fin m}

private theorem Both.single {x : Val k m} (hx : Both p q i j x) : Single x := by
  rcases hx with h | rfl | rfl
  · exact h.simple.single
  · exact .inl fun _ _ _ => rfl
  · exact .inr fun _ _ _ => rfl

private theorem mixed_form {x : Val k m} (h : Step (Both p q i j) x) (hs : Safe x) :
    Single x ∨ ∃ t o, x = mixed p q i j t o := by
  let A (z : Val k m) := z = firstInput ∨ z = Mask p i
  let B (z : Val k m) := z = secondInput ∨ z = flip (Mask q j)
  have side (z : Val k m) (hz : Both p q i j z) :
      A z ∨ B z ∨ (Fixed z ∧ Fixed (flip z)) := by
    rcases hz with (rfl | rfl | ⟨s,rfl⟩) | rfl | rfl
    · exact .inl (.inl rfl)
    · exact .inr (.inl (.inl rfl))
    · exact .inr (.inr ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    · exact .inl (.inr rfl)
    · exact .inr (.inl (.inr rfl))
  have left {z : Val k m} (hz : A z) : Fixed z := by
    rcases hz with rfl | rfl <;> exact fun _ _ _ => rfl
  have right {z : Val k m} (hz : B z) : Fixed (flip z) := by
    rcases hz with rfl | rfl <;> exact fun _ _ _ => rfl
  let C (z : Val k m) := Safe z → Single z ∨ ∃ t o, z = mixed p q i j t o
  have cross (o : Bin) {u v : Val k m} (hu : A u) (hv : B v) : C (combine o u v) := by
    intro h
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .inl (h.single fun _ _ _ => rfl)
    · exact .inr ⟨1,o,rfl⟩
    · exact .inr ⟨2,o,rfl⟩
    · exact .inr ⟨0,o,rfl⟩
  have same (o : Bin) {u v : Val k m} (hu : Fixed u) (hv : Fixed v) : C (combine o u v) :=
    fun _ => .inl (.inl fun a b r => congrArg₂ (run o) (hu a b r) (hv a b r))
  have other (o : Bin) {u v : Val k m} (hu : Fixed (flip u)) (hv : Fixed (flip v)) :
      C (combine o u v) :=
    fun _ => .inl (.inr fun a b r => congrArg₂ (run o) (hu a b r) (hv a b r))
  revert hs
  refine h.casesOp (C := C) ?_ ?_ ?_
  · exact fun _ _ => .inl (.inl fun _ _ _ => rfl)
  · exact fun _ hx u _ => .inl (hx.single.unary u)
  · intro o u v hu hv
    rcases side u hu with ha | ha | ha <;> rcases side v hv with hb | hb | hb
    · exact same o (left ha) (left hb)
    · exact cross o ha hb
    · exact same o (left ha) hb.1
    · rw [combine_rev]
      exact cross _ hb ha
    · exact other o (right ha) (right hb)
    · exact other o (right ha) hb.2
    · exact same o ha.1 (left hb)
    · exact other o ha.2 (right hb)
    · exact same o ha.1 hb.1

private theorem mixed_binary (p q : Bin) (i j : Fin m) (t : Fin 3) (o : Bin) :
    ∃ x y : Val k m, Single x ∧ Single y ∧ mixed p q i j t o = combine o x y := by
  refine ⟨if t = 1 then firstInput else Mask p i, if t = 2 then secondInput else flip (Mask q j),
    .inl ?_, .inr ?_, ?_⟩
  · split <;> exact fun _ _ _ => rfl
  · split <;> exact fun _ _ _ => rfl
  · fin_cases t <;> rfl

private theorem mix_low (hk : 3 ≤ k) (t : Fin 3) (o : Bin) (a b x y : BitVec k) :
    (Parallel.mix t o a b x y).setWidth 3 =
      Parallel.mix t o (a.setWidth 3) (b.setWidth 3) (x.setWidth 3) (y.setWidth 3) := by
  unfold Parallel.mix
  rw [ThreeBits.run_low hk]
  split <;> split <;> rfl

private theorem last_low (hk : 3 ≤ k) (u : Fin 11) (l : Bin) (a b r x y w : BitVec k) :
    (Parallel.last u l a b r x y w).setWidth 3 = Parallel.last u l
      (a.setWidth 3) (b.setWidth 3) (r.setWidth 3) (x.setWidth 3) (y.setWidth 3)
      (w.setWidth 3) := by
  have zero : (0 : BitVec k).setWidth 3 = 0 := BitVec.setWidth_ofNat_of_le hk 0
  have all : (BitVec.allOnes k).setWidth 3 = 7#3 := by
    have h : (~~~(0 : BitVec k)).setWidth 3 = ~~~(0 : BitVec 3) := by
      rw [BitVec.setWidth_not hk, zero]
    simpa using h
  fin_cases u <;> simp [Parallel.last, mix_low hk, ThreeBits.run_low hk, all]

private theorem partner_low (v : Fin 4) (z x y w : BitVec k) :
    (Parallel.partner v z x y w).setWidth 3 = Parallel.partner v
      (z.setWidth 3) (x.setWidth 3) (y.setWidth 3) (w.setWidth 3) := by
  fin_cases v <;> rfl

private theorem shared_low (hk : 3 ≤ k) (p q : Bin) (i : Fin m) (t : Fin 3) (o : Bin)
    (hs : Safe (mixed (k := k) p q i i t o)) : Parallel.Shared p q t o := by
  have zero : (0 : BitVec k).setWidth 3 = 0 := BitVec.setWidth_ofNat_of_le hk 0
  have one : (1 : BitVec k).setWidth 3 = 1 := BitVec.setWidth_ofNat_of_le hk 1
  have op0 (l : Bin) : run l (0 : BitVec k) 0 = 0 := by fin_cases l <;> simp [run]
  have w0 : mixed (k := k) p q i i t o 0 0 0 = 0 := by
    simp only [mixed, Parallel.mix, Pi.zero_apply, op0, ite_self]
  rcases hs with hs | hs
  · obtain ⟨r,hr⟩ := hs 0 0 0 1
    rw [w0] at hr
    refine ⟨(r i).setWidth 3, .inr ?_⟩
    simpa only [mixed, mix_low hk, ThreeBits.run_low hk, zero, one] using
      congrArg (BitVec.setWidth 3) hr
  · obtain ⟨r,hr⟩ := hs 0 0 0 1
    unfold flip at hr
    rw [w0] at hr
    refine ⟨(r i).setWidth 3, .inl ?_⟩
    simpa only [mixed, mix_low hk, ThreeBits.run_low hk, zero, one] using
      congrArg (BitVec.setWidth 3) hr

private theorem no_final (hk : 3 ≤ k) (p q : Bin) (i j : Fin m) (t : Fin 3) (o : Bin)
    (u : Fin 11) (l : Bin) (s : Fin m) (v : Fin 4) (z : Fin m)
    (hs : Safe (mixed (k := k) p q i j t o))
    (h : Pair (k := k) d (finalGate p q i j (mixed p q i j t o) u l s)
      (selected p q i j (mixed p q i j t o) v z)) : False := by
  have check (a b : BitVec 3) (r : Tape k m) :
      Parallel.check d p q t o u v l a b ((r i).setWidth 3) ((r j).setWidth 3)
        ((r s).setWidth 3) ((r z).setWidth 3) = true := by
    unfold Parallel.check
    simp only [beq_iff_eq]
    simpa only [finalGate, selected, mixed, ThreeBits.join_low hk, last_low hk, partner_low,
      mix_low hk, ThreeBits.run_low hk, ThreeBits.lift_low hk] using
      congrArg (BitVec.setWidth 3) (h.correct (a.setWidth k) (b.setWidth k) r)
  apply Parallel.impossible d p q t o u v l
  constructor
  · intro a b r
    simpa only [ThreeBits.lift_low hk] using check a b (fun _ => r.setWidth k)
  · by_cases ij : i = j
    · subst j
      exact .inl (shared_low hk p q i t o hs)
    · let r : Tape k m := Function.update 0 i 1
      have hi : (r i).setWidth 3 = 1 := by
        rw [show r i = 1 by simp [r]]
        exact BitVec.setWidth_ofNat_of_le hk 1
      have hj : (r j).setWidth 3 = 0 := by
        rw [show r j = 0 by simp [r, Ne.symm ij]]
        exact BitVec.setWidth_ofNat_of_le hk 0
      right
      have e (a b : BitVec 3) := check a b r
      simp only [hi, hj] at e
      exact ⟨_, _, e 0 0, e 1 0, e 0 1, e 2 1⟩

private theorem chosen {w : Val k m} (hv : Extend (Both p q i j) w v) (hn : ¬Det v) :
    ∃ b z, v = selected p q i j w b z := by
  rcases hv with ((rfl | rfl | ⟨z,rfl⟩) | rfl | rfl) | rfl
  · exact (hn fun _ _ _ => rfl).elim
  · exact (hn fun _ _ _ => rfl).elim
  · exact ⟨0,z,rfl⟩
  · exact ⟨1,i,rfl⟩
  · exact ⟨2,i,rfl⟩
  · exact ⟨3,i,rfl⟩

private theorem both_blocked (hk : 3 ≤ k) (d : Bool) (p q : Bin) (i j : Fin m)
    (t : Fin 3) (o : Bin) (hs : Safe (mixed (k := k) p q i j t o)) :
    Blocked d (Extend (Both p q i j) (mixed (k := k) p q i j t o)) := by
  let w : Val k m := mixed p q i j t o
  intro u v hu hv h
  have aux (u : Val k m) (h : Pair d u v) (a : Fin 11) (l : Bin) (s : Fin m)
      (e : u = finalGate p q i j w a l s) : False := by
    obtain ⟨b,z,ez⟩ := chosen hv (h.symm.random (by omega))
    rw [e,ez] at h
    exact no_final hk p q i j t o a l s b z hs h
  have prev (u : Val k m) (h : Pair d u v) (hu : Step (Both p q i j) u) : False := by
    rcases mixed_form hu h.fst with h₁ | ⟨t',l,rfl⟩
    · rcases hv with h₂ | rfl
      · exact h.separate (by omega) h₁ h₂.single
      obtain ⟨x,y,hx,hy,e⟩ := mixed_binary (k := k) p q i j t o
      rw [e] at h
      exact single_last hk o hx hy h₁ h.symm
    · fin_cases t'
      · exact aux _ h 8 l i rfl
      · exact aux _ h 9 l i rfl
      · exact aux _ h 10 l i rfl
  have onW (l : Bin) {x : Val k m} (hx : Extend (Both p q i j) w x)
      (h : Pair d (combine l x w) v) : False := by
    rcases hx with ((rfl | rfl | ⟨s,rfl⟩) | rfl | rfl) | rfl
    · exact aux _ h 4 l i rfl
    · exact aux _ h 5 l i rfl
    · exact aux _ h 0 l s rfl
    · exact aux _ h 1 l i rfl
    · exact aux _ h 2 l i rfl
    · exact aux _ h 3 l i rfl
  have copy {x : Val k m} (hx : Extend (Both p q i j) w x) (h : Pair d x v) : False := by
    rcases hx with hx | rfl
    · exact prev _ h (.copy hx)
    · exact aux _ h 6 0 i (by funext a b r; change _ = 0 ^^^ w a b r; simp)
  cases hu with
  | copy hx => exact copy hx h
  | const => exact h.random (by omega) (fun _ _ _ => rfl)
  | neg hx =>
    rcases hx with hx | rfl
    · exact prev _ h (.neg hx)
    · exact aux _ h 6 4 i (by funext a b r; change _ = 0 - w a b r; simp [w])
  | inv hx =>
    rcases hx with hx | rfl
    · exact prev _ h (.inv hx)
    · apply aux _ h 7 0 i
      funext a b r
      change ~~~(w a b r) = ~~~(0 : BitVec k) ^^^ w a b r
      ext n hn
      simp
  | @shl n x hx =>
    cases n with
    | zero => exact copy hx (by simpa using h)
    | succ n =>
      obtain ⟨a,b,r,e⟩ := h.symm.range (BitVec.allOnes k)
      have he := congrArg (fun z => z.getLsbD 0) e
      simp [show 0 < k by omega] at he
  | @shr n x hx =>
    cases n with
    | zero => exact copy hx (by simpa using h)
    | succ n =>
      obtain ⟨a,b,r,e⟩ := h.symm.range (BitVec.allOnes k)
      have he := congrArg (fun z => z.getLsbD (k - 1)) e
      simp [show k - 1 < k by omega, BitVec.getLsbD_of_ge _ _
        (show k ≤ (n + 1) + (k - 1) by omega)] at he
  | binary l hx hy =>
    rcases hy with hy | rfl
    · rcases hx with hx | rfl
      · exact prev _ h (.binary l hx hy)
      · rw [combine_rev] at h
        exact onW _ (.inl hy) h
    · exact onW l hx h

private theorem both_two (hk : 3 ≤ k) (d : Bool) (p q : Bin) (i j : Fin m) :
    TwoLeft (k := k) d (Both p q i j) := by
  intro x hx hs
  rcases mixed_form hx hs with he | ⟨t,o,rfl⟩
  · exact two_single hk d (fun _ h => h.single) he
  · exact both_blocked hk d p q i j t o hs

end ParallelGates

/-! ## Classification of the first two gates -/

private theorem inverse_mask (p : Bin) (hp : Regular p) :
    ∃ q : Bin, ∀ a r : BitVec k, run p a (run q a r) = r ∧ run q a (run p a r) = r := by
  fin_cases p
  · exact ⟨0, by simp [run, ← BitVec.xor_assoc]⟩
  · exact (hp.1 rfl).elim
  · exact (hp.2 rfl).elim
  · exact ⟨5, by simp [run]⟩
  · exact ⟨4, by simp [run]⟩
  · exact ⟨3, by simp [run]⟩

private theorem chain_two (hk : 3 ≤ k) (d : Bool) (p o : Bin) (i : Fin m)
    (hs : Safe (combine o (Mask (k := k) p i) secondInput)) :
    TwoLeft d (Extend (Extend Raw (Mask p i)) (combine o (Mask (k := k) p i) secondInput)) := by
  obtain ⟨q,hq⟩ := inverse_mask (k := k) p (safe_chain (by omega) p o i hs)
  let e : Change k m m := fun a _ r => Function.update r i (run q a (r i))
  have he : Covers e := by
    intro a b r
    refine ⟨Function.update r i (run p a (r i)), ?_⟩
    simp [e, (hq a (r i)).2]
  have mask : pull e (Mask p i) = fun _ _ r => r i := by
    funext a b r
    simp [pull, Mask, e, (hq a (r i)).1]
  apply (both_two hk d q (rev o) i i).pull he
  rintro z (((rfl | rfl | ⟨j,rfl⟩) | rfl) | rfl)
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · by_cases hj : j = i
    · subst j
      exact .inr (.inl (by funext a b r; simp [pull, Mask, e]))
    · exact .inl (.inr (.inr ⟨j, by funext a b r; simp [pull, e, hj]⟩))
  · exact .inl (.inr (.inr ⟨i,mask⟩))
  · right
    right
    funext a b r
    change run o (pull e (Mask p i) a b r) b = run (rev o) b (r i)
    rw [mask,run_rev]

private theorem raw_early {x : Val k m} (h : Raw x) : Fixed x ∨ x = secondInput := by
  rcases h with rfl | rfl | ⟨i,rfl⟩
  · exact .inl fun _ _ _ => rfl
  · exact .inr rfl
  · exact .inl fun _ _ _ => rfl

private theorem raw_basic {x : Val k m} (h : Raw x) :
    Basic x ∨ (Fixed (flip x) ∧ Det x) := by
  rcases h with rfl | rfl | ⟨i,rfl⟩
  · exact .inl ⟨fun _ _ _ => rfl,.inr ⟨0,fun _ => rfl⟩⟩
  · exact .inr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  · exact .inl ⟨fun _ _ _ => rfl,.inl fun _ _ r _ => ⟨r,rfl⟩⟩

private theorem initial_mask (hk : 3 ≤ k) (d : Bool) (p : Bin) (i : Fin m)
    (hv : Step (Extend Raw (Mask p i)) v) (hs : Safe v) :
    TwoLeft d (Extend (Extend Raw (Mask p i)) v) := by
  let P := Extend Raw (Mask (k := k) p i)
  let C (z : Val k m) := Safe z → TwoLeft d (Extend P z)
  have plain {z : Val k m} (h : Plain z) : C z := by
    intro _
    apply ready_two hk
    rcases h with h | h
    · left
      rintro _ ((hx | rfl) | rfl)
      · exact raw_early hx
      · exact .inl fun _ _ _ => rfl
      · exact .inl h
    · right
      rintro _ ((hx | rfl) | rfl)
      · exact raw_basic hx
      · exact .inl (mask_basic p i)
      · exact .inr h
  have early (x) (hx : P x) : Fixed x ∨ x = secondInput := by
    rcases hx with hx | rfl
    · exact raw_early hx
    · exact .inl fun _ _ _ => rfl
  have second (o : Bin) (x) (hx : P x) : C (combine o x secondInput) := by
    rcases hx with (rfl | rfl | ⟨j,rfl⟩) | rfl
    · intro h
      exact plain (Simple.plain (.inl ⟨fun _ _ _ => rfl, h.single (fun _ _ _ => rfl)⟩)) h
    · exact plain (.inr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩)
    · intro _
      apply (both_two hk d p (rev o) i j).mono
      rintro _ ((h | rfl) | rfl)
      · exact .inl h
      · exact .inr (.inl rfl)
      · exact .inr (.inr (combine_rev o _ _))
    · exact fun hs => chain_two hk d p o i hs
  revert hs
  refine hv.casesOp (C := C) ?_ ?_ ?_
  · exact fun _ => plain (.inl fun _ _ _ => rfl)
  · intro x hx u
    rcases early _ hx with h | rfl
    · exact plain (.inl fun a b r => congrArg u (h a b r))
    · exact plain (.inr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩)
  · intro o x y hx hy
    rcases early _ hy with ey | rfl
    · rcases early _ hx with ex | rfl
      · exact plain (.inl fun a b r => congrArg₂ (run o) (ex a b r) (ey a b r))
      · rw [combine_rev]
        exact second _ y hy
    · exact second o x hx

private theorem initial_simple (hk : 3 ≤ k) (d : Bool) (hf : Step Raw f)
    (sf : Safe f) (hs : Simple f) (hv : Step (Extend Raw f) v) (sv : Safe v) :
    TwoLeft d (Extend (Extend Raw f) v) := by
  have simple (x) (hx : Extend Raw f x) : Simple x :=
    hx.elim Raw.simple fun e => e.symm ▸ hs
  have easy {z : Val k m} (hz : Simple z) : TwoLeft d (Extend (Extend Raw f) z) := by
    have all (x) (hx : Extend (Extend Raw f) z x) : Simple x :=
      hx.elim (simple x) fun e => e.symm ▸ hz
    intro u hu su
    exact two_single hk d (fun _ h => (all _ h).single) (simple_step (hu.map all) su)
  have same {z : Val k m} (h : Fixed f ∧ Fixed z ∨ Fixed (flip f) ∧ Fixed (flip z)) :
      TwoLeft d (Extend (Extend Raw f) z) := by
    let E (x : Val k m) := Fixed x ∨ x = secondInput
    have solved : TwoLeft d E := ready_two hk d (.inl fun _ h => h)
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply solved.mono
      rintro x ((h | rfl) | rfl)
      · exact raw_early h
      · exact .inl ha
      · exact .inl hb
    · apply solved.flipArgs
      rintro x ((h | rfl) | rfl)
      · exact raw_early h.flipArgs
      · exact .inl ha
      · exact .inl hb
  have newer (o : Bin) (x : Val k m) (hx : Extend Raw f x) (h : Safe (combine o f x)) :
      TwoLeft d (Extend (Extend Raw f) (combine o f x)) := by
    rcases hs with ⟨hd,ha⟩ | ⟨hl,hr⟩
    · rcases simple _ hx with ⟨he,_⟩ | ⟨hl,hr⟩
      · have det : Det (combine o f x) :=
          fun a b r => congrArg₂ (run o) (hd a b r) (he a b r)
        exact easy (.inl ⟨det,h.single det⟩)
      · rcases ha with ha | ha
        · exact same (.inl ⟨ha,fun a b r => congrArg₂ (run o) (ha a b r) (hl a b r)⟩)
        · exact same (.inr ⟨ha,fun a b r => congrArg₂ (run o) (ha a b r) (hr a b r)⟩)
    · rcases (simple _ hx).single with ha | ha
      · exact same (.inl ⟨hl,fun a b r => congrArg₂ (run o) (hl a b r) (ha a b r)⟩)
      · exact same (.inr ⟨hr,fun a b r => congrArg₂ (run o) (hr a b r) (ha a b r)⟩)
  revert sv
  refine hv.casesOp (C := fun z => Safe z → TwoLeft d (Extend (Extend Raw f) z)) ?_ ?_ ?_
  · exact fun _ _ => easy (.inl ⟨fun _ _ _ => rfl, .inl fun _ _ _ => rfl⟩)
  · intro x hx u _
    rcases simple _ hx with ⟨hd,ha⟩ | ⟨hl,hr⟩
    · exact easy (.inl ⟨fun a b r => congrArg u (hd a b r), ha.unary u⟩)
    · exact easy (.inr ⟨fun a b r => congrArg u (hl a b r), fun a b r => congrArg u (hr a b r)⟩)
  · intro o x y hx hy sv
    rcases hx with hx | rfl
    · rcases hy with hy | rfl
      · rcases first_step (.binary o hx hy) sv with he | ⟨p,i,e⟩ | ⟨p,i,e⟩
        · exact easy he
        · rw [e]
          apply (initial_mask hk d p i (hf.map fun _ h => .inl h) sf).mono
          rintro _ ((h | rfl) | rfl)
          · exact .inl (.inl h)
          · exact .inr rfl
          · exact .inl (.inr rfl)
        · apply (initial_mask hk d p i (hf.flipArgs fun _ h => .inl h.flipArgs) sf.flipArgs).flipArgs
          rintro _ ((h | rfl) | rfl)
          · exact .inl (.inl h.flipArgs)
          · exact .inr rfl
          · exact .inl (.inr e)
      · rw [combine_rev] at sv ⊢
        exact newer _ _ (.inl hx) sv
    · exact newer _ _ hy sv

private theorem first_two (hk : 3 ≤ k) (d : Bool) (hf : Step Raw f) (sf : Safe f)
    (hv : Step (Extend Raw f) v) (sv : Safe v) :
    TwoLeft d (Extend (Extend Raw f) v) := by
  rcases first_step hf sf with he | ⟨p,i,rfl⟩ | ⟨p,i,he⟩
  · exact initial_simple hk d hf sf he hv sv
  · exact initial_mask hk d p i hv sv
  · have hp (x : Val k m) (hx : Extend Raw f x) : Extend Raw (Mask p i) (flip x) :=
      hx.imp Raw.flipArgs (fun e => (congrArg flip e).trans he)
    apply (initial_mask hk d p i (hv.flipArgs hp) sv.flipArgs).flipArgs
    exact fun x hx => hx.imp (hp x) (congrArg flip)

private theorem Pool.exclude_four (hk : 3 ≤ k) {P} (hp : Pool k m 4 P) (hf : P f) (hv : P v)
    (he : Pair d f v) : False := by
  cases hp with
  | add h₃ h₄ _ =>
    cases h₃ with
    | add h₂ hz sz =>
      cases h₂ with
      | add h₁ hy sy =>
        cases h₁ with
        | add h₀ hx sx =>
          cases h₀
          have ex := first_two hk d hx sx hy sy hz sz
          rcases hf with hf | rfl <;> rcases hv with hv | rfl
          · exact ex (.copy hf) hv he
          · exact ex h₄ hf he.symm
          · exact ex h₄ hv he
          · exact he.distinct (by omega)

private theorem five_le (hk : 3 ≤ k) (d : Bool) (c : A2BCircuit k) (hw : c.WellFormed)
    (hc : ∀ x r, join d ((c.toGadget (wordInterp k)).output x r 0 0)
      ((c.toGadget (wordInterp k)).output x r 0 1) = join (!d) (x 0 0) (x 0 1))
    (h : IsPINI (c.toGadget (wordInterp k)) 1) : 5 ≤ c.size := by
  by_contra hn
  obtain ⟨w, ew⟩ := Option.isSome_iff_exists.mp (hw 0 0)
  obtain ⟨v, ev⟩ := Option.isSome_iff_exists.mp (hw 0 1)
  have hs := safe_trace c h
  obtain ⟨_, hp, hwires⟩ := pool_of_trace c.program (input c) (raw_input c) hs
  obtain ⟨_, hq, hi⟩ := hp.pad (show c.size ≤ 4 by omega)
  refine hq.exclude_four hk (hi _ (hwires w)) (hi _ (hwires v)) (d := d) ⟨?_, hs w, hs v⟩
  intro a b r
  have e := hc (fun _ => ![a,b]) r
  simp only [Gadget.output_apply, MaskedCircuit.toGadget_out, ew, ev] at e
  exact e

/-- A correct two-share 1-PINI A2B word circuit with valid outputs needs
at least five gates at every width of at least three. -/
theorem five_le_size_of_isPINI_a2b (hk : 3 ≤ k) (c : A2BCircuit k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) 1) : 5 ≤ c.size :=
  five_le hk true c hw (A2BCircuit.out_xor_out hc) h

/-- A correct two-share 1-PINI B2A word circuit with valid outputs needs
at least five gates at every width of at least three. -/
theorem five_le_size_of_isPINI_b2a (hk : 3 ≤ k) (c : A2BCircuit k) (hw : c.WellFormed)
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      fun s => s) (h : IsPINI (c.toGadget (wordInterp k)) 1) : 5 ≤ c.size := by
  refine five_le hk false c hw ?_ h
  intro x r
  have e := hc x r 0
  simp only [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two] at e
  exact e

private theorem uses_exclude (hk : 3 ≤ k) {S U : Multiset (Uses.V k m)}
    {L : List (Uses.Gate k m)} (h : Uses.Net d S U L) {P : Val k m → Prop}
    (hP : Pool k m g P) (hi : ∀ x ∈ S, P x ∧ Safe x) (hl : g + L.length ≤ 4) : False := by
  induction h generalizing g P with
  | done x y h =>
    obtain ⟨_,ht,he⟩ := hP.pad (show g ≤ 4 by simpa using hl)
    obtain ⟨hx,sx⟩ := hi x (by simp)
    obtain ⟨hy,sy⟩ := hi y (by simp)
    exact ht.exclude_four hk (he x hx) (he y hy) (d := d) ⟨h,sx,sy⟩
  | dup _ ih => exact ih hP (fun x hx => hi x (by simpa using hx)) hl
  | @step o x y S U L hs _ ih =>
    have step : Step P (Uses.val (o,x,y)) := by
      have hx := (hi x (by simp)).1
      have hy := (hi y (by simp)).1
      fin_cases o
      · exact .binary 0 hx hy
      · exact .binary 3 hx hy
      · exact .binary 4 hx hy
    apply ih (hP.add step hs) _ (by rw [List.length_cons] at hl; omega)
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact ⟨.inr rfl,hs⟩
    obtain ⟨hz,sz⟩ := hi z (by simp [hz])
    exact ⟨.inl hz,sz⟩

/-- The four-step exclusion also applies to binary continuations with
arbitrary tape length and support matching at each gate. -/
theorem Uses.Net.five (hk : 3 ≤ k) {S U : Multiset (Uses.V k m)}
    {L : List (Uses.Gate k m)} (h : Uses.Net d S U L) (hr : ∀ z ∈ S, Uses.Raw z) :
    5 ≤ L.length := by
  by_contra hn
  apply uses_exclude hk h .empty _ (by omega)
  intro x hx
  refine ⟨hr x hx,?_⟩
  rcases hr x hx with rfl | rfl | ⟨_,rfl⟩
  · exact .inl fun _ _ t _ => ⟨t,rfl⟩
  · exact .inr fun _ _ t _ => ⟨t,rfl⟩
  · exact .inl fun _ _ t _ => ⟨t,rfl⟩

/-! ## Constants as free sources -/

/-- Count all binary operations, complement, negation and shifts
by a positive distance strictly below the word width. -/
def activeOp : WordOp k → Bool
  | .const _ => false
  | .shr j | .shl j => decide (0 < j ∧ j < k)
  | _ => true

private def Free (P : Val k m → Prop) (x : Val k m) :=
  P x ∨ ∃ c, x = fun _ _ _ => c

private theorem Free.map {P Q : Val k m → Prop} (h : Free P f) (hi : ∀ x, P x → Q x) :
    Free Q f := h.imp_left (hi f)

private theorem Free.single {P : Val k m → Prop} (h : Free P f)
    (hi : ∀ x, P x → Single x) : Single f := by
  rcases h with h | ⟨c,rfl⟩
  · exact hi _ h
  · exact .inl fun _ _ _ => rfl

private theorem free_step {P : Val k m → Prop} (h : Step (Free P) f) :
    Step P f ∨ ∃ x c o, P x ∧ f = combine o (fun _ _ _ => c) x := by
  have aux (o : Bin) (c : BitVec k) {x} (hx : Free P x) :
      Step P (combine o (fun _ _ _ => c) x) ∨
        ∃ y b p, P y ∧ combine o (fun _ _ _ => c) x = combine p (fun _ _ _ => b) y := by
    rcases hx with hx | ⟨u,rfl⟩
    · exact .inr ⟨x,c,o,hx,rfl⟩
    · exact .inl (.const _)
  cases h with
  | const => exact .inl (.const _)
  | binary o hx hy =>
    rcases hx with hx | ⟨c,rfl⟩
    · rcases hy with hy | ⟨c,rfl⟩
      · exact .inl (.binary o hx hy)
      · rw [combine_rev]
        exact aux _ _ (.inl hx)
    · exact aux _ _ hy
  | copy hx | neg hx | inv hx | shl _ hx | shr _ hx =>
    rcases hx with hx | ⟨c,rfl⟩
    · left
      first | exact .copy hx | exact .neg hx | exact .inv hx | exact .shl _ hx | exact .shr _ hx
    · exact .inl (.const _)

private theorem free_first (h : Step (Free Raw) f) (hs : Safe f) : First f := by
  rcases free_step h with h | ⟨x,c,o,hx,rfl⟩
  · exact first_step h hs
  left
  rcases hx.simple with ⟨hd,hl⟩ | ⟨hl,hr⟩
  · exact .inl ⟨fun a b r => congrArg (run o c) (hd a b r),hl.unary (run o c)⟩
  · exact .inr ⟨fun a b r => congrArg (run o c) (hl a b r),
      fun a b r => congrArg (run o c) (hr a b r)⟩

private theorem free_last (hk : 3 ≤ k) {P : Val k m → Prop} (hb : Blocked d P)
    (hz : ∀ x, P x → x 0 0 0 = 0) : Blocked d (Free P) := by
  intro u w hu hw h
  rcases hw with hw | ⟨c,rfl⟩
  · rcases free_step hu with hu | ⟨x,c,o,hx,rfl⟩
    · exact hb hu hw h
    have e := h.correct 0 0 0
    have ez : run o c 0 = 0 := by
      unfold combine at e
      rw [hz _ hx,hz _ hw] at e
      cases d <;> simpa [join] using e
    have step : Step P (combine o (fun _ _ _ => c) x) := by
      unfold combine
      fin_cases o
      · simp [run] at ez
        simpa [run,ez] using (Step.copy hx)
      · obtain ⟨a,b,r,he⟩ := h.symm.range (BitVec.allOnes k)
        have ec : c = BitVec.allOnes k := by
          change c &&& x a b r = _ at he
          rw [← BitVec.and_allOnes (x := c),← he,← BitVec.and_assoc,BitVec.and_self]
        simpa [run,ec] using (Step.copy hx)
      · simp [run] at ez
        simpa [run,ez] using (Step.copy hx)
      · simp [run] at ez
        simpa [run,ez] using (Step.copy hx)
      · simp [run] at ez
        simpa [run,ez] using (Step.neg hx)
      · simp [run] at ez
        simpa [run,ez] using (Step.copy hx)
    exact hb step hw h
  · exact h.symm.random (by omega) (fun _ _ _ => rfl)

private theorem free_both (hk : 3 ≤ k) (d : Bool) (p q : Bin) (i j : Fin m) :
    TwoLeft (k := k) d (Free (Both p q i j)) := by
  have single (z) (h : Free (Both (k := k) p q i j) z) := h.single (fun _ h => h.single)
  intro z hz hs
  rcases free_step hz with hz | ⟨x,c,o,hx,rfl⟩
  · rcases mixed_form hz hs with he | ⟨t,o,rfl⟩
    · exact two_single hk d single he
    apply (free_last hk (both_blocked hk d p q i j t o hs) ?_).mono
    · rintro _ ((h | h) | rfl)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr rfl)
    · have zero (o : Bin) : run o (0 : BitVec k) 0 = 0 := by fin_cases o <;> simp [run]
      rintro _ (((rfl | rfl | ⟨l,rfl⟩) | rfl | rfl) | rfl)
      · rfl
      · rfl
      · rfl
      · exact zero p
      · exact zero q
      · change Parallel.mix t o 0 0 (run p 0 0) (run q 0 0) = (0 : BitVec k)
        rw [zero,zero]
        fin_cases t <;> exact zero o
  · exact two_single hk d single (hx.single.unary (run o c))

private theorem free_chain (hk : 3 ≤ k) (d : Bool) (p o : Bin) (i : Fin m)
    (hs : Safe (combine o (Mask (k := k) p i) secondInput)) :
    TwoLeft d (Extend (Extend (Free Raw) (Mask p i))
      (combine o (Mask (k := k) p i) secondInput)) := by
  obtain ⟨q,hq⟩ := inverse_mask (k := k) p (safe_chain (by omega) p o i hs)
  let e : Change k m m := fun a _ r => Function.update r i (run q a (r i))
  have he : Covers e := by
    intro a b r
    exact ⟨Function.update r i (run p a (r i)), by simp [e,(hq a (r i)).2]⟩
  have mask : pull e (Mask p i) = fun _ _ r => r i := by
    funext a b r
    simp [pull,Mask,e,(hq a (r i)).1]
  apply (free_both hk d q (rev o) i i).pull he
  rintro z ((((rfl | rfl | ⟨j,rfl⟩) | ⟨c,rfl⟩) | rfl) | rfl)
  · exact .inl (.inl (.inl rfl))
  · exact .inl (.inl (.inr (.inl rfl)))
  · left
    by_cases hj : j = i
    · subst j
      exact .inr (.inl (by funext a b r; simp [pull,Mask,e]))
    · exact .inl (.inr (.inr ⟨j,by funext a b r; simp [pull,e,hj]⟩))
  · exact .inr ⟨c,rfl⟩
  · exact .inl (.inl (.inr (.inr ⟨i,mask⟩)))
  · refine .inl (.inr (.inr ?_))
    funext a b r
    change run o (pull e (Mask p i) a b r) b = run (rev o) b (r i)
    rw [mask,run_rev]

private theorem free_flip (h : Free Raw f) : Free Raw (flip f) := by
  rcases h with h | ⟨c,rfl⟩
  · exact .inl h.flipArgs
  · exact .inr ⟨c,rfl⟩

private theorem free_early (h : Free Raw f) : Fixed f ∨ f = secondInput := by
  rcases h with h | ⟨c,rfl⟩
  · exact raw_early h
  · exact .inl fun _ _ _ => rfl

private theorem free_mask (hk : 3 ≤ k) (d : Bool) (p : Bin) (i : Fin m)
    (hv : Step (Extend (Free Raw) (Mask p i)) v) (hs : Safe v) :
    TwoLeft d (Extend (Extend (Free Raw) (Mask p i)) v) := by
  let P := Extend (Free Raw) (Mask (k := k) p i)
  let C (z : Val k m) := Safe z → TwoLeft d (Extend P z)
  have plain {z : Val k m} (h : Plain z) : C z := by
    intro _
    apply ready_two hk
    rcases h with h | h
    · left
      rintro _ ((hx | rfl) | rfl)
      · exact free_early hx
      · exact .inl fun _ _ _ => rfl
      · exact .inl h
    · right
      rintro _ (((hx | ⟨c,rfl⟩) | rfl) | rfl)
      · exact raw_basic hx
      · exact .inr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
      · exact .inl (mask_basic p i)
      · exact .inr h
  have early (x) (hx : P x) : Fixed x ∨ x = secondInput := by
    rcases hx with hx | rfl
    · exact free_early hx
    · exact .inl fun _ _ _ => rfl
  have second (o : Bin) (x) (hx : P x) : C (combine o x secondInput) := by
    rcases hx with ((rfl | rfl | ⟨j,rfl⟩) | ⟨c,rfl⟩) | rfl
    · intro h
      exact plain (Simple.plain (.inl ⟨fun _ _ _ => rfl,h.single (fun _ _ _ => rfl)⟩)) h
    · exact plain (.inr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩)
    · intro _
      apply (free_both hk d p (rev o) i j).mono
      rintro _ ((h | rfl) | rfl)
      · exact h.map (fun _ h => .inl h)
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr (combine_rev o _ _)))
    · exact plain (.inr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩)
    · exact fun h => free_chain hk d p o i h
  revert hs
  refine hv.casesOp (C := C) ?_ ?_ ?_
  · exact fun _ => plain (.inl fun _ _ _ => rfl)
  · intro x hx u
    rcases early _ hx with h | rfl
    · exact plain (.inl fun a b r => congrArg u (h a b r))
    · exact plain (.inr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩)
  · intro o x y hx hy
    rcases early _ hy with ey | rfl
    · rcases early _ hx with ex | rfl
      · exact plain (.inl fun a b r => congrArg₂ (run o) (ex a b r) (ey a b r))
      · rw [combine_rev]
        exact second _ y hy
    · exact second o x hx

private theorem free_two (hk : 3 ≤ k) (d : Bool) (hf : Step (Free Raw) f) (sf : Safe f)
    (hv : Step (Extend (Free Raw) f) v) (sv : Safe v) :
    TwoLeft d (Extend (Extend (Free Raw) f) v) := by
  have perm {z y : Val k m} (hz : First z) (hy : Step (Free Raw) y) (sy : Safe y)
      (h : ¬Simple z) : TwoLeft d (Extend (Extend (Free Raw) y) z) := by
    rcases hz with he | ⟨p,i,rfl⟩ | ⟨p,i,he⟩
    · exact (h he).elim
    · apply (free_mask hk d p i (hy.map fun _ h => .inl h) sy).mono
      rintro _ ((h | rfl) | rfl)
      · exact .inl (.inl h)
      · exact .inr rfl
      · exact .inl (.inr rfl)
    · apply (free_mask hk d p i (hy.flipArgs fun _ h => .inl (free_flip h))
        sy.flipArgs).flipArgs
      rintro _ ((h | rfl) | rfl)
      · exact .inl (.inl (free_flip h))
      · exact .inr rfl
      · exact .inl (.inr he)
  rcases free_first hf sf with hs | ⟨p,i,rfl⟩ | ⟨p,i,he⟩
  case inr.inl => exact free_mask hk d p i hv sv
  case inr.inr =>
    have hp (x : Val k m) (hx : Extend (Free Raw) f x) :
        Extend (Free Raw) (Mask p i) (flip x) :=
      hx.imp free_flip (fun e => (congrArg flip e).trans he)
    apply (free_mask hk d p i (hv.flipArgs hp) sv.flipArgs).flipArgs
    exact fun x hx => hx.imp (hp x) (congrArg flip)
  have base (x) (hx : Extend (Free Raw) f x) : Simple x := by
    rcases hx with (hx | ⟨c,rfl⟩) | rfl
    · exact hx.simple
    · exact .inr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    · exact hs
  by_cases he : Simple v
  · have all (x) (hx : Extend (Extend (Free Raw) f) v x) : Simple x :=
      hx.elim (base x) fun e => e.symm ▸ he
    intro u hu su
    exact two_single hk d (fun _ h => (all _ h).single) (simple_step (hu.map all) su)
  have same {z : Val k m} (h : Fixed f ∧ Fixed z ∨ Fixed (flip f) ∧ Fixed (flip z)) :
      TwoLeft d (Extend (Extend (Free Raw) f) z) := by
    let E (x : Val k m) := Fixed x ∨ x = secondInput
    have solved : TwoLeft d E := ready_two hk d (.inl fun _ h => h)
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply solved.mono
      rintro x ((h | rfl) | rfl)
      · exact free_early h
      · exact .inl ha
      · exact .inl hb
    · apply solved.flipArgs
      rintro x ((h | rfl) | rfl)
      · exact free_early (free_flip h)
      · exact .inl ha
      · exact .inl hb
  have newer (o : Bin) (x : Val k m) (hx : Extend (Free Raw) f x)
      (h : ¬Simple (combine o f x)) (s : Safe (combine o f x)) :
      TwoLeft d (Extend (Extend (Free Raw) f) (combine o f x)) := by
    apply same
    rcases hs with ⟨hd,ha⟩ | ⟨hl,hr⟩
    · rcases base _ hx with ⟨hd',_⟩ | ⟨hl,hr⟩
      · have det : Det (combine o f x) :=
          fun a b r => congrArg₂ (run o) (hd a b r) (hd' a b r)
        exact (h (.inl ⟨det,s.single det⟩)).elim
      · rcases ha with ha | ha
        · exact .inl ⟨ha,fun a b r => congrArg₂ (run o) (ha a b r) (hl a b r)⟩
        · exact .inr ⟨ha,fun a b r => congrArg₂ (run o) (ha a b r) (hr a b r)⟩
    · rcases (base _ hx).single with ha | ha
      · exact .inl ⟨hl,fun a b r => congrArg₂ (run o) (hl a b r) (ha a b r)⟩
      · exact .inr ⟨hr,fun a b r => congrArg₂ (run o) (hr a b r) (ha a b r)⟩
  revert he
  revert sv
  refine hv.casesOp (C := fun z => Safe z → ¬Simple z →
    TwoLeft d (Extend (Extend (Free Raw) f) z)) ?_ ?_ ?_
  · exact fun _ _ h => (h (.inr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩)).elim
  · intro x hx u _ h
    exfalso
    apply h
    rcases base _ hx with ⟨hd,ha⟩ | ⟨hl,hr⟩
    · exact .inl ⟨fun a b r => congrArg u (hd a b r),ha.unary u⟩
    · exact .inr ⟨fun a b r => congrArg u (hl a b r),fun a b r => congrArg u (hr a b r)⟩
  · intro o x y hx hy s h
    rcases hx with hx | rfl
    · rcases hy with hy | rfl
      · exact perm (free_first (.binary o hx hy) s) hf sf h
      · rw [combine_rev] at s h ⊢
        exact newer _ x (.inl hx) h s
    · exact newer _ _ hy h s

private inductive Active (k m : ℕ) : ℕ → (Val k m → Prop) → Prop
  | empty : Active k m 0 (Free Raw)
  | add {g P x} (prev : Active k m g P) (step : Step P x) (safe : Safe x) :
      Active k m (g+1) (Extend P x)

private theorem Active.base {P} (h : Active k m g P) (x) (hx : Free Raw x) : P x := by
  induction h with
  | empty => exact hx
  | add _ _ _ ih => exact .inl ih

private theorem Active.pad {P} (h : Active k m g P) {t : ℕ} (ht : g ≤ t) :
    ∃ Q, Active k m t Q ∧ ∀ x, P x → Q x := by
  induction ht with
  | refl => exact ⟨P,h,fun _ hx => hx⟩
  | step _ ih =>
    obtain ⟨Q,hq,hi⟩ := ih
    have z := hq.base (fun _ _ _ => 0) (.inr ⟨0,rfl⟩)
    exact ⟨_,hq.add (.copy z) (.inl fun _ _ r _ => ⟨r,rfl⟩),fun x hx => .inl (hi x hx)⟩

private theorem inactive {P} (hp : Active k m g P) (o : WordOp k) (ho : activeOp o = false)
    (args : Fin ((wordSignature k).Arity o) → Val k m) (h : ∀ i, P (args i)) :
    P (fun a b r => wordInterp k o (fun i => args i a b r)) := by
  have z (c) := hp.base (fun _ _ _ => c) (.inr ⟨c,rfl⟩)
  cases o <;> simp only [activeOp,decide_eq_false_iff_not,Bool.true_eq_false] at ho
  · exact z _
  · rename_i j
    rcases show j = 0 ∨ k ≤ j by omega with rfl | hj
    · simpa [wordInterp] using h 0
    · simpa [wordInterp,BitVec.shiftLeft_eq_zero hj] using z 0
  · rename_i j
    rcases show j = 0 ∨ k ≤ j by omega with rfl | hj
    · simpa [wordInterp] using h 0
    · simpa [wordInterp,BitVec.ushiftRight_eq_zero hj] using z 0

private theorem active_trace (p : Program (wordSignature k) n g) (z : Fin n → Val k m)
    (hz : ∀ i, Raw (z i)) (hs : ∀ w, Safe (traceFn p z w)) :
    ∃ P, Active k m (countOps p activeOp) P ∧ ∀ w, P (traceFn p z w) := by
  induction p with
  | empty =>
    refine ⟨_,.empty,?_⟩
    rintro (i | j)
    · exact .inl (hz i)
    · exact j.elim0
  | @gate g p l ih =>
    have prior (w : Wire n g) : traceFn (p.gate l) z w.castSucc = traceFn p z w := by
      funext a b r
      exact Program.trace_gate_castSucc _ _ _ _ _
    obtain ⟨P,hp,hw⟩ := ih fun w => (prior w) ▸ hs w.castSucc
    have e : traceFn (p.gate l) z (.gate (Fin.last g)) =
        (fun a b r => wordInterp k l.op (fun i => traceFn p z (l.wires i) a b r)) := by
      funext a b r
      exact Program.eval_gate_last _ _ _ _
    rw [countOps_gate]
    cases ho : activeOp l.op with
    | false =>
      refine ⟨P,hp,fun w => ?_⟩
      induction w using Wire.lastCases with
      | castSucc w => exact (prior w).symm ▸ hw w
      | last =>
        rw [e]
        exact inactive hp _ ho (fun i => traceFn p z (l.wires i)) (fun i => hw _)
    | true =>
      have step : Step P (traceFn (p.gate l) z (.gate (Fin.last g))) := by
        rw [e]
        exact gate_step l.op (fun i => traceFn p z (l.wires i)) (fun i => hw _)
      refine ⟨_,hp.add step (hs _),fun w => ?_⟩
      induction w using Wire.lastCases with
      | castSucc w => exact .inl ((prior w).symm ▸ hw w)
      | last => exact .inr rfl

private theorem active_bound (hk : 3 ≤ k) (d : Bool) (c : A2BCircuit k) (hw : c.WellFormed)
    (hc : ∀ x r, join d ((c.toGadget (wordInterp k)).output x r 0 0)
      ((c.toGadget (wordInterp k)).output x r 0 1) = join (!d) (x 0 0) (x 0 1))
    (h : IsPINI (c.toGadget (wordInterp k)) 1) : 5 ≤ c.countOps activeOp := by
  by_contra hn
  obtain ⟨w,ew⟩ := Option.isSome_iff_exists.mp (hw 0 0)
  obtain ⟨v,ev⟩ := Option.isSome_iff_exists.mp (hw 0 1)
  have hs := safe_trace c h
  obtain ⟨_,hp,hwires⟩ := active_trace c.program (input c) (raw_input c) hs
  obtain ⟨_,hq,hi⟩ := hp.pad (show c.countOps activeOp ≤ 4 by omega)
  have hf := hi _ (hwires w)
  have hv := hi _ (hwires v)
  have he : Pair d (traceFn c.program (input c) w) (traceFn c.program (input c) v) := by
    refine ⟨?_,hs w,hs v⟩
    intro a b r
    have e := hc (fun _ => ![a,b]) r
    simp only [Gadget.output_apply,MaskedCircuit.toGadget_out,ew,ev] at e
    exact e
  cases hq with
  | add h₃ h₄ _ =>
    cases h₃ with
    | add h₂ hz sz =>
      cases h₂ with
      | add h₁ hy sy =>
        cases h₁ with
        | add h₀ hx sx =>
          cases h₀
          have ex := free_two hk d hx sx hy sy hz sz
          rcases hf with hf | hf <;> rcases hv with hv | hv
          · exact ex (.copy hf) hv he
          · rw [hv] at he
            exact ex h₄ hf he.symm
          · rw [hf] at he
            exact ex h₄ hv he
          · rw [hf,hv] at he
            exact he.distinct (by omega)

/-- A two-share 1-PINI B2A needs five active gates even with free constants. -/
theorem five_le_active_b2a (hk : 3 ≤ k) {c : A2BCircuit k} (h : PINIConv.IsPINIB2A c) :
    5 ≤ c.countOps activeOp := by
  refine active_bound hk false c h.1 ?_ h.2.2
  intro x r
  have e := h.2.1 x r 0
  simp only [xorEncoding,addEncoding,xorSum_two,Fin.sum_univ_two] at e
  exact e

/-- A two-share 1-PINI A2B needs five active gates even with free constants. -/
theorem five_le_active_a2b (hk : 3 ≤ k) {c : A2BCircuit k} (h : PINIConv.IsPINIA2B c) :
    5 ≤ c.countOps activeOp :=
  active_bound hk true c h.1 (A2BCircuit.out_xor_out h.2.1) h.2.2

end Masking.PINILimits
