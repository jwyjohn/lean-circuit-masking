/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Gates
public import Masking.Explore.PINILimits.TwoBits
public import Masking.Security.MixedPINI.Conversions
import Mathlib.Tactic.FinCases

/-!
# Four gates for two-share PINI conversions

We track the functions of the two input shares and the random tape on all wires.
After two gates, either one share still occurs only in deterministic functions of
itself, or the two gates have one of two binary forms. The first case allows an
arbitrary deterministic transformation of that share, including a right shift.
In the second case we test correctness on tapes with all coordinates equal.
Only the last gate can shift. A positive shift cannot give a surjective output.
All remaining operations commute with taking the low two bits.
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

end Masking.PINILimits
