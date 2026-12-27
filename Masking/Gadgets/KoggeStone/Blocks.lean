/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.KoggeStone.Build
public import Masking.Gadgets.KoggeStone.Circuit
public import Masking.Gadgets.KoggeStone.Track

/-!
# The parts of the conversion with the Kogge-Stone recursion

Each lemma of this file runs one part of `Masking.ksA2BBody`. It gives the values of the results and
the cost: the number of gates, and the number of gates that are not XOR-affine.

The proof maintains `Masking.KS.Good` (each wire is one-share masked) for all gates before the last
XOR gate. The last XOR gate is different. Its value is `(a + b) ⊕ b`. For two or more bits this
value depends on the two shares, and it is not one-share masked. `Masking.KS.run_final` gives the
value of this wire with the output equation. `Masking.KS.isProbingSecure_of_wires` has a separate
case for it.
-/

@[expose] public section

namespace Masking.KS

open Cslib.Circuits
open BuildM (bind_eq)

variable {k : ℕ}

private theorem shift_eq (x s t : BitVec k) :
    (x ^^^ s) ^^^ t ^^^ s = x ^^^ t := by
  ext i hi
  simp only [BitVec.getElem_xor]
  cases x[i] <;> cases s[i] <;> cases t[i] <;> rfl

private theorem and_eq (x y s t u : BitVec k) :
    (((x ^^^ s) &&& (y ^^^ t)) ^^^ ((x ^^^ s) &&& t) ^^^ (s &&& (y ^^^ t)) ^^^ u) ^^^ (s &&& t) =
      (x &&& y) ^^^ u := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases x[i] <;> cases y[i] <;> cases s[i] <;> cases t[i] <;> cases u[i] <;> rfl

private theorem xor_right (x y z : BitVec k) : x ^^^ y ^^^ z = x ^^^ z ^^^ y := by
  rw [BitVec.xor_assoc, BitVec.xor_comm y z, ← BitVec.xor_assoc]

private theorem xor_cancel (x u : BitVec k) : x ^^^ u ^^^ u = x := by
  rw [BitVec.xor_assoc]
  simp

/-- The secure shift: values and cost. -/
theorem run_shift {z : St k} (hz : Good z) {i : WireId} (j : ℕ)
    {X : BitVec k → BitVec k → BitVec k} (hi : Has z i (fun a b s _ _ => X a b ^^^ s)) :
    ∃ o z', ksSecShift i 2 3 j z = (o, z') ∧ Word.Step z z' 4 0 0 ∧ Good z' ∧
      Has z' o (fun a b _ t _ => X a b <<< j ^^^ t) := by
  obtain ⟨z₁, e₁, h₁, g₁, v₁⟩ := hz.shl hi j (fun a b s _ _ => (X a b ^^^ s) <<< j)
    (fun _ _ _ _ _ => rfl) (.first (fun _ p => p <<< j) X)
  obtain ⟨z₂, e₂, h₂, g₂, v₂⟩ := g₁.xor (has_t z₁) v₁
    (fun a b s t _ => (X a b <<< j ^^^ s <<< j) ^^^ t)
    (fun _ _ _ _ _ => by rw [BitVec.xor_comm, BitVec.shiftLeft_xor_distrib])
    (.second fun a b s => X a b <<< j ^^^ s <<< j)
  obtain ⟨z₃, e₃, h₃, g₃, v₃⟩ := g₂.shl (has_s z₂) j (fun _ _ s _ _ => s <<< j)
    (fun _ _ _ _ _ => rfl) (.plain_left (fun _ s _ _ => s <<< j))
  obtain ⟨z₄, e₄, h₄, g₄, v₄⟩ := g₃.xor (v₂.mono h₃) v₃ (fun a b _ t _ => X a b <<< j ^^^ t)
    (fun _ _ _ _ _ => shift_eq _ _ _) (.second fun a b _ => X a b <<< j)
  refine ⟨_, z₄, ?_, ((h₁.trans h₂).trans h₃).trans h₄, g₄, v₄⟩
  exact bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ e₄

/-- The secure AND: values and cost. -/
theorem run_and {z : St k} (hz : Good z) {i j : WireId} {X Y : BitVec k → BitVec k → BitVec k}
    (hi : Has z i (fun a b s _ _ => X a b ^^^ s)) (hj : Has z j (fun a b _ t _ => Y a b ^^^ t)) :
    ∃ o z', ksSecAnd i j 2 3 4 z = (o, z') ∧ Word.Step z z' 8 0 4 ∧ Good z' ∧
      Has z' o (fun a b _ _ u => (X a b &&& Y a b) ^^^ u) := by
  obtain ⟨z₁, e₁, h₁, g₁, v₁⟩ := hz.and hi hj (fun a b s t _ => (X a b ^^^ s) &&& (Y a b ^^^ t))
    (fun _ _ _ _ _ => rfl) (.pair (· &&& ·) X Y)
  obtain ⟨z₂, e₂, h₂, g₂, v₂⟩ := g₁.xor (has_u z₁) v₁
    (fun a b s t u => ((X a b ^^^ s) &&& (Y a b ^^^ t)) ^^^ u)
    (fun _ _ _ _ _ => BitVec.xor_comm _ _) (.third fun a b s t => (X a b ^^^ s) &&& (Y a b ^^^ t))
  have i₂ := hi.mono (h₁.trans h₂)
  have j₂ := hj.mono (h₁.trans h₂)
  obtain ⟨z₃, e₃, h₃, g₃, v₃⟩ := g₂.and i₂ (has_t z₂) (fun a b s t _ => (X a b ^^^ s) &&& t)
    (fun _ _ _ _ _ => rfl)
    ⟨fun _ p q _ => p &&& q, X, fun _ _ _ => 0, fun _ _ _ _ => 0, .inl fun _ _ _ _ _ => by simp⟩
  obtain ⟨z₄, e₄, h₄, g₄, v₄⟩ := g₃.xor (v₂.mono h₃) v₃
    (fun a b s t u => ((X a b ^^^ s) &&& (Y a b ^^^ t)) ^^^ ((X a b ^^^ s) &&& t) ^^^ u)
    (fun _ _ _ _ _ => xor_right _ _ _)
    (.third fun a b s t => ((X a b ^^^ s) &&& (Y a b ^^^ t)) ^^^ ((X a b ^^^ s) &&& t))
  obtain ⟨z₅, e₅, h₅, g₅, v₅⟩ := g₄.and (has_s z₄) (j₂.mono (h₃.trans h₄))
    (fun a b s t _ => s &&& (Y a b ^^^ t)) (fun _ _ _ _ _ => rfl)
    ⟨fun _ p q _ => p &&& q, fun _ _ => 0, fun a b _ => Y a b, fun _ _ _ _ => 0,
      .inl fun _ _ _ _ _ => by simp⟩
  obtain ⟨z₆, e₆, h₆, g₆, v₆⟩ := g₅.xor (v₄.mono h₅) v₅
    (fun a b s t u => ((X a b ^^^ s) &&& (Y a b ^^^ t)) ^^^ ((X a b ^^^ s) &&& t) ^^^
      (s &&& (Y a b ^^^ t)) ^^^ u)
    (fun _ _ _ _ _ => xor_right _ _ _)
    (.third fun a b s t => ((X a b ^^^ s) &&& (Y a b ^^^ t)) ^^^ ((X a b ^^^ s) &&& t) ^^^
      (s &&& (Y a b ^^^ t)))
  obtain ⟨z₇, e₇, h₇, g₇, v₇⟩ := g₆.and (has_s z₆) (has_t z₆) (fun _ _ s t _ => s &&& t)
    (fun _ _ _ _ _ => rfl) (.plain_left (fun _ s t _ => s &&& t))
  obtain ⟨z₈, e₈, h₈, g₈, v₈⟩ := g₇.xor (v₆.mono h₇) v₇
    (fun a b _ _ u => (X a b &&& Y a b) ^^^ u) (fun _ _ _ _ _ => and_eq _ _ _ _ _)
    (.third fun a b _ _ => X a b &&& Y a b)
  refine ⟨_, z₈, ?_,
    ((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).trans h₈, g₈, v₈⟩
  exact bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ <| bind_eq e₆ <|
    bind_eq e₇ e₈

/-- The secure XOR: values and cost. -/
theorem run_xor {z : St k} (hz : Good z) {i j : WireId} {X Y : BitVec k → BitVec k → BitVec k}
    (hi : Has z i (fun a b s _ _ => X a b ^^^ s)) (hj : Has z j (fun a b _ _ u => Y a b ^^^ u)) :
    ∃ o z', ksSecXor i j 4 z = (o, z') ∧ Word.Step z z' 2 0 0 ∧ Good z' ∧
      Has z' o (fun a b s _ _ => (X a b ^^^ Y a b) ^^^ s) := by
  obtain ⟨z₁, e₁, h₁, g₁, v₁⟩ := hz.xor hi hj (fun a b s _ u => (X a b ^^^ Y a b ^^^ s) ^^^ u)
    (fun _ _ _ _ _ => by rw [← BitVec.xor_assoc, xor_right (X _ _)])
    (.third fun a b s _ => X a b ^^^ Y a b ^^^ s)
  obtain ⟨z₂, e₂, h₂, g₂, v₂⟩ := g₁.xor v₁ (has_u z₁) (fun a b s _ _ => (X a b ^^^ Y a b) ^^^ s)
    (fun _ _ _ _ _ => xor_cancel _ _) (.first (fun _ p => p) (fun a b => X a b ^^^ Y a b))
  refine ⟨_, z₂, ?_, h₁.trans h₂, g₂, v₂⟩
  exact bind_eq e₁ e₂

/-- The two gates that change the mask of the propagate word from `u` to `s`. -/
theorem run_remask {z : St k} (hz : Good z) {i : WireId} {X : BitVec k → BitVec k → BitVec k}
    (hi : Has z i (fun a b _ _ u => X a b ^^^ u)) :
    ∃ o o' z' z'', Word.xor i 2 z = (o, z') ∧ Word.xor o 4 z' = (o', z'') ∧
      Word.Step z z'' 2 0 0 ∧ Good z'' ∧ Has z'' o' (fun a b s _ _ => X a b ^^^ s) := by
  obtain ⟨z₁, e₁, h₁, g₁, v₁⟩ := hz.xor hi (has_s z) (fun a b s _ u => (X a b ^^^ s) ^^^ u)
    (fun _ _ _ _ _ => xor_right _ _ _) (.third fun a b s _ => X a b ^^^ s)
  obtain ⟨z₂, e₂, h₂, g₂, v₂⟩ := g₁.xor v₁ (has_u z₁) (fun a b s _ _ => X a b ^^^ s)
    (fun _ _ _ _ _ => xor_cancel _ _) (.first (fun _ p => p) X)
  exact ⟨_, _, z₁, z₂, e₁, e₂, h₁.trans h₂, g₂, v₂⟩

private theorem mask_eq (a b s t : BitVec k) :
    s ^^^ ((a ^^^ t) &&& b) = ((a &&& b) ^^^ s) ^^^ (t &&& b) := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> cases s[i] <;> cases t[i] <;> rfl

/-- The first part: values and cost. -/
theorem run_init {z : St k} (hz : Good z) :
    ∃ o z', ksInit 0 1 2 3 z = (o, z') ∧ Word.Step z z' 7 0 2 ∧ Good z' ∧
      Has z' o.1 (fun a b s _ _ => ksP a b 0 ^^^ s) ∧
      Has z' o.2 (fun a b s _ _ => ksG a b 0 ^^^ s) := by
  obtain ⟨z₁, e₁, h₁, g₁, v₁⟩ := hz.xor (has_a z) (has_s z) (fun a _ s _ _ => a ^^^ s)
    (fun _ _ _ _ _ => rfl) (.plain_left fun a s _ _ => a ^^^ s)
  obtain ⟨z₂, e₂, h₂, g₂, v₂⟩ := g₁.xor v₁ (has_b z₁) (fun a b s _ _ => ksP a b 0 ^^^ s)
    (fun _ _ _ _ _ => xor_right _ _ _) (.first (fun _ p => p) fun a b => ksP a b 0)
  obtain ⟨z₃, e₃, h₃, g₃, v₃⟩ := g₂.xor (has_a z₂) (has_t z₂) (fun a _ _ t _ => a ^^^ t)
    (fun _ _ _ _ _ => rfl) (.plain_left fun a _ t _ => a ^^^ t)
  obtain ⟨z₄, e₄, h₄, g₄, v₄⟩ := g₃.and v₃ (has_b z₃) (fun a b _ t _ => (a ^^^ t) &&& b)
    (fun _ _ _ _ _ => rfl)
    ⟨fun b _ q _ => q &&& b, fun _ _ => 0, fun a _ _ => a, fun _ _ _ _ => 0,
      .inr fun _ _ _ _ _ => rfl⟩
  obtain ⟨z₅, e₅, h₅, g₅, v₅⟩ := g₄.xor (has_s z₄) v₄
    (fun a b s t _ => ((a &&& b) ^^^ s) ^^^ (t &&& b)) (fun _ _ _ _ _ => mask_eq _ _ _ _)
    ⟨fun b p q _ => p ^^^ (q &&& b), fun a b => a &&& b, fun _ _ _ => 0, fun _ _ _ _ => 0,
      .inr fun a b s t u => by simp⟩
  obtain ⟨z₆, e₆, h₆, g₆, v₆⟩ := g₅.and (has_t z₅) (has_b z₅) (fun _ b _ t _ => t &&& b)
    (fun _ _ _ _ _ => rfl) (.plain_right fun b _ t _ => t &&& b)
  obtain ⟨z₇, e₇, h₇, g₇, v₇⟩ := g₆.xor (v₅.mono h₆) v₆ (fun a b s _ _ => ksG a b 0 ^^^ s)
    (fun _ _ _ _ _ => xor_cancel _ _) (.first (fun _ p => p) fun a b => ksG a b 0)
  have h₃₇ := (((h₃.trans h₄).trans h₅).trans h₆).trans h₇
  refine ⟨(_, _), z₇, ?_, (h₁.trans h₂).trans h₃₇, g₇, v₂.mono h₃₇, v₇⟩
  exact bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ <| bind_eq e₆ <|
    bind_eq e₇ rfl

/-- One step: values and cost. The words `P` and `G` are arbitrary functions of the shares. -/
theorem run_step {z : St k} (hz : Good z) {p g : WireId} (j : ℕ)
    {P G : BitVec k → BitVec k → BitVec k}
    (hp : Has z p (fun a b s _ _ => P a b ^^^ s)) (hg : Has z g (fun a b s _ _ => G a b ^^^ s)) :
    ∃ o z', ksStep 2 3 4 p g j z = (o, z') ∧ Word.Step z z' 28 0 8 ∧ Good z' ∧
      Has z' o.1 (fun a b s _ _ => (P a b &&& P a b <<< j) ^^^ s) ∧
      Has z' o.2 (fun a b s _ _ => (G a b ^^^ (P a b &&& G a b <<< j)) ^^^ s) := by
  obtain ⟨o₁, z₁, e₁, h₁, g₁, v₁⟩ := run_shift hz j hg
  obtain ⟨o₂, z₂, e₂, h₂, g₂, v₂⟩ := run_and g₁ (hp.mono h₁) v₁
  have h₁₂ := h₁.trans h₂
  obtain ⟨o₃, z₃, e₃, h₃, g₃, v₃⟩ := run_xor g₂ (hg.mono h₁₂) v₂
  have h₁₃ := h₁₂.trans h₃
  obtain ⟨o₄, z₄, e₄, h₄, g₄, v₄⟩ := run_shift g₃ j (hp.mono h₁₃)
  have h₁₄ := h₁₃.trans h₄
  obtain ⟨o₅, z₅, e₅, h₅, g₅, v₅⟩ := run_and g₄ (hp.mono h₁₄) v₄
  obtain ⟨o₆, o₇, z₆, z₇, e₆, e₇, h₇, g₇, v₇⟩ := run_remask g₅ v₅
  have h₃₇ := (h₄.trans h₅).trans h₇
  refine ⟨(o₇, o₃), z₇, ?_, h₁₃.trans h₃₇, g₇, v₇, v₃.mono h₃₇⟩
  exact bind_eq e₁ <| bind_eq e₂ <| bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ <| bind_eq e₆ <|
    bind_eq e₇ rfl

/-- The loop: values and cost. -/
theorem run_loop (m i : ℕ) {z : St k} (hz : Good z) {pg : WireId × WireId}
    (hp : Has z pg.1 (fun a b s _ _ => ksP a b i ^^^ s))
    (hg : Has z pg.2 (fun a b s _ _ => ksG a b i ^^^ s)) :
    ∃ o z', ksLoop 2 3 4 m i pg z = (o, z') ∧ Word.Step z z' (28 * m) 0 (8 * m) ∧ Good z' ∧
      Has z' o.1 (fun a b s _ _ => ksP a b (i + m) ^^^ s) ∧
      Has z' o.2 (fun a b s _ _ => ksG a b (i + m) ^^^ s) := by
  induction m generalizing i z pg with
  | zero => exact ⟨pg, z, rfl, .refl _, hz, hp, hg⟩
  | succ m ih =>
    obtain ⟨o₁, z₁, e₁, h₁, g₁, vp₁, vg₁⟩ := run_step hz (2 ^ i) hp hg
    obtain ⟨o, z', e, h, hg', vp, vg⟩ := ih (i + 1) g₁ (pg := o₁)
      (by simpa only [ksP] using vp₁) (by simpa only [ksG] using vg₁)
    refine ⟨o, z', ?_, (h₁.trans h).cast (by omega) rfl (by omega), hg', ?_, ?_⟩
    · exact bind_eq e₁ e
    · simpa only [Nat.add_right_comm i 1 m, Nat.add_assoc] using vp
    · simpa only [Nat.add_right_comm i 1 m, Nat.add_assoc] using vg

private theorem out_eq (a b g s : BitVec k) (h : a + b = a ^^^ b ^^^ (g <<< 1)) :
    a ^^^ (g ^^^ s) <<< 1 ^^^ s <<< 1 = (a + b) ^^^ b := by
  rw [h, BitVec.shiftLeft_xor_distrib, ← BitVec.xor_assoc, xor_cancel, xor_right a b,
    xor_cancel]

/-- The last part. The words `p` and `g` are the words after `n` steps, and `n + 1` steps are
sufficient. The proof maintains `Good` for all gates before the last XOR gate. The output equation
gives the value `(a + b) ⊕ b` of the last XOR gate. Thus the statement about the wires is a
disjunction. -/
theorem run_final (n : ℕ) (hn : k ≤ 2 ^ (n + 1) + 1) {z : St k} (hz : Good z) {p g : WireId}
    (hp : Has z p (fun a b s _ _ => ksP a b n ^^^ s))
    (hg : Has z g (fun a b s _ _ => ksG a b n ^^^ s)) :
    ∃ o z', ksFinal 0 2 3 4 p g (2 ^ n) z = (o, z') ∧ Word.Step z z' 18 0 4 ∧
      Has z' o (fun a b _ _ _ => (a + b) ^^^ b) ∧
      ∀ i < 1 * 2 + 3 + z'.size,
        OneShare (fun a b s t u => Word.valAt z' (vec a b s t u) i) ∨
        ∀ a b s t u, Word.valAt z' (vec a b s t u) i = (a + b) ^^^ b := by
  obtain ⟨o₃, z₃, e₃, h₃, g₃, v₃⟩ := run_shift hz (2 ^ n) hg
  obtain ⟨o₄, z₄, e₄, h₄, g₄, v₄⟩ := run_and g₃ (hp.mono h₃) v₃
  obtain ⟨o₅, z₅, e₅, h₅, g₅, v₅⟩ := run_xor g₄ (hg.mono (h₃.trans h₄)) v₄
  replace v₅ : Has z₅ o₅ (fun a b s _ _ => ksG a b (n + 1) ^^^ s) := v₅
  obtain ⟨z₆, e₆, h₆, g₆, v₆⟩ := g₅.shl v₅ 1 (fun a b s _ _ => (ksG a b (n + 1) ^^^ s) <<< 1)
    (fun _ _ _ _ _ => rfl) (.first (fun _ p => p <<< 1) fun a b => ksG a b (n + 1))
  obtain ⟨z₇, e₇, h₇, g₇, v₇⟩ := g₆.xor (has_a z₆) v₆
    (fun a b s _ _ => a ^^^ (ksG a b (n + 1) ^^^ s) <<< 1) (fun _ _ _ _ _ => rfl)
    (.first (fun a p => a ^^^ p <<< 1) fun a b => ksG a b (n + 1))
  obtain ⟨z₈, e₈, h₈, g₈, v₈⟩ := g₇.shl (has_s z₇) 1 (fun _ _ s _ _ => s <<< 1)
    (fun _ _ _ _ _ => rfl) (.plain_left fun _ s _ _ => s <<< 1)
  have v₇' := v₇.mono h₈
  obtain ⟨z₉, e₉, h₉, hw⟩ := Word.run_xor z₈ v₇'.lt v₈.lt
  have hx (a b s t u : BitVec k) :
      Word.valAt z₉ (vec a b s t u) (1 * 2 + 3 + z₈.size) = (a + b) ^^^ b := by
    rw [hw, v₇'.val, v₈.val]
    exact out_eq a b _ s (add_eq_xor_ksG a b (n + 1) hn)
  refine ⟨_, z₉, ?_, (((((h₃.trans h₄).trans h₅).trans h₆).trans h₇).trans h₈).trans h₉,
    ⟨h₉.last, hx⟩, fun i hi => ?_⟩
  · exact bind_eq e₃ <| bind_eq e₄ <| bind_eq e₅ <| bind_eq e₆ <| bind_eq e₇ <| bind_eq e₈ e₉
  · rw [h₉.size] at hi
    by_cases he : i < 1 * 2 + 3 + z₈.size
    · left
      simpa only [h₉.old _ _ he] using g₈ i he
    · right
      rw [show i = 1 * 2 + 3 + z₈.size by omega]
      exact hx

end Masking.KS
