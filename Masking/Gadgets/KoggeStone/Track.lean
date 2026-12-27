/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution
public import Masking.Security.Relations

/-!
# Tracking the wires of a first-order conversion with three random words

The circuits of this file have one arithmetic sharing `(a, b)` and three random words `s, t, u`.
The value of a wire is a function of these five words.

A wire is *one-share masked* when its value is a function of one input share and of the three
words `c ⊕ s`, `d ⊕ t`, `e ⊕ u`. The word `c` can use the two shares. The word `d` can use `s`
also. The word `e` can use `s` and `t` also. For fixed shares, the map from `(s, t, u)` to the
three words is a permutation. Thus the wire is simulatable from one input share.

## Main definitions

* `Masking.KS.OneShare`: the property of a wire value.
* `Masking.KS.Good`: each wire of a program is one-share masked.
* `Masking.KS.Has`: a wire exists and has a given value.

## Main statements

* `Masking.KS.OneShare.sameDist`: the simulation from one share.
* `Masking.KS.isProbingSecure_of_wires`: if each wire is one-share masked or has the value
  `(a + b) ⊕ b`, then the circuit is first-order probing secure.
-/

@[expose] public section

namespace Masking.KS

open Cslib.Circuits
open Word (valAt inputs)

variable {k : ℕ}

/-- The value of a wire as a function of the two shares and of the three random words. -/
abbrev Fn (k : ℕ) := BitVec k → BitVec k → BitVec k → BitVec k → BitVec k → BitVec k

/-- The value uses one input share and three masked words. See the module documentation. -/
def OneShare (f : Fn k) : Prop :=
  ∃ (F : BitVec k → BitVec k → BitVec k → BitVec k → BitVec k)
    (c : BitVec k → BitVec k → BitVec k) (d : BitVec k → BitVec k → BitVec k → BitVec k)
    (e : BitVec k → BitVec k → BitVec k → BitVec k → BitVec k),
    (∀ a b s t u, f a b s t u = F a (c a b ^^^ s) (d a b s ^^^ t) (e a b s t ^^^ u)) ∨
    (∀ a b s t u, f a b s t u = F b (c a b ^^^ s) (d a b s ^^^ t) (e a b s t ^^^ u))

/-- A value that uses the first share and unchanged random words. -/
theorem OneShare.plain_left (F : BitVec k → BitVec k → BitVec k → BitVec k → BitVec k) :
    OneShare (fun a _ s t u => F a s t u) :=
  ⟨F, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0, .inl fun a b s t u => by simp⟩

/-- A value that uses the second share and unchanged random words. -/
theorem OneShare.plain_right (F : BitVec k → BitVec k → BitVec k → BitVec k → BitVec k) :
    OneShare (fun _ b s t u => F b s t u) :=
  ⟨F, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0, .inr fun a b s t u => by simp⟩

/-- A value that uses the first share and the word `c ⊕ s`. -/
theorem OneShare.first (F : BitVec k → BitVec k → BitVec k) (c : BitVec k → BitVec k → BitVec k) :
    OneShare (fun a b s _ _ => F a (c a b ^^^ s)) :=
  ⟨fun a p _ _ => F a p, c, fun _ _ _ => 0, fun _ _ _ _ => 0, .inl fun _ _ _ _ _ => rfl⟩

/-- A value that uses the words `c ⊕ s` and `d ⊕ t`. -/
theorem OneShare.pair (F : BitVec k → BitVec k → BitVec k) (c d : BitVec k → BitVec k → BitVec k) :
    OneShare (fun a b s t _ => F (c a b ^^^ s) (d a b ^^^ t)) :=
  ⟨fun _ p q _ => F p q, c, fun a b _ => d a b, fun _ _ _ _ => 0, .inl fun _ _ _ _ _ => rfl⟩

/-- A value that the word `t` masks. -/
theorem OneShare.second (d : BitVec k → BitVec k → BitVec k → BitVec k) :
    OneShare (fun a b s t _ => d a b s ^^^ t) :=
  ⟨fun _ _ q _ => q, fun _ _ => 0, d, fun _ _ _ _ => 0, .inl fun _ _ _ _ _ => rfl⟩

/-- A value that the word `u` masks. -/
theorem OneShare.third (e : BitVec k → BitVec k → BitVec k → BitVec k → BitVec k) :
    OneShare (fun a b s t u => e a b s t ^^^ u) :=
  ⟨fun _ _ _ r => r, fun _ _ => 0, fun _ _ _ => 0, e, .inl fun _ _ _ _ _ => rfl⟩

/-- For fixed shares, the three masked words are a permutation of the three random words. -/
theorem bijective_mask (c : BitVec k) (d : BitVec k → BitVec k)
    (e : BitVec k → BitVec k → BitVec k) :
    Function.Bijective (fun ρ : Fin 3 → BitVec k =>
      (![c ^^^ ρ 0, d (ρ 0) ^^^ ρ 1, e (ρ 0) (ρ 1) ^^^ ρ 2] : Fin 3 → BitVec k)) := by
  refine Finite.injective_iff_bijective.mp fun ρ σ h => ?_
  have h0 : c ^^^ ρ 0 = c ^^^ σ 0 := congrFun h 0
  have h1 : d (ρ 0) ^^^ ρ 1 = d (σ 0) ^^^ σ 1 := congrFun h 1
  have h2 : e (ρ 0) (ρ 1) ^^^ ρ 2 = e (σ 0) (σ 1) ^^^ σ 2 := congrFun h 2
  have e0 : ρ 0 = σ 0 := (BitVec.xor_right_inj _).mp h0
  rw [e0] at h1
  have e1 : ρ 1 = σ 1 := (BitVec.xor_right_inj _).mp h1
  rw [e0, e1] at h2
  have e2 : ρ 2 = σ 2 := (BitVec.xor_right_inj _).mp h2
  funext i
  match i with
  | 0 => exact e0
  | 1 => exact e1
  | 2 => exact e2

/-- A one-share masked value depends on one share only, as a distribution. -/
theorem OneShare.sameDist {f : Fn k} (h : OneShare f) :
    (∀ a b b', SameDist (fun ρ : Fin 3 → BitVec k => f a b (ρ 0) (ρ 1) (ρ 2))
      (fun ρ : Fin 3 → BitVec k => f a b' (ρ 0) (ρ 1) (ρ 2))) ∨
    (∀ a a' b, SameDist (fun ρ : Fin 3 → BitVec k => f a b (ρ 0) (ρ 1) (ρ 2))
      (fun ρ : Fin 3 → BitVec k => f a' b (ρ 0) (ρ 1) (ρ 2))) := by
  obtain ⟨F, c, d, e, h⟩ := h
  let T (a b : BitVec k) := Equiv.ofBijective _ (bijective_mask (c a b) (d a b) (e a b))
  have hT (a b v : BitVec k) :
      SameDist (fun ρ : Fin 3 → BitVec k =>
        F v (c a b ^^^ ρ 0) (d a b (ρ 0) ^^^ ρ 1) (e a b (ρ 0) (ρ 1) ^^^ ρ 2))
        (fun ρ : Fin 3 → BitVec k => F v (ρ 0) (ρ 1) (ρ 2)) :=
    sameDist_comp_equiv (T a b) (fun ρ : Fin 3 → BitVec k => F v (ρ 0) (ρ 1) (ρ 2))
  rcases h with h | h
  · refine .inl fun a b b' => ?_
    simp only [h]
    exact (hT a b a).trans (hT a b' a).symm
  · refine .inr fun a a' b => ?_
    simp only [h]
    exact (hT a b b).trans (hT a' b b).symm

/-! ### Programs -/

/-- Run the first part of a program, then the rest. In contrast to `BuildM.bind_apply`, this form
does not duplicate the first part. Thus the check of a long sequence stays fast. -/
theorem bind_eq {σ : Signature.{0}} {N : ℕ} {α β : Type} {f : BuildM σ N α}
    {g : α → BuildM σ N β} {s t : BuildState σ N} {a : α} {r : β × BuildState σ N}
    (h : f s = (a, t)) (h' : g a t = r) : (f >>= g) s = r := by
  rw [BuildM.bind_apply, h]
  exact h'

/-- The state of the builder for the inputs `a, b, s, t, u`. -/
abbrev St (k : ℕ) := Word.State k (1 * 2 + 3)

/-- The input vector of the circuit. -/
abbrev vec (a b s t u : BitVec k) : Fin (1 * 2 + 3) → BitVec k :=
  inputs (fun _ : Fin 1 => ![a, b]) ![s, t, u]

/-- Each input vector of the circuit has the form `vec`. -/
theorem inputs_eq_vec (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 3 → BitVec k) :
    inputs x ρ = vec (x 0 0) (x 0 1) (ρ 0) (ρ 1) (ρ 2) := by
  have hx : x = fun _ => ![x 0 0, x 0 1] := by
    funext i j
    rw [Subsingleton.elim i 0]
    match j with
    | 0 => rfl
    | 1 => rfl
  have hρ : ρ = ![ρ 0, ρ 1, ρ 2] := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  exact congrArg₂ inputs hx hρ

/-- The wire `i` exists and has the value `f`. -/
structure Has (z : St k) (i : WireId) (f : Fn k) : Prop where
  lt : i < 1 * 2 + 3 + z.size
  val : ∀ a b s t u, valAt z (vec a b s t u) i = f a b s t u

/-- Each wire is one-share masked. -/
def Good (z : St k) : Prop :=
  ∀ i < 1 * 2 + 3 + z.size, OneShare (fun a b s t u => valAt z (vec a b s t u) i)

/-- An extension of the program keeps the value of a wire. -/
theorem Has.mono {z z' : St k} {g r d : ℕ} (h : Word.Step z z' g r d) {i : WireId} {f : Fn k}
    (hi : Has z i f) : Has z' i f :=
  ⟨h.valid hi.lt, fun a b s t u => (h.old _ _ hi.lt).trans (hi.val a b s t u)⟩

/-- The wire 0 is the first input share. -/
theorem has_a (z : St k) : Has z 0 (fun a _ _ _ _ => a) :=
  ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (1 * 2 + 3) z.size), fun a b s t u =>
    Word.valAt_share z (fun _ : Fin 1 => ![a, b]) ![s, t, u] 0 0⟩

/-- The wire 1 is the second input share. -/
theorem has_b (z : St k) : Has z 1 (fun _ b _ _ _ => b) :=
  ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (1 * 2 + 3) z.size), fun a b s t u =>
    Word.valAt_share z (fun _ : Fin 1 => ![a, b]) ![s, t, u] 0 1⟩

/-- The wire 2 is the first random word. -/
theorem has_s (z : St k) : Has z 2 (fun _ _ s _ _ => s) :=
  ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (1 * 2 + 3) z.size), fun a b s t u =>
    Word.valAt_rand z (fun _ : Fin 1 => ![a, b]) ![s, t, u] 0⟩

/-- The wire 3 is the second random word. -/
theorem has_t (z : St k) : Has z 3 (fun _ _ _ t _ => t) :=
  ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (1 * 2 + 3) z.size), fun a b s t u =>
    Word.valAt_rand z (fun _ : Fin 1 => ![a, b]) ![s, t, u] 1⟩

/-- The wire 4 is the third random word. -/
theorem has_u (z : St k) : Has z 4 (fun _ _ _ _ u => u) :=
  ⟨Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right (1 * 2 + 3) z.size), fun a b s t u =>
    Word.valAt_rand z (fun _ : Fin 1 => ![a, b]) ![s, t, u] 2⟩

/-- A program without gates is good. -/
theorem good_of_size_zero (z : St k) (hz : z.size = 0) : Good z := by
  intro i hi
  rw [hz] at hi
  match i, hi with
  | 0, _ => simpa only [(has_a z).val] using OneShare.plain_left (fun a _ _ _ => a)
  | 1, _ => simpa only [(has_b z).val] using OneShare.plain_right (fun b _ _ _ => b)
  | 2, _ => simpa only [(has_s z).val] using OneShare.plain_left (fun _ s _ _ => s)
  | 3, _ => simpa only [(has_t z).val] using OneShare.plain_left (fun _ _ t _ => t)
  | 4, _ => simpa only [(has_u z).val] using OneShare.plain_left (fun _ _ _ u => u)

/-- A new wire with a one-share masked value keeps a program good. -/
theorem Good.step {z z' : St k} {r d : ℕ} (hz : Good z) (h : Word.Step z z' 1 r d) {f : Fn k}
    (hf : OneShare f) (hv : ∀ a b s t u, valAt z' (vec a b s t u) (1 * 2 + 3 + z.size) =
      f a b s t u) : Good z' ∧ Has z' (1 * 2 + 3 + z.size) f := by
  refine ⟨fun i hi => ?_, h.last, hv⟩
  rw [h.size] at hi
  by_cases he : i < 1 * 2 + 3 + z.size
  · simpa only [h.old _ _ he] using hz i he
  · rw [show i = 1 * 2 + 3 + z.size by omega]
    simpa only [hv] using hf

variable {z : St k} {i j : WireId} {f g : Fn k}

/-- Track an XOR gate. The caller gives a simple form `v` of the new value. -/
theorem Good.xor (hz : Good z) (hi : Has z i f) (hj : Has z j g) (v : Fn k)
    (he : ∀ a b s t u, f a b s t u ^^^ g a b s t u = v a b s t u) (hv : OneShare v) :
    ∃ z', Word.xor i j z = (1 * 2 + 3 + z.size, z') ∧ Word.Step z z' 1 0 0 ∧ Good z' ∧
      Has z' (1 * 2 + 3 + z.size) v := by
  obtain ⟨z', e, h, hw⟩ := Word.run_xor z hi.lt hj.lt
  exact ⟨z', e, h, hz.step h hv fun a b s t u => by rw [hw, hi.val, hj.val, he]⟩

/-- Track an AND gate. The caller gives a simple form `v` of the new value. -/
theorem Good.and (hz : Good z) (hi : Has z i f) (hj : Has z j g) (v : Fn k)
    (he : ∀ a b s t u, f a b s t u &&& g a b s t u = v a b s t u) (hv : OneShare v) :
    ∃ z', Word.and i j z = (1 * 2 + 3 + z.size, z') ∧ Word.Step z z' 1 0 1 ∧ Good z' ∧
      Has z' (1 * 2 + 3 + z.size) v := by
  obtain ⟨z', e, h, hw⟩ := Word.run_and z hi.lt hj.lt
  exact ⟨z', e, h, hz.step h hv fun a b s t u => by rw [hw, hi.val, hj.val, he]⟩

/-- Track a shift gate. The caller gives a simple form `v` of the new value. -/
theorem Good.shl (hz : Good z) (hi : Has z i f) (n : ℕ) (v : Fn k)
    (he : ∀ a b s t u, f a b s t u <<< n = v a b s t u) (hv : OneShare v) :
    ∃ z', Word.shl i n z = (1 * 2 + 3 + z.size, z') ∧ Word.Step z z' 1 0 0 ∧ Good z' ∧
      Has z' (1 * 2 + 3 + z.size) v := by
  obtain ⟨z', e, h, hw⟩ := Word.run_shl z hi.lt n
  exact ⟨z', e, h, hz.step h hv fun a b s t u => by rw [hw, hi.val, he]⟩

/-! ### Probing security -/

/-- The sharings of a secret with two arithmetic shares: the second share is free. -/
def sharingEquiv (x : Fin 1 → BitVec k) :
    ((i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (x i)) ≃ BitVec k where
  toFun p := (p 0).1 1
  invFun b := fun i => ⟨![x i - b, b], by simp [addEncoding, Fin.sum_univ_two]⟩
  left_inv p := by
    funext i
    rw [Subsingleton.elim i 0]
    apply Subtype.ext
    have h : (p 0).1 0 + (p 0).1 1 = x 0 := by
      simpa [addEncoding, Fin.sum_univ_two] using (p 0).2
    funext j
    match j with
    | 0 => exact (eq_sub_of_add_eq h).symm
    | 1 => rfl
  right_inv b := rfl

/-- If each wire is one-share masked or has the value `(a + b) ⊕ b`, then the circuit is
first-order probing secure. The value `(a + b) ⊕ b` uses the two shares, but the share `b` masks
the secret `a + b`. -/
theorem isProbingSecure_of_wires (body : BuildM (wordSignature k) (1 * 2 + 3) (List (List WireId)))
    (h : ∀ i < 1 * 2 + 3 + body.run'.2.size,
      OneShare (fun a b s t u => valAt body.run'.2 (vec a b s t u) i) ∨
      ∀ a b s t u, valAt body.run'.2 (vec a b s t u) i = (a + b) ^^^ b) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 3 body).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) 1 := by
  apply isProbingSecure_one_of_wire
  intro w x x'
  let G := (MaskedCircuit.build 1 2 2 1 3 body).toGadget (wordInterp k)
  have of_sim (S : Fin 2) (hs : Simulatable (G.wire w) (fun _ => {S})) :
      SameDist (fun p : ((i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (x i)) ×
          (Fin 3 → BitVec k) => G.wire w (fun i => (p.1 i).1) p.2)
        (fun p : ((i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (x' i)) ×
          (Fin 3 → BitVec k) => G.wire w (fun i => (p.1 i).1) p.2) :=
    (hs.joint_sharing (t := 1) (by simp) (addEncoding_isPrivate 1 (BitVec k)) x x').comp Prod.snd
  cases w with
  | none => exact of_sim 0 (simulatable_of_pointwise fun _ _ _ _ => rfl)
  | some w =>
    change Wire (1 * 2 + 3) body.run'.2.size at w
    have hw : Wire.toId w < 1 * 2 + 3 + body.run'.2.size :=
      (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
    have hv (y : Fin 1 → Fin 2 → BitVec k) (ρ : Fin 3 → BitVec k) : G.wire (some w) y ρ =
        valAt body.run'.2 (vec (y 0 0) (y 0 1) (ρ 0) (ρ 1) (ρ 2)) (Wire.toId w) := by
      have e := Word.wire_val (o := 2) body y ρ (Wire.toId w)
      rw [resolve_toId, inputs_eq_vec] at e
      exact e
    rcases h _ hw with hs | hs
    · rcases hs.sameDist with hs | hs
      · refine of_sim 0 fun y y' hy => ?_
        rw [funext (hv y), funext (hv y'), ← hy 0 0 (by simp)]
        exact hs _ _ _
      · refine of_sim 1 fun y y' hy => ?_
        rw [funext (hv y), funext (hv y'), ← hy 0 1 (by simp)]
        exact hs _ _ _
    · have secret (y : Fin 1 → BitVec k)
          (p : (i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (y i)) :
          (p 0).1 0 + (p 0).1 1 = y 0 := by
        simpa [addEncoding, Fin.sum_univ_two] using (p 0).2
      let m : Equiv.Perm (BitVec k) := Equiv.ofBijective (fun b => (x' 0 ^^^ x 0) ^^^ b)
        (Finite.injective_iff_bijective.mp fun _ _ h => (BitVec.xor_right_inj _).mp h)
      apply sameDist_of_equiv
        (((sharingEquiv x).trans (m.trans (sharingEquiv x').symm)).prodCongr (Equiv.refl _))
      intro p
      refine ((hv _ _).trans ?_).trans (hv _ _).symm
      rw [hs, hs, secret x', secret x]
      change x' 0 ^^^ ((x' 0 ^^^ x 0) ^^^ (p.1 0).1 1) = _
      rw [← BitVec.xor_assoc, ← BitVec.xor_assoc]
      simp

end Masking.KS
