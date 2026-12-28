/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Circuit
public import Masking.Explore.A2BCostAlt.Support
public import Masking.Circuit.Execution
import Mathlib.Tactic.FinCases

/-!
# Execution and security of the masked carry circuit

Each builder extension records the size and nonlinear gate count. It preserves
the arithmetic gate count and the security of every wire. A separate invariant
identifies the values at live identifiers.
-/

@[expose] public section

namespace Masking.A2BCostAlt

open Cslib.Circuits

variable {k : ℕ}

private abbrev State (k : ℕ) := Word.State k 3

private abbrev triple (a r γ : BitVec k) : Fin 3 → BitVec k :=
  Word.inputs (fun _ : Fin 1 => ![a,r]) (fun _ : Fin 1 => γ)

private def value (s : State k) (i : WireId) : Signal k :=
  fun a r γ => Word.valAt s (triple a r γ) i

private def Clean (s : State k) : Prop :=
  ∀ i, i < 3 + s.size → Secure (value s i)

private structure Holds (s : State k) (i : WireId) (f : Signal k) : Prop where
  valid : i < 3 + s.size
  eq : ∀ a r γ, value s i a r γ = f a r γ

private structure Ext (s t : State k) (n l : ℕ) : Prop where
  step : Word.Step s t n 0 l
  arith : countOps t.program arithmetic = countOps s.program arithmetic
  clean : Clean s → Clean t

variable {s t u : Word.State k 3} {i j : WireId} {f g : Signal k} {n l n' l' : ℕ}

private theorem Holds.congr (h : Holds s i f) (e : ∀ a r γ, f a r γ = g a r γ) :
    Holds s i g := ⟨h.valid, fun a r γ => (h.eq a r γ).trans (e a r γ)⟩

private theorem Holds.keep (h : Holds s i f) (e : Ext s t n l) :
    Holds t i f :=
  ⟨e.step.valid h.valid, fun a r γ => (e.step.old _ _ h.valid).trans (h.eq a r γ)⟩

private theorem Ext.refl (s : State k) : Ext s s 0 0 := ⟨.refl _, rfl, id⟩

private theorem Ext.trans (h : Ext s t n l) (h' : Ext t u n' l') :
    Ext s u (n + n') (l + l') :=
  ⟨h.step.trans h'.step, h'.arith.trans h.arith, h'.clean ∘ h.clean⟩

private theorem Ext.cast (h : Ext s t n l) (hn : n = n') (hl : l = l') :
    Ext s t n' l' := ⟨h.step.cast hn rfl hl, h.arith, h.clean⟩

private theorem count_emitL (op : WordOp k) (args : List WireId) (hop : arithmetic op = false)
    (e : emitL op args s = (i, t)) :
    countOps t.program arithmetic = countOps s.program arithmetic := by
  unfold emitL at e
  split at e
  · unfold emit at e
    split at e
    · cases e
      simp [countOps_gate, hop]
    · cases e
      rfl
  · cases e
    rfl

private theorem newGate (e : Word.Step s t 1 0 l) (hf : Secure f)
    (ha : countOps t.program arithmetic = countOps s.program arithmetic)
    (he : ∀ a r γ, value t (3+s.size) a r γ = f a r γ) :
    Ext s t 1 l ∧ Holds t (3+s.size) f := by
  refine ⟨⟨e, ha, ?_⟩, e.last, he⟩
  intro hs j hj
  by_cases h : j < 3 + s.size
  · have eq : value t j = value s j := by
      funext a r γ
      exact e.old _ _ h
    rw [eq]
    exact hs j h
  · rw [e.size] at hj
    rw [show j = 3 + s.size by omega, show value t (3+s.size) = f from
      funext fun a => funext fun r => funext (he a r)]
    exact hf

private theorem runXor (hi : Holds s i f) (hj : Holds s j g)
    (hs : Secure (fun a r γ => f a r γ ^^^ g a r γ)) :
    ∃ b t, Word.xor i j s = (b, t) ∧ Ext s t 1 0 ∧
      Holds t b (fun a r γ => f a r γ ^^^ g a r γ) := by
  obtain ⟨t, e, h, v⟩ := Word.run_xor s hi.valid hj.valid
  refine ⟨_, t, e, newGate h hs (count_emitL .xor [i,j] rfl e) fun a r γ => ?_⟩
  exact (v _).trans (congrArg₂ (· ^^^ ·) (hi.eq a r γ) (hj.eq a r γ))

private theorem runAnd (hi : Holds s i f) (hj : Holds s j g)
    (hs : Secure (fun a r γ => f a r γ &&& g a r γ)) :
    ∃ b t, Word.and i j s = (b, t) ∧ Ext s t 1 1 ∧
      Holds t b (fun a r γ => f a r γ &&& g a r γ) := by
  obtain ⟨t, e, h, v⟩ := Word.run_and s hi.valid hj.valid
  refine ⟨_, t, e, newGate h hs (count_emitL .and [i,j] rfl e) fun a r γ => ?_⟩
  exact (v _).trans (congrArg₂ (· &&& ·) (hi.eq a r γ) (hj.eq a r γ))

private theorem runShl (hi : Holds s i f) (d : ℕ) (hs : Secure f) :
    ∃ b t, Word.shl i d s = (b, t) ∧ Ext s t 1 0 ∧
      Holds t b (fun a r γ => f a r γ <<< d) := by
  obtain ⟨t, e, h, v⟩ := Word.run_shl s hi.valid d
  have hsafe : Secure (fun a r γ => f a r γ <<< d) :=
    fun x y => (hs x y).comp (fun w => w <<< d)
  refine ⟨_, t, e, newGate h hsafe (count_emitL (.shl d) [i] rfl e) fun a r γ => ?_⟩
  exact (v _).trans (congrArg (fun w : BitVec k => w <<< d) (hi.eq a r γ))

private theorem inputA (s : State k) : Holds s 0 (fun a _ _ => a) :=
  ⟨Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right _ _),
    fun a r γ => Word.valAt_share s (fun _ : Fin 1 => ![a,r])
    (fun _ : Fin 1 => γ) 0 0⟩

private theorem inputR (s : State k) : Holds s 1 (fun _ r _ => r) :=
  ⟨Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_right _ _),
    fun a r γ => Word.valAt_share s (fun _ : Fin 1 => ![a,r])
    (fun _ : Fin 1 => γ) 0 1⟩

private theorem inputMask (s : State k) : Holds s 2 (fun _ _ γ => γ) :=
  ⟨Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_right _ _),
    fun a r γ => Word.valAt_rand s (fun _ : Fin 1 => ![a,r])
    (fun _ : Fin 1 => γ) 0⟩

private theorem runOr (s : State k) :
    ∃ b t, Word.or 2 1 s = (b, t) ∧ Ext s t 1 1 ∧
      Holds t b (fun _ r γ => γ ||| r) := by
  obtain ⟨t, e, h, v⟩ := Word.run_emitL s .or [2,1] rfl (by
    simp [Word.Valid, (inputR s).valid, (inputMask s).valid])
  refine ⟨_, t, e, newGate h (secure_second (fun r γ => γ ||| r))
    (count_emitL .or [2,1] rfl e) fun a r γ => ?_⟩
  exact (v _).trans (congrArg₂ (· ||| ·) ((inputMask s).eq a r γ) ((inputR s).eq a r γ))

private abbrev propR (k e : ℕ) : Signal k := fun a r _ => propWord a r e ^^^ r

private abbrev propMask (k e : ℕ) : Signal k := fun a r γ => propWord a r e ^^^ γ

private abbrev offset (k e : ℕ) : Signal k := fun a r γ => bias a r γ e

private abbrev carries (k n : ℕ) : Signal k := fun a r γ => carryOut a r γ n

private def Tri (z : Signal k) : Prop := ∀ a r, Triangular (z a r)

private def evalAct (e : ℕ) (h z : Signal k) : Signal k :=
  fun a r γ => act (2 ^ e) (propWord a r e) (h a r γ) (z a r γ)

private theorem triAct {h z : Signal k} (e : ℕ) (hh : Tri h) (hz : Tri z) :
    Tri (evalAct e h z) :=
  fun a r => triangular_act (hh a r) (hz a r) _ (Nat.two_pow_pos e)

private theorem runCombine {p h t : WireId} {e : ℕ} {H Z : Signal k}
    (hp : Holds s p (propR k e)) (hh : Holds s h H)
    (ht : Holds s t (fun a r γ => Z a r γ <<< (2 ^ e)))
    (hH : Tri H) (hZ : Tri Z) :
    ∃ v b c u, combineWithProducts p h t s = ((v,b,c),u) ∧ Ext s u 4 2 ∧
      Holds u v (evalAct e H Z) ∧ Holds u b (fun a r γ => r &&& (Z a r γ <<< (2 ^ e))) ∧
      Holds u c (fun a r γ => propR k e a r γ &&& (Z a r γ <<< (2 ^ e))) := by
  let T : Signal k := fun a r γ => Z a r γ <<< (2 ^ e)
  have hz := fun a r => (hZ a r).bijective
  have hb : Secure (fun a r γ => r &&& T a r γ) :=
    secure_pair (fun _ r => r) Z (fun _ => Function.bijective_id) hz
      (fun r z => r &&& (z <<< (2 ^ e)))
  have hc : Secure (fun a r γ => propR k e a r γ &&& T a r γ) :=
    secure_pair (fun a r => propWord a r e ^^^ r) Z
      (fun x => (triangular_prop x e).bijective) hz (fun p z => p &&& (z <<< (2 ^ e)))
  have hu : Secure (fun a r γ => H a r γ ^^^ (r &&& T a r γ)) :=
    secure_triangular (fun a r => (hH a r).xor ((hZ a r).shift_and r (Nat.two_pow_pos e)))
  have hv : Secure (fun a r γ => mix r (propR k e a r γ) (H a r γ) (T a r γ)) := by
    simp only [propR, mix_eq]
    exact secure_triangular (triAct e hH hZ)
  obtain ⟨b, _, e₁, h₁, v₁⟩ := runAnd (inputR s) ht hb
  obtain ⟨_, _, e₂, h₂, v₂⟩ := runXor (hh.keep h₁) v₁ hu
  have h₁₂ := h₁.trans h₂
  obtain ⟨c, _, e₃, h₃, v₃⟩ := runAnd (hp.keep h₁₂) (ht.keep h₁₂) hc
  obtain ⟨v, u, e₄, h₄, v₄⟩ := runXor (v₂.keep h₃) v₃ hv
  refine ⟨v, b, c, u, ?_, (h₁₂.trans h₃).trans h₄, v₄.congr ?_,
    v₁.keep ((h₂.trans h₃).trans h₄), v₃.keep h₄⟩
  · simp only [combineWithProducts, BuildM.bind_apply, e₁, e₂, e₃, e₄, BuildM.pure_apply]
  · exact fun a r γ => mix_eq r (propWord a r e) (H a r γ) (T a r γ)

private theorem runAdvance {p h z : WireId} {e : ℕ} {H Z : Signal k}
    (hp : Holds s p (propR k e)) (hh : Holds s h H) (hz : Holds s z Z)
    (hH : Tri H) (hZ : Tri Z) :
    ∃ b u, advance (2 ^ e) p h z s = (b,u) ∧ Ext s u 5 2 ∧
      Holds u b (evalAct e H Z) := by
  obtain ⟨_, _, e₁, h₁, v₁⟩ := runShl hz (2 ^ e) (secure_triangular hZ)
  obtain ⟨b, _, _, u, e₂, h₂, v₂, _⟩ := runCombine (hp.keep h₁) (hh.keep h₁) v₁ hH hZ
  refine ⟨b, u, ?_, h₁.trans h₂, v₂⟩
  simp only [advance, combine, BuildM.bind_apply, e₁, e₂, BuildM.pure_apply]

private theorem firstProp (s : State k) : Holds s 0 (propR k 0) := by
  apply (inputA s).congr
  intro a r γ
  simp [propR, propWord, BitVec.xor_assoc]

private abbrev mask (k : ℕ) : Signal k := fun _ _ γ => γ

private theorem runPropagate {q p y v : WireId} {e : ℕ} (hq : Holds s q (fun _ r γ => r ^^^ γ))
    (hp : Holds s p (propR k e)) (hy : Holds s y (propMask k e))
    (hv : Holds s v (evalAct e (mask k) (mask k))) :
    ∃ y' p' t u, advance (2 ^ e) p v y s = (y',t) ∧ Word.xor y' q t = (p',u) ∧
      Ext s u 6 2 ∧ Holds u p' (propR k (e+1)) ∧ Holds u y' (propMask k (e+1)) := by
  have hm : Tri (mask k) := fun _ _ => triangular_id
  obtain ⟨y', t, e₁, h₁, v₁⟩ := runAdvance hp hv hy (triAct e hm hm)
    (fun a r => triangular_pad (propWord a r e))
  have vy : Holds t y' (propMask k (e+1)) :=
    v₁.congr (fun a r γ => act_prop (2 ^ e) (propWord a r e) γ)
  have eq (a r γ : BitVec k) :
      propMask k (e+1) a r γ ^^^ (r ^^^ γ) = propR k (e+1) a r γ := by
    simp [propMask, propR, BitVec.xor_comm r γ, BitVec.xor_assoc]
    simp [← BitVec.xor_assoc]
  have hs : Secure (fun a r γ => propMask k (e+1) a r γ ^^^ (r ^^^ γ)) := by
    simp only [eq]
    exact secure_share (u := fun a r => propWord a r (e+1) ^^^ r)
      (fun x => triangular_prop x (e+1))
  obtain ⟨p', u, e₂, h₂, v₂⟩ := runXor vy (hq.keep h₁) hs
  exact ⟨y', p', t, u, e₁, e₂, h₁.trans h₂, v₂.congr eq, vy.keep h₂⟩

private theorem runSquares {q p y h : WireId} {base : ℕ} (hq : Holds s q (fun _ r γ => r ^^^ γ))
    (hp : Holds s p (propR k base)) (hy : Holds s y (propMask k base))
    (hh : Holds s h (offset k base)) (e : ℕ) :
    ∃ p' y' h' u, squares q 2 base p y h e s = ((p',y',h'),u) ∧ Ext s u (16*e) (6*e) ∧
      Holds u p' (propR k (base+e)) ∧ Holds u y' (propMask k (base+e)) ∧
      Holds u h' (offset k (base+e)) := by
  induction e with
  | zero => exact ⟨p, y, h, s, rfl, Ext.refl _, hp, hy, hh⟩
  | succ e ih =>
    obtain ⟨p, y₀, h₀, t, e₀, h₀', vp, vy, vh⟩ := ih
    have hb : Tri (offset k (base+e)) := fun a r => triangular_bias a r _
    have hm : Tri (mask k) := fun _ _ => triangular_id
    obtain ⟨h', t₁, e₁, h₁, v₁⟩ := runAdvance vp vh vh hb hb
    obtain ⟨_, _, e₂, h₂, v₂⟩ := runAdvance (vp.keep h₁) (inputMask t₁) (inputMask t₁) hm hm
    have h₁₂ := h₁.trans h₂
    have h₀₂ := h₀'.trans h₁₂
    obtain ⟨y', p', _, u, e₃, e₄, h₃, vp', vy'⟩ :=
      runPropagate (hq.keep h₀₂) (vp.keep h₁₂) (vy.keep h₁₂) v₂
    refine ⟨p', y', h', u, ?_, (h₀₂.trans h₃).cast (by omega) (by omega),
      vp', vy', v₁.keep (h₂.trans h₃)⟩
    simp only [squares, BuildM.bind_apply, e₀, e₁, e₂, e₃, e₄, BuildM.pure_apply]

private theorem runIterate {p h z : WireId} {e : ℕ}
    (hp : Holds s p (propR k e)) (hh : Holds s h (offset k e))
    (hz : Holds s z (carries k 0)) (m : ℕ) :
    ∃ b t, iterate (2 ^ e) p h z m s = (b,t) ∧ Ext s t (5*m) (2*m) ∧
      Holds t b (carries k (m * 2 ^ e)) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨z, s, rfl, Ext.refl _, hz⟩
  | succ m ih =>
    obtain ⟨_, _, e₀, h₀, v₀⟩ := ih
    obtain ⟨b, t, e₁, h₁, v₁⟩ := runAdvance (hp.keep h₀) (hh.keep h₀) v₀
      (fun a r => triangular_bias a r e) (fun a r => triangular_carryOut a r _)
    refine ⟨b, t, ?_, (h₀.trans h₁).cast (by omega) (by omega), v₁.congr ?_⟩
    · simp only [iterate, BuildM.bind_apply, e₀, e₁]
    · intro a r γ
      rw [Nat.succ_mul]
      exact act_carryOut a r γ e _

private def start (k : ℕ) : State k :=
  (freshRand 2 (BuildState.empty (wordSignature k) 3)).2

private theorem Holds.secure (h : Holds s i f) (hf : Secure f) : Secure (value s i) := by
  rw [show value s i = f from funext fun a => funext fun r => funext (h.eq a r)]
  exact hf

private theorem cleanStart (k : ℕ) : Clean (start k) := by
  intro j hj
  change j < 3 at hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact (inputA _).secure (secure_first (fun a _ => a))
  · exact (inputR _).secure (secure_second (fun r _ => r))
  · exact (inputMask _).secure (secure_second (fun _ γ => γ))

private theorem runGenerate (k : ℕ) :
    ∃ q y z t u, generate 2 (start k) = ((q,y,z,t),u) ∧
      Ext (start k) u 6 2 ∧ Holds u q (fun _ r γ => r ^^^ γ) ∧
      Holds u y (propMask k 0) ∧ Holds u z (carries k 0) ∧ Holds u t (fun _ _ γ => γ <<< 1) := by
  obtain ⟨q, s₁, e₁, h₁, v₁⟩ := runXor (inputR (start k)) (inputMask _)
    (secure_second (· ^^^ ·))
  have ey (a r γ : BitVec k) : a ^^^ (r ^^^ γ) = propMask k 0 a r γ :=
    (BitVec.xor_assoc a r γ).symm
  have sy : Secure (fun a r γ : BitVec k => a ^^^ (r ^^^ γ)) := by
    simp only [ey]
    exact secure_triangular (fun a r => triangular_pad (propWord a r 0))
  obtain ⟨y, s₂, e₂, h₂, v₂⟩ := runXor (inputA s₁) v₁ sy
  obtain ⟨_, s₃, e₃, h₃, v₃⟩ := runOr s₂
  have sc : Secure (fun a r γ : BitVec k => r &&& (a ^^^ (r ^^^ γ))) := by
    simp only [ey]
    exact secure_pair (fun _ r => r) (propMask k 0) (fun _ => Function.bijective_id)
      (fun a r => (triangular_pad (propWord a r 0)).bijective) (· &&& ·)
  obtain ⟨_, _, e₄, h₄, v₄⟩ := runAnd (inputR s₃) (v₂.keep h₃) sc
  have sz : Secure (fun a r γ : BitVec k => (γ ||| r) ^^^ (r &&& (a ^^^ (r ^^^ γ)))) := by
    simp only [seed_eq]
    exact secure_triangular (fun a r => triangular_carryOut a r 0)
  obtain ⟨z, s₅, e₅, h₅, v₅⟩ := runXor (v₃.keep h₄) v₄ sz
  obtain ⟨t, s₆, e₆, h₆, v₆⟩ := runShl (inputMask s₅) 1 (secure_second (fun _ γ => γ))
  have h₃₆ := ((h₃.trans h₄).trans h₅).trans h₆
  refine ⟨q, y, z, t, s₆, ?_, (h₁.trans h₂).trans h₃₆, v₁.keep (h₂.trans h₃₆),
    (v₂.congr ey).keep h₃₆, (v₅.keep h₆).congr seed_eq, v₆⟩
  simp only [generate, shareId, Nat.mul_zero, Nat.zero_add, BuildM.bind_apply,
    e₁, e₂, e₃, e₄, e₅, e₆, BuildM.pure_apply]

private theorem runBias {z t : WireId} (vz : Holds s z (carries k 0))
    (vt : Holds s t (fun _ _ γ => γ <<< 1)) :
    ∃ h b c u, combineWithProducts 0 z t s = ((h,b,c),u) ∧ Ext s u 4 2 ∧
      Holds u h (offset k 0) ∧ Holds u b (fun _ r γ => r &&& (γ <<< 1)) ∧
      Holds u c (fun a r γ => propR k 0 a r γ &&& (γ <<< 1)) := by
  obtain ⟨h, b, c, u, e, he, vh, vb, vc⟩ := runCombine (Z := mask k) (firstProp s)
    vz vt (fun a r => triangular_carryOut a r 0) (fun _ _ => triangular_id)
  refine ⟨h, b, c, u, e, he, vh.congr ?_, vb, vc⟩
  intro a r γ
  simp [evalAct, propWord, carries, carryOut, goubinU, offset, bias, mask]

private theorem runFinish {z t : WireId} {n : ℕ} (vz : Holds s z (carries k n))
    (vt : Holds s t (fun _ _ γ => γ <<< 1)) :
    ∃ b u, finish z t s = ([[b,1]], u) ∧ Ext s u 3 0 ∧
      Holds u b (fun a r _ => a ^^^ goubinU a r (n + 1)) := by
  obtain ⟨_, _, e₁, h₁, v₁⟩ := runXor (inputA s) vt
    (secure_first (fun a γ => a ^^^ (γ <<< 1)))
  obtain ⟨_, _, e₂, h₂, v₂⟩ := runShl (vz.keep h₁) 1
    (secure_triangular (fun a r => triangular_carryOut a r _))
  have hs : Secure (fun a r γ : BitVec k =>
      a ^^^ (γ <<< 1) ^^^ (carryOut a r γ n <<< 1)) := by
    simp only [unmask]
    exact secure_share (u := fun a r => a ^^^ goubinU a r (n + 1))
      (fun x => (triangular_sub x).xor (earlier_carry x _))
  obtain ⟨b, u, e₃, h₃, v₃⟩ := runXor (v₁.keep h₂) v₂ hs
  refine ⟨b, u, ?_, (h₁.trans h₂).trans h₃, v₃.congr (fun a r γ => unmask a r γ _)⟩
  simp only [finish, shareId, Nat.mul_zero, Nat.zero_add, BuildM.bind_apply,
    e₁, e₂, e₃, BuildM.pure_apply]

private theorem fresh_start (k : ℕ) :
    freshRand (randId 1 2 0) (BuildState.empty (wordSignature k) (1 * 2 + 1)) = (2, start k) := rfl

private def Runs (p : Builder k (List (List WireId))) (n g l : ℕ) : Prop :=
  ∃ b u, p.run' = ([[b,1]], u) ∧ Ext (start k) u g l ∧
    Holds u b (fun a r _ => a ^^^ goubinU a r (n + 1))

private theorem runBody (k e m : ℕ) :
    Runs (body k e m) (m * 2 ^ e) (13 + 16*e + 5*m) (4 + 6*e + 2*m) := by
  obtain ⟨_, _, _, _, _, e₀, h₀, vq, vy, vz, vt⟩ := runGenerate k
  obtain ⟨_, _, _, s₁, e₁, h₁, vh, _⟩ := runBias vz vt
  obtain ⟨_, _, _, _, e₂, h₂, vp, _, vw⟩ :=
    runSquares (vq.keep h₁) (firstProp s₁) (vy.keep h₁) vh e
  rw [Nat.zero_add] at vp vw
  have h₁₂ := h₁.trans h₂
  obtain ⟨_, _, e₃, h₃, v₃⟩ := runIterate vp vw (vz.keep h₁₂) m
  have h₁₃ := h₁₂.trans h₃
  obtain ⟨b, u, e₄, h₄, v₄⟩ := runFinish v₃ (vt.keep h₁₃)
  refine ⟨b, u, ?_, ((h₀.trans h₁₃).trans h₄).cast (by omega) (by omega), v₄⟩
  simp only [body, seed, combine, powers, BuildM.run', BuildM.bind_apply, fresh_start,
    e₀, e₁, e₂, e₃, e₄, BuildM.pure_apply]

variable {p : Builder k (List (List WireId))} {gates : ℕ}

private theorem Runs.buildOk (hp : Runs p n gates l) :
    MaskedCircuit.buildOk 1 2 2 1 1 p = true := by
  obtain ⟨b, u, eq, h, v⟩ := hp
  refine Word.buildOk_single (m := 1) (n := 2) (o := 2) (r := 1) (body := p)
    eq (h.step.ok.trans rfl) (h.step.rand.trans rfl) ?_ rfl
  simp [Word.Valid, v.valid, (inputR u).valid]

private theorem Runs.size (hp : Runs p n gates l) :
    (MaskedCircuit.build 1 2 2 1 1 p).size = gates := by
  obtain ⟨b, u, eq, h, _⟩ := hp
  change p.run'.2.size = _
  rw [eq]
  exact h.step.size.trans (Nat.zero_add _)

private theorem Runs.nonlinear (hp : Runs p n gates l) :
    (MaskedCircuit.build 1 2 2 1 1 p).xorNonlinearCount = l := by
  obtain ⟨b, u, eq, h, _⟩ := hp
  change countOps p.run'.2.program (fun op => !op.IsXorAffine) = _
  rw [eq]
  exact h.step.cost.trans (Nat.zero_add _)

private theorem Runs.no_arithmetic (hp : Runs p n gates l) :
    (MaskedCircuit.build 1 2 2 1 1 p).countOps arithmetic = 0 := by
  obtain ⟨_, _, eq, h, _⟩ := hp
  change countOps p.run'.2.program arithmetic = 0
  rw [eq]
  exact h.arith

private theorem Runs.output (hp : Runs p n gates l) (x : Fin 1 → Fin 2 → BitVec k)
    (γ : Fin 1 → BitVec k) :
    ((MaskedCircuit.build 1 2 2 1 1 p).toGadget (wordInterp k)).output x γ 0 =
      ![x 0 0 ^^^ goubinU (x 0 0) (x 0 1) (n + 1), x 0 1] := by
  obtain ⟨b, u, eq, _, v⟩ := hp
  have he : Word.inputs x γ = triple (x 0 0) (x 0 1) (γ 0) := by
    have hx : x = fun _ => ![x 0 0, x 0 1] := by
      funext i j
      rw [Subsingleton.elim i 0]
      fin_cases j <;> rfl
    have hγ : γ = fun _ => γ 0 := by funext i; rw [Subsingleton.elim i 0]
    exact congrArg₂ Word.inputs hx hγ
  apply List.ofFn_injective
  refine (Word.output_list (m := 1) (n := 2) (o := 2) (r := 1)
    (body := p) eq rfl x γ 0).trans ?_
  rw [List.map_cons, List.map_cons, List.map_nil, he]
  exact congrArg₂ List.cons (v.eq (x 0 0) (x 0 1) (γ 0))
    (congrArg (fun a => [a]) ((inputR u).eq (x 0 0) (x 0 1) (γ 0)))

/-- The builder checks each gate and both output identifiers. -/
theorem buildOk (k e m : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (body k e m) = true :=
  (runBody k e m).buildOk

/-- The circuit has two valid output wires. -/
theorem wellFormed (k e m : ℕ) : (circuit k e m).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 _ (buildOk k e m)

/-- Each squaring costs sixteen gates. Each subsequent update costs five gates. -/
theorem size (k e m : ℕ) : (circuit k e m).size = 13 + 16 * e + 5 * m :=
  (runBody k e m).size

/-- The number of gates that the word signature classifies as XOR nonlinear. -/
theorem nonlinear (k e m : ℕ) :
    (circuit k e m).xorNonlinearCount = 4 + 6 * e + 2 * m :=
  (runBody k e m).nonlinear

/-- The carry circuit uses no arithmetic gates, even when it stops early. -/
theorem no_arithmetic (k e m : ℕ) : (circuit k e m).countOps arithmetic = 0 :=
  (runBody k e m).no_arithmetic

/-- The exact output for all parameters, including a truncated carry recursion. -/
theorem output (k e m : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((circuit k e m).toGadget (wordInterp k)).output x γ 0 =
      ![x 0 0 ^^^ goubinU (x 0 0) (x 0 1) (m * 2 ^ e + 1), x 0 1] :=
  (runBody k e m).output x γ

/-- For a sufficient number of updates, Boolean decoding gives the arithmetic input. -/
theorem implements (k e m : ℕ) (hk : k ≤ 2 + m * 2 ^ e) :
    Implements ((circuit k e m).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s) := by
  intro x γ i
  change Fin 1 → BitVec k at γ
  rw [Subsingleton.elim i 0, output k e m x γ]
  simp only [xorEncoding, xorSum_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    addEncoding, Fin.sum_univ_two]
  rw [add_eq_xor_goubinU _ _ (m * 2 ^ e + 1) (by omega)]
  ac_rfl

private def sharings (x : Fin 1 → BitVec k) :
    BitVec k ≃ ((i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (x i)) where
  toFun r i := ⟨![x 0 - r, r], by
    rw [Subsingleton.elim i 0]
    simp [addEncoding, Fin.sum_univ_two]⟩
  invFun p := (p 0).1 1
  left_inv _ := rfl
  right_inv p := by
    funext i
    rw [Subsingleton.elim i 0]
    apply Subtype.ext
    funext j
    fin_cases j
    · have hx := (p 0).property
      simp only [addEncoding, Fin.sum_univ_two] at hx
      exact (eq_sub_iff_add_eq.mpr hx).symm
    · rfl

/-- For any number of fresh words, a sample consists of the second share and
the random vector. Equal distributions at all valid identifiers suffice. -/
theorem secure_of_clean {r : ℕ} {P : Type} [Fintype P]
    (e : P ≃ BitVec k × (Fin r → BitVec k))
    (b : BuildM (wordSignature k) (1 * 2 + r) (List (List WireId)))
    (hs : ∀ i, i < 1 * 2 + r + b.run'.2.size → ∀ x y : BitVec k,
      SameDist (fun p => Word.valAt b.run'.2
        (Word.inputs (fun _ : Fin 1 => ![x - (e p).1, (e p).1]) (e p).2) i)
        (fun p => Word.valAt b.run'.2
          (Word.inputs (fun _ : Fin 1 => ![y - (e p).1, (e p).1]) (e p).2) i)) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 r b).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) 1 := by
  apply isProbingSecure_one_of_wire
  intro w x y
  change Option (Wire (1 * 2 + r) b.run'.2.size) at w
  let samples (z : Fin 1 → BitVec k) := e.trans ((sharings z).prodCongr (Equiv.refl _))
  let wire (z : Fin 1 → BitVec k) (p : P) :=
    (MaskedCircuit.build 1 2 2 1 r b).wireValue (wordInterp k)
      (fun _ => ![z 0 - (e p).1, (e p).1]) (e p).2 w
  have matchWire : ∃ d : Equiv.Perm P, ∀ p, wire y (d p) = wire x p := by
    unfold wire
    cases w with
    | none => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | some w =>
      have hw : Wire.toId w < 1 * 2 + r + b.run'.2.size :=
        (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
      obtain ⟨d, hd⟩ := (hs _ hw (x 0) (y 0)).exists_equiv
      refine ⟨d, fun p => ?_⟩
      rw [← resolve_toId w, Word.wire_val, Word.wire_val]
      exact hd p
  obtain ⟨d, hd⟩ := matchWire
  apply sameDist_of_equiv ((samples x).symm.trans (d.trans (samples y)))
  intro z
  obtain ⟨p, rfl⟩ := (samples x).surjective z
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact hd p

private theorem Runs.secure (hp : Runs p n gates l) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 1 p).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) 1 := by
  have hs : Clean p.run'.2 := by
    obtain ⟨_, _, eq, h, _⟩ := hp
    rw [eq]
    exact h.clean (cleanStart k)
  exact secure_of_clean ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) (BitVec k)).symm) p hs

/-- Every single wire is secure for all parameters and all word sizes. -/
theorem isProbingSecure (k e m : ℕ) :
    IsProbingSecure ((circuit k e m).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 :=
  (runBody k e m).secure

namespace Reuse

private theorem runFirstSquare {q y h b c : WireId} (hq : Holds s q (fun _ r γ => r ^^^ γ))
    (hy : Holds s y (propMask k 0)) (hh : Holds s h (offset k 0))
    (hb : Holds s b (fun _ r γ => r &&& (γ <<< 1)))
    (hc : Holds s c (fun a r γ => propR k 0 a r γ &&& (γ <<< 1))) :
    ∃ p' y' h' u, firstSquare q 2 y h b c s = ((p',y',h'),u) ∧ Ext s u 13 4 ∧
      Holds u p' (propR k 1) ∧ Holds u y' (propMask k 1) ∧ Holds u h' (offset k 1) := by
  have ht : Tri (offset k 0) := fun a r => triangular_bias a r 0
  obtain ⟨h', t, e₁, h₁, v₁⟩ := runAdvance (firstProp s) hh hh ht ht
  have hu : Tri (k := k) (fun _ r γ => γ ^^^ (r &&& (γ <<< 1))) :=
    fun _ r => triangular_id.xor (triangular_id.shift_and r (by decide : 0 < 1))
  obtain ⟨_, _, e₂, h₂, v₂⟩ :=
    runXor (inputMask t) (hb.keep h₁) (secure_triangular hu)
  have h₁₂ := h₁.trans h₂
  have hv : Secure (fun a r γ => mix r (propR k 0 a r γ) γ (γ <<< 1)) := by
    simp only [propR, mix_eq]
    exact secure_triangular (triAct 0 (h := mask k) (z := mask k)
      (fun _ _ => triangular_id) (fun _ _ => triangular_id))
  obtain ⟨v, t', e₃, h₃, v₃⟩ := runXor v₂ (hc.keep h₁₂) hv
  have vv : Holds t' v (evalAct 0 (mask k) (mask k)) :=
    v₃.congr (fun a r γ => mix_eq r (propWord a r 0) γ (γ <<< 1))
  have h₁₃ := h₁₂.trans h₃
  obtain ⟨y', p', _, u, e₄, e₅, h₄, vp, vy⟩ :=
    runPropagate (hq.keep h₁₃) (firstProp t') (hy.keep h₁₃) vv
  refine ⟨p', y', h', u, ?_, h₁₃.trans h₄, vp, vy, v₁.keep ((h₂.trans h₃).trans h₄)⟩
  rw [pow_zero] at e₁ e₄
  simp only [firstSquare, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, BuildM.pure_apply]

private def products (e m : ℕ) : ℕ :=
  if m = 0 then 2 else if e = 0 then 4 + 2 * m else 2 + 6 * e + 2 * m

private theorem runBody (k e m : ℕ) :
    Runs (body k e m) (m * 2 ^ e) (cost e m) (products e m) := by
  by_cases hm : m = 0
  · subst m
    obtain ⟨_, _, _, _, _, e₀, h₀, _, _, vz, vt⟩ := runGenerate k
    obtain ⟨b, u, e₁, h₁, vb⟩ := runFinish vz vt
    rw [Nat.zero_mul]
    refine ⟨b, u, ?_, h₀.trans h₁, vb⟩
    simp only [body, ite_true, BuildM.run', BuildM.bind_apply, fresh_start, e₀, e₁]
  cases e with
  | zero =>
    simp only [body, ite_eq_right hm, cost, products, ite_true]
    exact A2BCostAlt.runBody k 0 m
  | succ e =>
    obtain ⟨_, _, _, _, _, e₀, h₀, vq, vy, vz, vt⟩ := runGenerate k
    obtain ⟨_, _, _, _, e₁, h₁, vh, vb, vc⟩ := runBias vz vt
    obtain ⟨_, _, _, _, e₂, h₂, vp, vy', vh'⟩ :=
      runFirstSquare (vq.keep h₁) (vy.keep h₁) vh vb vc
    have h₁₂ := h₁.trans h₂
    obtain ⟨_, _, _, _, e₃, h₃, vp', _, vw⟩ :=
      runSquares (vq.keep h₁₂) vp vy' vh' e
    rw [Nat.one_add] at vp' vw
    have h₁₃ := h₁₂.trans h₃
    obtain ⟨_, _, e₄, h₄, v₄⟩ := runIterate vp' vw (vz.keep h₁₃) m
    have h₁₄ := h₁₃.trans h₄
    obtain ⟨b, u, e₅, h₅, v₅⟩ := runFinish v₄ (vt.keep h₁₄)
    refine ⟨b, u, ?_, ((h₀.trans h₁₄).trans h₅).cast ?_ ?_, v₅⟩
    · simp only [body, ite_eq_right hm, BuildM.run', BuildM.bind_apply, fresh_start,
        e₀, e₁, e₂, e₃, e₄, e₅]
    · simp only [cost, ite_eq_right hm, Nat.succ_ne_zero, ite_false]
      omega
    · simp only [products, ite_eq_right hm, Nat.succ_ne_zero, ite_false]
      omega

/-- Every gate and both output identifiers pass the builder check. -/
theorem buildOk (k e m : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (body k e m) = true :=
  (runBody k e m).buildOk

/-- The circuit uses one fresh word for every choice of parameters. -/
theorem randCount (k e m : ℕ) : (circuit k e m).randCount = 1 := rfl

/-- The first square costs thirteen gates. Further squares cost sixteen each. -/
theorem size (k e m : ℕ) : (circuit k e m).size = cost e m :=
  (runBody k e m).size

/-- Reuse saves two nonlinear gates when the circuit squares the update. -/
theorem nonlinear (k e m : ℕ) : (circuit k e m).xorNonlinearCount =
    if m = 0 then 2 else if e = 0 then 4 + 2 * m else 2 + 6 * e + 2 * m :=
  (runBody k e m).nonlinear

/-- Every operation is bitwise or a shift. -/
theorem no_arithmetic (k e m : ℕ) : (circuit k e m).countOps arithmetic = 0 :=
  (runBody k e m).no_arithmetic

/-- Both shares agree with the original carry circuit, including for short runs. -/
theorem output (k e m : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((circuit k e m).toGadget (wordInterp k)).output x γ 0 =
      ((A2BCostAlt.circuit k e m).toGadget (wordInterp k)).output x γ 0 :=
  ((runBody k e m).output x γ).trans (A2BCostAlt.output k e m x γ).symm

/-- Every wire has a secret independent distribution for all parameters. -/
theorem isProbingSecure (k e m : ℕ) :
    IsProbingSecure ((circuit k e m).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 :=
  (runBody k e m).secure

end Reuse

end Masking.A2BCostAlt
