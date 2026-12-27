/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Circuit
public import Masking.Explore.A2BCostAlt.Wire
public import Masking.Circuit.Execution
import Mathlib.Tactic.FinCases

/-!
# Execution and security of the masked carry circuit

Each builder extension records the two gate counts and preserves security
of every wire. A separate invariant identifies the values at live identifiers.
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
  clean : Clean s → Clean t

variable {s t u : Word.State k 3} {i j : WireId} {f g : Signal k} {n l n' l' : ℕ}

private theorem Holds.congr (h : Holds s i f) (e : ∀ a r γ, f a r γ = g a r γ) :
    Holds s i g := ⟨h.valid, fun a r γ => (h.eq a r γ).trans (e a r γ)⟩

private theorem Holds.keep (h : Holds s i f) (e : Ext s t n l) :
    Holds t i f :=
  ⟨e.step.valid h.valid, fun a r γ => (e.step.old _ _ h.valid).trans (h.eq a r γ)⟩

private theorem Ext.refl (s : State k) : Ext s s 0 0 := ⟨.refl _, id⟩

private theorem Ext.trans (h : Ext s t n l) (h' : Ext t u n' l') :
    Ext s u (n + n') (l + l') := ⟨h.step.trans h'.step, h'.clean ∘ h.clean⟩

private theorem Ext.cast (h : Ext s t n l) (hn : n = n') (hl : l = l') :
    Ext s t n' l' := ⟨h.step.cast hn rfl hl, h.clean⟩

private theorem newGate (e : Word.Step s t 1 0 l) (hf : Secure f)
    (he : ∀ a r γ, value t (3+s.size) a r γ = f a r γ) :
    Ext s t 1 l ∧ Holds t (3+s.size) f := by
  refine ⟨⟨e, ?_⟩, e.last, he⟩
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
  refine ⟨_, t, e, newGate h hs fun a r γ => ?_⟩
  exact (v _).trans (congrArg₂ (· ^^^ ·) (hi.eq a r γ) (hj.eq a r γ))

private theorem runAnd (hi : Holds s i f) (hj : Holds s j g)
    (hs : Secure (fun a r γ => f a r γ &&& g a r γ)) :
    ∃ b t, Word.and i j s = (b, t) ∧ Ext s t 1 1 ∧
      Holds t b (fun a r γ => f a r γ &&& g a r γ) := by
  obtain ⟨t, e, h, v⟩ := Word.run_and s hi.valid hj.valid
  refine ⟨_, t, e, newGate h hs fun a r γ => ?_⟩
  exact (v _).trans (congrArg₂ (· &&& ·) (hi.eq a r γ) (hj.eq a r γ))

private theorem runShl (hi : Holds s i f) (d : ℕ) (hs : Secure f) :
    ∃ b t, Word.shl i d s = (b, t) ∧ Ext s t 1 0 ∧
      Holds t b (fun a r γ => f a r γ <<< d) := by
  obtain ⟨t, e, h, v⟩ := Word.run_shl s hi.valid d
  have hsafe : Secure (fun a r γ => f a r γ <<< d) :=
    fun x y => (hs x y).comp (fun w => w <<< d)
  refine ⟨_, t, e, newGate h hsafe fun a r γ => ?_⟩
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
  refine ⟨_, t, e, newGate h (secure_second (fun r γ => γ ||| r)) fun a r γ => ?_⟩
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
    ∃ b u, combine p h t s = (b,u) ∧ Ext s u 4 2 ∧ Holds u b (evalAct e H Z) := by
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
  obtain ⟨_, _, e₁, h₁, v₁⟩ := runAnd (inputR s) ht hb
  obtain ⟨_, _, e₂, h₂, v₂⟩ := runXor (hh.keep h₁) v₁ hu
  have h₁₂ := h₁.trans h₂
  obtain ⟨_, _, e₃, h₃, v₃⟩ := runAnd (hp.keep h₁₂) (ht.keep h₁₂) hc
  obtain ⟨b, u, e₄, h₄, v₄⟩ := runXor (v₂.keep h₃) v₃ hv
  refine ⟨b, u, ?_, (h₁₂.trans h₃).trans h₄, v₄.congr ?_⟩
  · simp only [combine, BuildM.bind_apply, e₁, e₂, e₃, e₄]
  · exact fun a r γ => mix_eq r (propWord a r e) (H a r γ) (T a r γ)

private theorem runAdvance {p h z : WireId} {e : ℕ} {H Z : Signal k}
    (hp : Holds s p (propR k e)) (hh : Holds s h H) (hz : Holds s z Z)
    (hH : Tri H) (hZ : Tri Z) :
    ∃ b u, advance (2 ^ e) p h z s = (b,u) ∧ Ext s u 5 2 ∧
      Holds u b (evalAct e H Z) := by
  obtain ⟨_, _, e₁, h₁, v₁⟩ := runShl hz (2 ^ e) (secure_triangular hZ)
  obtain ⟨b, u, e₂, h₂, v₂⟩ := runCombine (hp.keep h₁) (hh.keep h₁) v₁ hH hZ
  exact ⟨b, u, by simp only [advance, BuildM.bind_apply, e₁, e₂], h₁.trans h₂, v₂⟩

private theorem firstProp (s : State k) : Holds s 0 (propR k 0) := by
  apply (inputA s).congr
  intro a r γ
  simp [propR, propWord, BitVec.xor_assoc]

private theorem runPowers {q y h : WireId} (hq : Holds s q (fun _ r γ => r ^^^ γ))
    (hy : Holds s y (propMask k 0)) (hh : Holds s h (offset k 0)) (e : ℕ) :
    ∃ p y' h' u, powers q 2 y h e s = ((p,y',h'),u) ∧ Ext s u (16*e) (6*e) ∧
      Holds u p (propR k e) ∧ Holds u y' (propMask k e) ∧ Holds u h' (offset k e) := by
  induction e with
  | zero => exact ⟨0, y, h, s, rfl, Ext.refl _, firstProp s, hy, hh⟩
  | succ e ih =>
    obtain ⟨p, y₀, h₀, t, e₀, h₀', vp, vy, vh⟩ := ih
    have hb : Tri (offset k e) := fun a r => triangular_bias a r e
    have hm : Tri (k := k) (fun _ _ γ => γ) := fun _ _ => triangular_id
    have hy' : Tri (propMask k e) := fun a r => triangular_pad (propWord a r e)
    obtain ⟨h', t₁, e₁, h₁, v₁⟩ := runAdvance vp vh vh hb hb
    obtain ⟨_, _, e₂, h₂, v₂⟩ := runAdvance (vp.keep h₁) (inputMask t₁) (inputMask t₁) hm hm
    have h₁₂ := h₁.trans h₂
    obtain ⟨y', _, e₃, h₃, v₃⟩ := runAdvance (vp.keep h₁₂) v₂ (vy.keep h₁₂)
      (triAct e hm hm) hy'
    have vy' : Holds _ y' (propMask k (e+1)) :=
      v₃.congr (fun a r γ => act_prop (2 ^ e) (propWord a r e) γ)
    have eq (a r γ : BitVec k) :
        propMask k (e+1) a r γ ^^^ (r ^^^ γ) = propR k (e+1) a r γ := by
      simp [propMask, propR, BitVec.xor_comm r γ, BitVec.xor_assoc]
      simp [← BitVec.xor_assoc]
    have hs : Secure (fun a r γ => propMask k (e+1) a r γ ^^^ (r ^^^ γ)) := by
      simp only [eq]
      exact secure_share (u := fun a r => propWord a r (e+1) ^^^ r)
        (fun x => triangular_prop x (e+1))
    have h₀₃ := h₀'.trans (h₁₂.trans h₃)
    obtain ⟨p', u, e₄, h₄, v₄⟩ := runXor vy' (hq.keep h₀₃) hs
    refine ⟨p', y', h', u, ?_, (h₀₃.trans h₄).cast (by omega) (by omega),
      v₄.congr eq, vy'.keep h₄, v₁.keep ((h₂.trans h₃).trans h₄)⟩
    simp only [powers, BuildM.bind_apply, e₀, e₁, e₂, e₃, e₄, BuildM.pure_apply]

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

private theorem runSeed (k : ℕ) :
    ∃ q y z t h u, seed 0 1 2 (start k) = ((q,y,z,t,h),u) ∧
      Ext (start k) u 10 4 ∧ Holds u q (fun _ r γ => r ^^^ γ) ∧
      Holds u y (propMask k 0) ∧ Holds u z (carries k 0) ∧
      Holds u t (fun _ _ γ => γ <<< 1) ∧ Holds u h (offset k 0) := by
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
  have vz : Holds s₆ z (carries k 0) := (v₅.keep h₆).congr seed_eq
  obtain ⟨h, u, e₇, h₇, v₇⟩ := runCombine (Z := fun _ _ γ => γ) (firstProp s₆)
    vz v₆ (fun a r => triangular_carryOut a r 0) (fun _ _ => triangular_id)
  have h₃₇ := (((h₃.trans h₄).trans h₅).trans h₆).trans h₇
  refine ⟨q, y, z, t, h, u, ?_, (h₁.trans h₂).trans h₃₇, v₁.keep (h₂.trans h₃₇),
    (v₂.congr ey).keep h₃₇, vz.keep h₇, v₆.keep h₇, v₇.congr ?_⟩
  · simp only [seed, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, e₆, e₇, BuildM.pure_apply]
  · intro a r γ
    simp [evalAct, propWord, carries, carryOut, goubinU, offset, bias]

private theorem runBody (k e m : ℕ) :
    ∃ b u, (body k e m).run' = ([[b,1]], u) ∧
      Ext (start k) u (13 + 16*e + 5*m) (4 + 6*e + 2*m) ∧
      Holds u b (fun a r _ => a ^^^ goubinU a r (m * 2 ^ e + 1)) := by
  obtain ⟨q, y, z, t, h, s₀, e₀, h₀, vq, vy, vz, vt, vh⟩ := runSeed k
  obtain ⟨_, _, _, _, e₁, h₁, vp, _, vw⟩ := runPowers vq vy vh e
  obtain ⟨_, s₂, e₂, h₂, v₂⟩ := runIterate vp vw (vz.keep h₁) m
  have h₁₂ := h₁.trans h₂
  obtain ⟨_, _, e₃, h₃, v₃⟩ := runXor (inputA s₂) (vt.keep h₁₂)
    (secure_first (fun a γ => a ^^^ (γ <<< 1)))
  obtain ⟨_, _, e₄, h₄, v₄⟩ := runShl (v₂.keep h₃) 1
    (secure_triangular (fun a r => triangular_carryOut a r _))
  have hs : Secure (fun a r γ : BitVec k =>
      a ^^^ (γ <<< 1) ^^^ (carryOut a r γ (m * 2 ^ e) <<< 1)) := by
    simp only [unmask]
    exact secure_share (u := fun a r => a ^^^ goubinU a r (m * 2 ^ e + 1))
      (fun x => (triangular_sub x).xor (earlier_carry x _))
  obtain ⟨b, u, e₅, h₅, v₅⟩ := runXor (v₃.keep h₄) v₄ hs
  have h₀₅ := ((h₀.trans h₁₂).trans (h₃.trans h₄)).trans h₅
  refine ⟨b, u, ?_, h₀₅.cast (by omega) (by omega), v₅.congr (fun a r γ => unmask a r γ _)⟩
  have hγ : freshRand (randId 1 2 0) (BuildState.empty (wordSignature k) 3) = (2, start k) := rfl
  have ha : shareId 2 0 0 = 0 := rfl
  have hr : shareId 2 0 1 = 1 := rfl
  simp only [body, BuildM.run', BuildM.bind_apply, hγ, ha, hr, e₀, e₁, e₂, e₃, e₄, e₅,
    BuildM.pure_apply]

/-- The builder checks each gate and both output identifiers. -/
theorem buildOk (k e m : ℕ) : MaskedCircuit.buildOk 1 2 2 1 1 (body k e m) = true := by
  obtain ⟨b, u, eq, h, v⟩ := runBody k e m
  refine Word.buildOk_single (m := 1) (n := 2) (o := 2) (r := 1) (body := body k e m)
    eq (h.step.ok.trans rfl) (h.step.rand.trans rfl) ?_ rfl
  simp [Word.Valid, v.valid, (inputR u).valid]

/-- The circuit has two valid output wires. -/
theorem wellFormed (k e m : ℕ) : (circuit k e m).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk 1 2 2 1 1 _ (buildOk k e m)

/-- Each squaring costs sixteen gates. Each subsequent update costs five gates. -/
theorem size (k e m : ℕ) : (circuit k e m).size = 13 + 16 * e + 5 * m := by
  obtain ⟨b, u, eq, h, _⟩ := runBody k e m
  change (body k e m).run'.2.size = _
  rw [eq]
  exact h.step.size.trans (Nat.zero_add _)

/-- The number of gates that the word signature classifies as XOR nonlinear. -/
theorem nonlinear (k e m : ℕ) :
    (circuit k e m).xorNonlinearCount = 4 + 6 * e + 2 * m := by
  obtain ⟨b, u, eq, h, _⟩ := runBody k e m
  have count (p : Builder k (List (List WireId))) :
      (MaskedCircuit.build 1 2 2 1 1 p).xorNonlinearCount =
        countOps p.run'.2.program (fun op => !op.IsXorAffine) := rfl
  rw [circuit, count]
  rw [eq]
  exact h.step.cost.trans (Nat.zero_add _)

/-- The exact output for all parameters, including a truncated carry recursion. -/
theorem output (k e m : ℕ) (x : Fin 1 → Fin 2 → BitVec k) (γ : Fin 1 → BitVec k) :
    ((circuit k e m).toGadget (wordInterp k)).output x γ 0 =
      ![x 0 0 ^^^ goubinU (x 0 0) (x 0 1) (m * 2 ^ e + 1), x 0 1] := by
  obtain ⟨b, u, eq, _, v⟩ := runBody k e m
  have he : Word.inputs x γ = triple (x 0 0) (x 0 1) (γ 0) := by
    have hx : x = fun _ => ![x 0 0, x 0 1] := by
      funext i j
      rw [Subsingleton.elim i 0]
      fin_cases j <;> rfl
    have hγ : γ = fun _ => γ 0 := by funext i; rw [Subsingleton.elim i 0]
    exact congrArg₂ Word.inputs hx hγ
  apply List.ofFn_injective
  refine (Word.output_list (m := 1) (n := 2) (o := 2) (r := 1)
    (body := body k e m) eq rfl x γ 0).trans ?_
  rw [List.map_cons, List.map_cons, List.map_nil, he]
  exact congrArg₂ List.cons (v.eq (x 0 0) (x 0 1) (γ 0))
    (congrArg (fun a => [a]) ((inputR u).eq (x 0 0) (x 0 1) (γ 0)))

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

private def samples (x : Fin 1 → BitVec k) :
    (BitVec k × BitVec k) ≃
      (((i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (x i)) × (Fin 1 → BitVec k)) where
  toFun p := (fun i => ⟨![x i - p.1, p.1], by
    simp [addEncoding, Fin.sum_univ_two]⟩, fun _ => p.2)
  invFun p := ((p.1 0).1 1, p.2 0)
  left_inv _ := rfl
  right_inv p := by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => ?_)
    · rw [Subsingleton.elim i 0]
      funext j
      fin_cases j
      · have hx := (p.1 0).property
        simp only [addEncoding, Fin.sum_univ_two] at hx
        exact (eq_sub_iff_add_eq.mpr hx).symm
      · rfl
    · rw [Subsingleton.elim i 0]

private theorem inputs_samples (x : Fin 1 → BitVec k) (p : BitVec k × BitVec k) :
    (fun i => ((samples x p).1 i).1) = fun _ => ![x 0 - p.1, p.1] := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

private theorem secure_of_clean (b : Builder k (List (List WireId))) (hs : Clean b.run'.2) :
    IsProbingSecure ((MaskedCircuit.build 1 2 2 1 1 b).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) 1 := by
  apply isProbingSecure_one_of_wire
  intro w x y
  have matchWire (w : Option (Wire 3 b.run'.2.size)) :
      ∃ d : Equiv.Perm (BitVec k × BitVec k), ∀ p,
        (MaskedCircuit.build 1 2 2 1 1 b).wireValue (wordInterp k)
          (fun i => ((samples y (d p)).1 i).1)
          (samples y (d p)).2 w =
        (MaskedCircuit.build 1 2 2 1 1 b).wireValue (wordInterp k)
          (fun i => ((samples x p).1 i).1)
          (samples x p).2 w := by
    cases w with
    | none => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | some w =>
      have hw : Wire.toId w < 3 + b.run'.2.size :=
        (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
      obtain ⟨d, hd⟩ := (hs _ hw (x 0) (y 0)).exists_equiv
      refine ⟨d, fun p => ?_⟩
      rw [← resolve_toId w, inputs_samples, inputs_samples]
      rw [Word.wire_val, Word.wire_val]
      exact hd p
  obtain ⟨d, hd⟩ := matchWire w
  apply sameDist_of_equiv ((samples x).symm.trans (d.trans (samples y)))
  intro z
  obtain ⟨p, rfl⟩ := (samples x).surjective z
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact hd p

/-- Every single wire is secure for all parameters and all word sizes. -/
theorem isProbingSecure (k e m : ℕ) :
    IsProbingSecure ((circuit k e m).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 := by
  apply secure_of_clean (body k e m)
  obtain ⟨b, u, eq, h, _⟩ := runBody k e m
  rw [eq]
  exact h.clean (cleanStart k)

end Masking.A2BCostAlt
