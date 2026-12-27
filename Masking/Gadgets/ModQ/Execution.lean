/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution

/-!
# Execution of circuit builders over `ZMod q`

This file is the counterpart of `Masking.Circuit.Execution` for the arithmetic basis
`modSignature q`. It gives short names for the gates, and it tracks the value of each wire while
the program grows.

## Main definitions

* `Masking.ModQ.add`, `Masking.ModQ.sub`, `Masking.ModQ.mul`: add one gate.
* `Masking.ModQ.valAt s z a`: the value of the wire `a` for the input vector `z`.
* `Masking.ModQ.Covered s Φ`: the function of each wire of the state `s` satisfies `Φ`.
* `Masking.ModQ.Step Φ s t g r d`: the state `t` extends the state `s` with `g` gates,
  `r` random values, and `d` multiplication gates. The step keeps the property `Covered · Φ`.
* `Masking.ModQ.Has s a f`: the wire `a` exists in the state `s`, and its value is `f`.

## Implementation notes

The predicate `Φ` classifies the wires. In the security proofs, `Φ f` says that `f` is the
value of a wire of a semantic gadget. The value of a wire is a function of the input vector only.
Thus `Φ` does not depend on the state.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

namespace ModQ

variable {q N : ℕ}

/-! ### Gates -/

/-- Add an addition gate. -/
def add (a b : WireId) : BuildM (modSignature q) N WireId := emitL .add [a, b]

/-- Add a subtraction gate. -/
def sub (a b : WireId) : BuildM (modSignature q) N WireId := emitL .sub [a, b]

/-- Add a multiplication gate. -/
def mul (a b : WireId) : BuildM (modSignature q) N WireId := emitL .mul [a, b]

/-! ### States and values -/

/-- The state of a builder over `ZMod q`. -/
abbrev State (q N : ℕ) := BuildState (modSignature q) N

/-- A function of the input vector. -/
abbrev Fn (q N : ℕ) := (Fin N → ZMod q) → ZMod q

/-- The value of a wire for an input vector. -/
def valAt (s : State q N) (z : Fin N → ZMod q) (a : WireId) : ZMod q :=
  (resolve N s.size a).elim default (s.program.trace (modInterp q) z)

/-- The value of the circuit input `a`. The result is zero if this input does not exist. -/
def look (z : Fin N → ZMod q) (a : WireId) : ZMod q := if h : a < N then z ⟨a, h⟩ else 0

theorem valAt_input (s : State q N) (z : Fin N → ZMod q) {a : ℕ} (ha : a < N) :
    valAt s z a = look z a := by simp [valAt, resolve, ha, look]

/-- The function of each wire of the state satisfies `Φ`. -/
def Covered (s : State q N) (Φ : Fn q N → Prop) : Prop :=
  ∀ a, a < N + s.size → Φ fun z => valAt s z a

/-- The wire `a` exists, and its value is the function `f`. -/
structure Has (s : State q N) (a : ℕ) (f : Fn q N) : Prop where
  /-- The wire exists. -/
  lt : a < N + s.size
  /-- The value of the wire. -/
  val : ∀ z, valAt s z a = f z

/-- An extension keeps the old wires, records the three costs, and keeps `Covered · Φ`. -/
structure Step (Φ : Fn q N → Prop) (s t : State q N) (g r d : ℕ) : Prop where
  /-- The number of gates. -/
  size : t.size = s.size + g
  /-- The number of random values. -/
  rand : t.nextRand = s.nextRand + r
  /-- The number of multiplication gates. -/
  cost : countOps t.program (fun op => !op.IsAddAffine) =
    countOps s.program (fun op => !op.IsAddAffine) + d
  /-- The flag does not change. -/
  ok : t.ok = s.ok
  /-- The old wires keep their values. -/
  old : ∀ z a, a < N + s.size → valAt t z a = valAt s z a
  /-- The new wires satisfy `Φ` also. -/
  cov : Covered s Φ → Covered t Φ

namespace Step

variable {Φ : Fn q N → Prop} {s t u : State q N} {g r d g' r' d' : ℕ}

theorem refl (s : State q N) : Step Φ s s 0 0 0 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, id⟩

theorem valid (h : Step Φ s t g r d) {a : ℕ} (ha : a < N + s.size) : a < N + t.size := by
  have := h.size
  omega

theorem trans (h : Step Φ s t g r d) (h' : Step Φ t u g' r' d') :
    Step Φ s u (g + g') (r + r') (d + d') where
  size := by rw [h'.size, h.size, Nat.add_assoc]
  rand := by rw [h'.rand, h.rand, Nat.add_assoc]
  cost := by rw [h'.cost, h.cost, Nat.add_assoc]
  ok := h'.ok.trans h.ok
  old z a ha := (h'.old z a (h.valid ha)).trans (h.old z a ha)
  cov := h'.cov ∘ h.cov

theorem cast (h : Step Φ s t g r d) (hg : g = g') (hr : r = r') (hd : d = d') :
    Step Φ s t g' r' d' := hg ▸ hr ▸ hd ▸ h

end Step

theorem Has.keep {Φ : Fn q N → Prop} {s t : State q N} {g r d : ℕ} {a : ℕ} {f : Fn q N}
    (h : Has s a f) (hs : Step Φ s t g r d) : Has t a f :=
  ⟨hs.valid h.lt, fun z => (hs.old z a h.lt).trans (h.val z)⟩

theorem Has.congr {s : State q N} {a : ℕ} {f f' : Fn q N} (h : Has s a f)
    (hf : ∀ z, f z = f' z) : Has s a f' :=
  ⟨h.lt, fun z => (h.val z).trans (hf z)⟩

theorem has_input (s : State q N) {a : ℕ} (ha : a < N) : Has s a fun z => look z a :=
  ⟨Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _), fun z => valAt_input s z ha⟩

/-! ### Rules for the gates -/

section Rules

variable (Φ : Fn q N → Prop) (s : State q N)

/-- A new random value is the next circuit input. -/
theorem run_rand (base : ℕ) (hr : base + s.nextRand < N) :
    ∃ t, freshRand base s = (base + s.nextRand, t) ∧ Step Φ s t 0 1 0 ∧
      Has t (base + s.nextRand) fun z => look z (base + s.nextRand) :=
  ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, id⟩, has_input _ hr⟩

theorem run_emit (op : ModOp q) (args : Fin ((modSignature q).Arity op) → WireId)
    (fs : Fin ((modSignature q).Arity op) → Fn q N) (ha : ∀ i, Has s (args i) (fs i))
    (hΦ : Φ fun z => modInterp q op fun i => fs i z) :
    ∃ t, emit op args s = (N + s.size, t) ∧
      Step Φ s t 1 0 (if !op.IsAddAffine then 1 else 0) ∧
      Has t (N + s.size) fun z => modInterp q op fun i => fs i z := by
  have hv := fun i => (resolve_isSome_iff _ _ _).2 (ha i).lt
  let w := fun i => (resolve N s.size (args i)).get (hv i)
  have hw : ∀ i, resolve N s.size (args i) = some (w i) := fun _ => (Option.some_get _).symm
  obtain ⟨hs, ho, he⟩ := emit_size_of_wellFormed op args s fun i => (ha i).lt
  have old : ∀ z a, a < N + s.size → valAt (emit op args s).2 z a = valAt s z a := by
    intro z a h
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).2 h)
    obtain ⟨v', hv'', eq⟩ := emit_trace_old (modInterp q) op args s z a v hv'
    simpa only [valAt, hv'', hv', Option.elim_some] using eq
  have new : Has (emit op args s).2 (N + s.size) fun z => modInterp q op fun i => fs i z := by
    refine ⟨by omega, fun z => ?_⟩
    obtain ⟨v, hv', eq⟩ := emit_trace_new (modInterp q) op args s z w hw
    rw [he] at hv'
    have hargs : (fun i => s.program.trace (modInterp q) z (w i)) = fun i => fs i z := by
      funext i
      simpa only [valAt, hw, Option.elim_some] using (ha i).val z
    simp only [valAt, hv', Option.elim_some, eq, hargs]
  refine ⟨(emit op args s).2, Prod.ext he rfl, ⟨hs, ?_, ?_, ho, old, ?_⟩, new⟩
  · unfold emit
    rw [dite_eq_left hv]
    rfl
  · unfold emit
    rw [dite_eq_left hv]
    exact countOps_gate _ _ _
  · intro hc a h
    by_cases hlt : a < N + s.size
    · rw [funext fun z => old z a hlt]
      exact hc a hlt
    · obtain rfl : a = N + s.size := by omega
      rw [funext new.val]
      exact hΦ

variable {s} {a b : ℕ} {f g : Fn q N}

private theorem run_binary (op : ModOp q) (har : (modSignature q).Arity op = 2)
    (ha : Has s a f) (hb : Has s b g)
    (F : ZMod q → ZMod q → ZMod q)
    (hF : ∀ v : Fin ((modSignature q).Arity op) → ZMod q,
      modInterp q op v = F (v (Fin.cast har.symm 0)) (v (Fin.cast har.symm 1)))
    (hΦ : Φ fun z => F (f z) (g z)) :
    ∃ c t, emitL op [a, b] s = (c, t) ∧
      Step Φ s t 1 0 (if !op.IsAddAffine then 1 else 0) ∧ Has t c fun z => F (f z) (g z) := by
  have hfs : ∀ i : Fin ((modSignature q).Arity op),
      Has s ([a, b].getD i.val 0) (if i.val = 0 then f else g) := by
    intro i
    have hi : i.val < 2 := i.isLt.trans_eq har
    obtain h | h : i.val = 0 ∨ i.val = 1 := by omega
    · simpa [h] using ha
    · simpa [h] using hb
  have he : (fun z => modInterp q op fun i => (if i.val = 0 then f else g) z) =
      fun z => F (f z) (g z) := by
    funext z
    rw [hF]
    simp
  obtain ⟨t, et, ht, hc⟩ := run_emit Φ s op _ _ hfs (by rw [he]; exact hΦ)
  refine ⟨_, t, ?_, ht, by rw [he] at hc; exact hc⟩
  unfold emitL
  rw [ite_eq_left (show [a, b].length = (modSignature q).Arity op from har.symm)]
  exact et

theorem run_add (ha : Has s a f) (hb : Has s b g) (hΦ : Φ fun z => f z + g z) :
    ∃ c t, add a b s = (c, t) ∧ Step Φ s t 1 0 0 ∧ Has t c fun z => f z + g z :=
  run_binary Φ .add rfl ha hb (· + ·) (fun _ => rfl) hΦ

theorem run_sub (ha : Has s a f) (hb : Has s b g) (hΦ : Φ fun z => f z - g z) :
    ∃ c t, sub a b s = (c, t) ∧ Step Φ s t 1 0 0 ∧ Has t c fun z => f z - g z :=
  run_binary Φ .sub rfl ha hb (· - ·) (fun _ => rfl) hΦ

theorem run_mul (ha : Has s a f) (hb : Has s b g) (hΦ : Φ fun z => f z * g z) :
    ∃ c t, mul a b s = (c, t) ∧ Step Φ s t 1 0 1 ∧ Has t c fun z => f z * g z :=
  run_binary Φ .mul rfl ha hb (· * ·) (fun _ => rfl) hΦ

end Rules

/-! ### The standard layout -/

section Layout

variable {m n o r : ℕ}

/-- The input vector of the standard layout. -/
def inputs (x : Fin m → Fin n → ZMod q) (ρ : Fin r → ZMod q) (i : Fin (m * n + r)) : ZMod q :=
  match stdSrc m n r i with
  | .inl p => x p.1 p.2
  | .inr u => ρ u

theorem shareId_lt (r : ℕ) (i : Fin m) (j : Fin n) : shareId n i j < m * n + r := by
  have h : j.val + n * i.val < m * n := (finProdFinEquiv (i, j)).isLt
  change n * i.val + j.val < m * n + r
  omega

theorem look_share (x : Fin m → Fin n → ZMod q) (ρ : Fin r → ZMod q) (i : Fin m) (j : Fin n) :
    look (inputs x ρ) (shareId n i j) = x i j := by
  have h := shareId_lt r i j
  rw [look, dite_eq_left h, inputs, stdSrc_shareId m n r i j]

theorem look_rand (x : Fin m → Fin n → ZMod q) (ρ : Fin r → ZMod q) {u : ℕ} (hu : u < r) :
    look (inputs x ρ) (randId m n u) = ρ ⟨u, hu⟩ := by
  have h : randId m n u < m * n + r := Nat.add_lt_add_left hu _
  rw [look, dite_eq_left h, inputs, stdSrc_randId m n r ⟨u, hu⟩]

/-- Each circuit input is a share or a random value. -/
theorem input_cases {a : ℕ} (ha : a < m * n + r) :
    (∃ (i : Fin m) (j : Fin n), ∀ (x : Fin m → Fin n → ZMod q) (ρ : Fin r → ZMod q),
      look (inputs x ρ) a = x i j) ∨
    ∃ u : Fin r, ∀ (x : Fin m → Fin n → ZMod q) (ρ : Fin r → ZMod q),
      look (inputs x ρ) a = ρ u := by
  cases h : stdSrc m n r ⟨a, ha⟩ with
  | inl p => exact .inl ⟨p.1, p.2, fun x ρ => by rw [look, dite_eq_left ha, inputs, h]⟩
  | inr u => exact .inr ⟨u, fun x ρ => by rw [look, dite_eq_left ha, inputs, h]⟩

/-- The empty program is covered when `Φ` holds for each circuit input. -/
theorem covered_empty {Φ : Fn q N → Prop} (h : ∀ a, a < N → Φ fun z => look z a) :
    Covered (BuildState.empty (modSignature q) N) Φ := by
  intro a ha
  have ha' : a < N := ha
  rw [funext fun z => valAt_input _ z ha']
  exact h a ha'

variable {body : BuildM (modSignature q) (m * n + r) (List (List WireId))}

theorem wire_val (body : BuildM (modSignature q) (m * n + r) (List (List WireId)))
    (x : Fin m → Fin n → ZMod q) (ρ : Fin r → ZMod q) (a : WireId) :
    (MaskedCircuit.build m n o 1 r body).wireValue (modInterp q) x ρ
      (resolve (m * n + r) body.run'.2.size a) = valAt body.run'.2 (inputs x ρ) a := by
  have hx : (MaskedCircuit.build m n o 1 r body).inputVec x ρ = inputs x ρ := by
    funext i
    simp only [MaskedCircuit.inputVec, MaskedCircuit.build, inputs]
    cases stdSrc m n r i <;> rfl
  unfold valAt
  cases resolve (m * n + r) body.run'.2.size a with
  | none => rfl
  | some w => exact congrArg (fun y => body.run'.2.program.trace (modInterp q) y w) hx

/-- Each wire of the circuit is the constant wire or a wire of the final state. -/
theorem wire_cases {ys : List WireId} {t : State q (m * n + r)} (e : body.run' = ([ys], t))
    (w : Option (Wire (MaskedCircuit.build m n o 1 r body).inputCount
      (MaskedCircuit.build m n o 1 r body).size)) :
    w = none ∨ ∃ a, a < m * n + r + t.size ∧
      ∀ (x : Fin m → Fin n → ZMod q) (ρ : Fin r → ZMod q),
        ((MaskedCircuit.build m n o 1 r body).toGadget (modInterp q)).wire w x ρ =
          valAt t (inputs x ρ) a := by
  cases w with
  | none => exact .inl rfl
  | some w =>
    right
    let v : Wire (m * n + r) body.run'.2.size := w
    obtain ⟨a, ha⟩ : ∃ a, a = Wire.toId v := ⟨_, rfl⟩
    have hr : resolve (m * n + r) body.run'.2.size a = some v := by
      rw [ha]
      exact resolve_toId v
    have hlt := (resolve_isSome_iff (m * n + r) body.run'.2.size a).mp
      (Option.isSome_iff_exists.mpr ⟨v, hr⟩)
    have ht : body.run'.2 = t := congrArg Prod.snd e
    refine ⟨a, ht ▸ hlt, fun x ρ => ?_⟩
    exact (congrArg ((MaskedCircuit.build m n o 1 r body).wireValue (modInterp q) x ρ)
      hr).symm.trans ((wire_val (o := o) body x ρ a).trans
        (congrArg (fun u => valAt u (inputs x ρ) a) ht))

/-- The output shares are the wires that the program returns. -/
theorem output_val {ys : Fin o → WireId} {t : State q (m * n + r)}
    (e : body.run' = ([List.ofFn ys], t)) (x : Fin m → Fin n → ZMod q) (ρ : Fin r → ZMod q)
    (i : Fin 1) (j : Fin o) :
    ((MaskedCircuit.build m n o 1 r body).toGadget (modInterp q)).output x ρ i j =
      valAt t (inputs x ρ) (ys j) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [Gadget.output, MaskedCircuit.toGadget, MaskedCircuit.build, e, Fin.val_zero,
    List.getElem?_cons_zero, Option.bind_some, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Fin.eta]
  exact (wire_val (o := o) body x ρ (ys j)).trans (by rw [e])

theorem buildOk_ofFn {ys : Fin o → WireId} {t : State q (m * n + r)}
    (e : body.run' = ([List.ofFn ys], t)) (hok : t.ok = true) (hr : t.nextRand = r)
    (hy : ∀ j, ys j < m * n + r + t.size) :
    MaskedCircuit.buildOk m n o 1 r body = true := by
  simp [MaskedCircuit.buildOk, e, hok, hr, List.all_eq_true, resolve_isSome_iff, List.mem_ofFn]
  exact hy

end Layout

end ModQ

end Masking
