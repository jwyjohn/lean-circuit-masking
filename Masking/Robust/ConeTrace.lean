/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Robust.MultDefs

/-!
# Values and glitch cones of a program with loops

The kernel can evaluate the glitch-extended probes of one fixed circuit. For a circuit with `n`
shares, a proof must follow the program. This file gives the necessary statements for programs on
the bit-level basis with registers.

For each wire of a builder state, the statements follow two items:

* the value of the wire, as a function of the circuit inputs;
* a set of functions that contains the value of each wire in its glitch cone.

## Main definitions

* `Masking.ConeTrace.Has s a f S`: the wire `a` has the value `f`, and each wire in its glitch cone
  has a value in the set `S`.
* `Masking.ConeTrace.Covered L s`: for each wire of the state `s`, the values of its glitch cone
  are in one set of the family `L`.
* `Masking.ConeTrace.Grows s t g r`: the state `t` has `g` more gates and `r` more registers than
  `s`, and it keeps the values and the glitch cones of the old wires.

## Main statements

* `Masking.ConeTrace.run_not`, `Masking.ConeTrace.run_xor`, `Masking.ConeTrace.run_and`: the glitch
  cone of a combinational gate is the union of the cones of its arguments.
* `Masking.ConeTrace.run_reg`: the glitch cone of a register has one value only.
-/

@[expose] public section

namespace Masking.ConeTrace

open Cslib.Circuits

variable {N : ℕ}

/-- The builder states of the bit-level basis with registers. -/
abbrev State (N : ℕ) := BuildState (regSignature boolSignature) N

/-- The functions of the circuit inputs. -/
abbrev Fun (N : ℕ) := (Fin N → Bool) → Bool

/-- The value of a wire, as a function of the circuit inputs. -/
def val (s : State N) (a : ℕ) : Fun N := fun y =>
  (resolve N s.size a).elim false (s.program.trace (regInterp boolInterp) y)

/-- Each wire in the glitch cone of `a` has a value in `S`. -/
def Cone (s : State N) (a : ℕ) (S : Set (Fun N)) : Prop :=
  ∀ w, resolve N s.size a = some w → ∀ v ∈ glitchWire s.program (isRegGate s.program) w,
    (fun y => s.program.trace (regInterp boolInterp) y v) ∈ S

/-- The number of registers of a state. -/
def regs (s : State N) : ℕ := (Finset.univ.filter fun j => isRegGate s.program j = true).card

/-- The wire `a` exists, it has the value `f`, and each wire in its glitch cone has a value
in `S`. -/
structure Has (s : State N) (a : ℕ) (f : Fun N) (S : Set (Fun N)) : Prop where
  /-- The wire exists. -/
  lt : a < N + s.size
  /-- The value of the wire. -/
  val_eq : val s a = f
  /-- The values of the glitch cone. -/
  cone : Cone s a S

/-- For each wire, the values of its glitch cone are in one set of the family `L`. -/
def Covered (L : Set (Set (Fun N))) (s : State N) : Prop :=
  ∀ a < N + s.size, ∃ S ∈ L, Cone s a S

/-- The state `t` has `g` more gates and `r` more registers than `s`, and it keeps the values and
the glitch cones of the old wires. -/
structure Grows (s t : State N) (g r : ℕ) : Prop where
  /-- The number of gates. -/
  size : t.size = s.size + g
  /-- The number of registers. -/
  regs : regs t = regs s + r
  /-- The flag of the builder. -/
  ok : t.ok = s.ok
  /-- The number of random values. -/
  nextRand : t.nextRand = s.nextRand
  /-- The values of the old wires. -/
  keep_val : ∀ a < N + s.size, val t a = val s a
  /-- The glitch cones of the old wires. -/
  keep_cone : ∀ a < N + s.size, ∀ S, Cone s a S → Cone t a S

/-- A program with no gates keeps the state. -/
theorem Grows.refl (s : State N) : Grows s s 0 0 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ h => h⟩

/-- The old wires exist in the new state. -/
theorem Grows.lt {s t : State N} {g r : ℕ} (h : Grows s t g r) {a : ℕ}
    (ha : a < N + s.size) : a < N + t.size := by
  have := h.size
  omega

/-- Two programs, one after the other. The numbers of gates and of registers add. -/
theorem Grows.trans {s t u : State N} {g g' r r' : ℕ} (h : Grows s t g r) (h' : Grows t u g' r') :
    Grows s u (g + g') (r + r') where
  size := by rw [h'.size, h.size, Nat.add_assoc]
  regs := by rw [h'.regs, h.regs, Nat.add_assoc]
  ok := h'.ok.trans h.ok
  nextRand := h'.nextRand.trans h.nextRand
  keep_val a ha := (h'.keep_val a (h.lt ha)).trans (h.keep_val a ha)
  keep_cone a ha S hS := h'.keep_cone a (h.lt ha) S (h.keep_cone a ha S hS)

/-- The statement on an old wire stays true in the new state. -/
theorem Has.keep {s t : State N} {g r : ℕ} {a : ℕ} {f : Fun N} {S : Set (Fun N)}
    (h : Has s a f S) (hg : Grows s t g r) : Has t a f S :=
  ⟨hg.lt h.lt, (hg.keep_val a h.lt).trans h.val_eq, hg.keep_cone a h.lt S h.cone⟩

/-- A larger set for the values of the glitch cone is permitted. -/
theorem Has.mono {s : State N} {a : ℕ} {f : Fun N} {S T : Set (Fun N)} (h : Has s a f S)
    (hS : S ⊆ T) : Has s a f T :=
  ⟨h.lt, h.val_eq, fun w hw v hv => hS (h.cone w hw v hv)⟩

/-- The value and the glitch cone of a circuit input. -/
theorem has_input (s : State N) (a : ℕ) (ha : a < N) :
    Has s a (fun y => y ⟨a, ha⟩) {fun y => y ⟨a, ha⟩} := by
  have hr : resolve N s.size a = some (.input ⟨a, ha⟩) := by simp [resolve, ha]
  refine ⟨by omega, funext fun y => by simp [val, hr], fun w hw v hv => ?_⟩
  obtain rfl := Option.some.inj (hr.symm.trans hw)
  rw [glitchWire_input, Finset.mem_singleton] at hv
  subst hv
  rfl

/-! ### One gate -/

private theorem regs_gate {s : State N} (line : Line (regSignature boolSignature) N s.size)
    (ok : Bool) (nr : ℕ) :
    regs ⟨s.size + 1, s.program.gate line, ok, nr⟩ = regs s + if line.op.isReg then 1 else 0 := by
  simp only [regs, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by simp [isRegGate]
  · simp [isRegGate]

/-- One new gate. -/
theorem run_emitL (s : State N) (op : RegOp BoolOp) (args : List ℕ)
    (len : args.length = (regSignature boolSignature).Arity op)
    (ha : ∀ a ∈ args, a < N + s.size) :
    ∃ t, emitL (σ := regSignature boolSignature) op args s = (N + s.size, t) ∧
      Grows s t 1 (if op.isReg then 1 else 0) ∧
      (val t (N + s.size) = fun y =>
        regInterp boolInterp op fun i => val s (args.getD i.val 0) y) ∧
      (op.isReg = false → ∀ S, (∀ a ∈ args, Cone s a S) → Cone t (N + s.size) S) ∧
      (op.isReg = true → Cone t (N + s.size) {val t (N + s.size)}) := by
  have hsome : ∀ i : Fin ((regSignature boolSignature).Arity op),
      (resolve N s.size (args.getD i.val 0)).isSome := by
    intro i
    have hi : i.val < args.length := len.symm ▸ i.isLt
    rw [← List.getElem_eq_getD (h := hi)]
    exact (resolve_isSome_iff _ _ _).mpr (ha _ (List.getElem_mem hi))
  let line : Line (regSignature boolSignature) N s.size :=
    ⟨op, fun i => (resolve N s.size (args.getD i.val 0)).get (hsome i)⟩
  let t : State N := ⟨s.size + 1, s.program.gate line, s.ok, s.nextRand⟩
  have hreg : (fun i : Fin s.size => isRegGate (s.program.gate line) i.castSucc) =
      isRegGate s.program := funext fun i => by simp [isRegGate]
  have old {a : ℕ} {w : Wire N (s.size + 1)} (h : a < N + s.size)
      (hw : resolve N (s.size + 1) a = some w) :
      ∃ w', resolve N s.size a = some w' ∧ w = w'.castSucc := by
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).mpr h)
    have e : Wire.toId w'.castSucc = a := by
      rw [← toId_of_resolve hw']
      cases w' <;> rfl
    refine ⟨w', hw', ?_⟩
    rw [← e, resolve_toId] at hw
    exact (Option.some.inj hw).symm
  have hl : resolve N (s.size + 1) (N + s.size) = some (.gate (Fin.last s.size)) :=
    resolve_toId (.gate (Fin.last s.size))
  have hval : val t (N + s.size) = fun y =>
      (s.program.gate line).trace (regInterp boolInterp) y (.gate (Fin.last s.size)) :=
    funext fun y => by simp only [val, t, hl, Option.elim_some]
  refine ⟨t, ?_, ⟨rfl, regs_gate line _ _, rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [emitL, len, ↓reduceIte, emit]
    rw [dite_eq_left hsome]
  · intro a h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
      ((resolve_isSome_iff N (s.size + 1) a).mpr (Nat.lt_succ_of_lt h))
    obtain ⟨w', hw', rfl⟩ := old h hw
    funext y
    simp only [val, t, hw, hw', Option.elim_some, Program.trace_gate_castSucc]
  · intro a h S hS w hw v hv
    obtain ⟨w', hw', rfl⟩ := old h hw
    rw [glitchWire_castSucc, hreg] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    simp only [t, Program.trace_gate_castSucc]
    exact hS w' hw' u hu
  · rw [hval]
    funext y
    simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last]
    refine congrArg (regInterp boolInterp op) (funext fun i => ?_)
    rw [val, ← Option.some_get (hsome i)]
    rfl
  · intro ho S hS w hw v hv
    obtain rfl := Option.some.inj (hl.symm.trans hw)
    have hn : ¬ isRegGate (s.program.gate line) (Fin.last s.size) = true := by
      simp [isRegGate, line, ho]
    rw [glitchWire_gate, glitchCone_last, ite_eq_right hn, hreg] at hv
    obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    simp only [t, Program.trace_gate_castSucc]
    have hi : i.val < args.length := len.symm ▸ i.isLt
    refine hS (args.getD i.val 0) ?_ _ (Option.some_get (hsome i)).symm u hu
    rw [← List.getElem_eq_getD (h := hi)]
    exact List.getElem_mem hi
  · intro ho w hw v hv
    obtain rfl := Option.some.inj (hl.symm.trans hw)
    have hn : isRegGate (s.program.gate line) (Fin.last s.size) = true := by
      simp [isRegGate, line, ho]
    rw [glitchWire_gate, glitchCone_last, ite_eq_left hn, Finset.mem_singleton] at hv
    rw [hval, hv]
    rfl

/-- One new gate keeps the property `Covered`, if the values of its glitch cone are in one set of
the family `L`. -/
theorem Covered.push {L : Set (Set (Fun N))} {s t : State N} {r : ℕ} (h : Covered L s)
    (hg : Grows s t 1 r) {S : Set (Fun N)} (hS : S ∈ L) (hc : Cone t (N + s.size) S) :
    Covered L t := by
  intro a ha
  have hs := hg.size
  by_cases hb : a < N + s.size
  · obtain ⟨T, hT, hc⟩ := h a hb
    exact ⟨T, hT, hg.keep_cone a hb T hc⟩
  · obtain rfl : a = N + s.size := by omega
    exact ⟨S, hS, hc⟩

variable {L : Set (Set (Fun N))} {s : State N} {a b : ℕ} {f g : Fun N} {S T : Set (Fun N)}

/-- A register: its glitch cone has one value only. -/
theorem run_reg (hs : Covered L s) (ha : Has s a f S) (hL : {f} ∈ L) :
    ∃ t c, RegBit.reg a s = (c, t) ∧ Grows s t 1 1 ∧ Covered L t ∧ Has t c f {f} := by
  obtain ⟨t, e, hg, hv, _, hc⟩ := run_emitL s .reg [a] rfl (by simpa using ha.lt)
  have hv' : val t (N + s.size) = f := hv.trans ha.val_eq
  have hc := hc rfl
  rw [hv'] at hc
  have := hg.size
  exact ⟨t, _, e, hg, hs.push hg hL hc, ⟨by omega, hv', hc⟩⟩

/-- A NOT gate: its glitch cone is the glitch cone of its argument. -/
theorem run_not (hs : Covered L s) (ha : Has s a f S) (hL : S ∈ L) :
    ∃ t c, RegBit.not a s = (c, t) ∧ Grows s t 1 0 ∧ Covered L t ∧
      Has t c (fun y => !f y) S := by
  obtain ⟨t, e, hg, hv, hc, _⟩ := run_emitL s (.gate .not) [a] rfl (by simpa using ha.lt)
  have hc := hc rfl S (by simpa using ha.cone)
  have := hg.size
  refine ⟨t, _, e, hg, hs.push hg hL hc, ⟨by omega, hv.trans ?_, hc⟩⟩
  rw [← ha.val_eq]
  rfl

/-- An XOR gate: its glitch cone is the union of the glitch cones of its arguments. -/
theorem run_xor (hs : Covered L s) (ha : Has s a f S) (hb : Has s b g T) (hL : S ∪ T ∈ L) :
    ∃ t c, RegBit.xor a b s = (c, t) ∧ Grows s t 1 0 ∧ Covered L t ∧
      Has t c (fun y => f y ^^ g y) (S ∪ T) := by
  obtain ⟨t, e, hg, hv, hc, _⟩ := run_emitL s (.gate .xor) [a, b] rfl
    (by simpa using ⟨ha.lt, hb.lt⟩)
  have hc := hc rfl (S ∪ T) (by
    simpa using ⟨(ha.mono Set.subset_union_left).cone, (hb.mono Set.subset_union_right).cone⟩)
  have := hg.size
  refine ⟨t, _, e, hg, hs.push hg hL hc, ⟨by omega, hv.trans ?_, hc⟩⟩
  rw [← ha.val_eq, ← hb.val_eq]
  rfl

/-- An AND gate: its glitch cone is the union of the glitch cones of its arguments. -/
theorem run_and (hs : Covered L s) (ha : Has s a f S) (hb : Has s b g T) (hL : S ∪ T ∈ L) :
    ∃ t c, RegBit.and a b s = (c, t) ∧ Grows s t 1 0 ∧ Covered L t ∧
      Has t c (fun y => f y && g y) (S ∪ T) := by
  obtain ⟨t, e, hg, hv, hc, _⟩ := run_emitL s (.gate .and) [a, b] rfl
    (by simpa using ⟨ha.lt, hb.lt⟩)
  have hc := hc rfl (S ∪ T) (by
    simpa using ⟨(ha.mono Set.subset_union_left).cone, (hb.mono Set.subset_union_right).cone⟩)
  have := hg.size
  refine ⟨t, _, e, hg, hs.push hg hL hc, ⟨by omega, hv.trans ?_, hc⟩⟩
  rw [← ha.val_eq, ← hb.val_eq]
  rfl

end Masking.ConeTrace
