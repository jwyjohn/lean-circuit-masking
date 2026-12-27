/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution
public import Masking.Gadgets.TableA2B.Arith

/-!
# Execution of circuits with a table lookup

The file `Masking.Circuit.Execution` tracks the values of word circuits. This file does the same
for the basis with a table lookup.

The values of the wires are functions on a sample space `X`. The function `inp` gives the input
vector of the circuit for each sample point.

## Main definitions

* `Masking.Tab.valAt`: the value of a wire.
* `Masking.Tab.Step`: an extension of a program that keeps the values of all old wires.
* `Masking.Tab.Has inp z i f`: the wire `i` exists and has the value `f x` at each sample point.
* `Masking.Tab.Good inp P z`: the value of each wire has the property `P`.
-/

@[expose] public section

namespace Masking.Tab

open Cslib.Circuits
open Chunk (low rep)

variable {K d N : ℕ}

/-- The state of the builder. -/
abbrev State (K d N : ℕ) := BuildState (tableSignature K d) N

/-- The value of a wire for an input vector. -/
def valAt (s : State K d N) (x : Fin N → BitVec K) (a : WireId) : BitVec K :=
  (resolve N s.size a).elim default (s.program.trace (tableInterp K d) x)

/-- The value of an input wire. -/
theorem valAt_input (s : State K d N) (x : Fin N → BitVec K) (a : WireId) (ha : a < N) :
    valAt s x a = x ⟨a, ha⟩ := by simp [valAt, resolve, ha]

/-- An extension of a program with `g` gates and `r` random inputs. It keeps all old values. -/
structure Step (s t : State K d N) (g r : ℕ) : Prop where
  size : t.size = s.size + g
  rand : t.nextRand = s.nextRand + r
  ok : t.ok = s.ok
  old : ∀ x a, a < N + s.size → valAt t x a = valAt s x a

/-- The extension without gates. -/
theorem Step.refl (s : State K d N) : Step s s 0 0 := ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- Two extensions together. -/
theorem Step.trans {s t u : State K d N} {g r g' r' : ℕ} (h : Step s t g r)
    (h' : Step t u g' r') : Step s u (g + g') (r + r') where
  size := by rw [h'.size, h.size, Nat.add_assoc]
  rand := by rw [h'.rand, h.rand, Nat.add_assoc]
  ok := h'.ok.trans h.ok
  old x a ha := (h'.old x a (by rw [h.size]; omega)).trans (h.old x a ha)

/-- Change the form of the counts. -/
theorem Step.cast {s t : State K d N} {g r g' r' : ℕ} (h : Step s t g r) (hg : g = g')
    (hr : r = r') : Step s t g' r' := hg ▸ hr ▸ h

/-- An extension keeps the wires of a program. -/
theorem Step.lt {s t : State K d N} {g r : ℕ} (h : Step s t g r) {a : WireId}
    (ha : a < N + s.size) : a < N + t.size := by
  rw [h.size, ← Nat.add_assoc]
  exact Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)

/-- The wire of a new gate exists. -/
theorem Step.last {s t : State K d N} {r : ℕ} (h : Step s t 1 r) : N + s.size < N + t.size := by
  rw [h.size]
  exact Nat.lt_succ_self _

/-- Run the first part of a program, then the rest. This form does not duplicate the first
part. -/
theorem bind_eq {σ : Signature.{0}} {α β : Type} {f : BuildM σ N α} {g : α → BuildM σ N β}
    {s t : BuildState σ N} {a : α} {r : β × BuildState σ N}
    (h : f s = (a, t)) (h' : g a t = r) : (f >>= g) s = r := by
  rw [BuildM.bind_apply, h]
  exact h'

/-- Run the declaration of a random input. -/
theorem run_rand (s : State K d N) (base : ℕ) :
    ∃ t, freshRand base s = (base + s.nextRand, t) ∧ Step s t 0 1 :=
  ⟨_, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- Run one gate. -/
theorem run_emitL (s : State K d N) (op : TableOp K d) (args : List WireId)
    (len : args.length = (tableSignature K d).Arity op) (ha : ∀ a ∈ args, a < N + s.size) :
    ∃ t, emitL op args s = (N + s.size, t) ∧ Step s t 1 0 ∧
      ∀ x, valAt t x (N + s.size) =
        tableInterp K d op (fun i => valAt s x (args.getD i.val 0)) := by
  have hv : ∀ i : Fin ((tableSignature K d).Arity op), args.getD i.val 0 < N + s.size := by
    intro i
    have hi : i.val < args.length := len.symm ▸ i.isLt
    rw [← List.getElem_eq_getD (h := hi)]
    exact ha _ (List.getElem_mem hi)
  unfold emitL
  rw [ite_eq_left len]
  have hr := fun i => (resolve_isSome_iff _ _ _).2 (hv i)
  let w := fun i => (resolve N s.size (args.getD i.val 0)).get (hr i)
  have hw : ∀ i, resolve N s.size (args.getD i.val 0) = some (w i) :=
    fun _ => (Option.some_get _).symm
  obtain ⟨hs, ho, he⟩ := emit_size_of_wellFormed op (fun i => args.getD i.val 0) s hv
  refine ⟨(emit op (fun i => args.getD i.val 0) s).2, Prod.ext he rfl, ⟨hs, ?_, ho, ?_⟩, ?_⟩
  · unfold emit
    rw [dite_eq_left hr]
    rfl
  · intro x a h
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).2 h)
    obtain ⟨v', hv'', eq⟩ := emit_trace_old (tableInterp K d) op
      (fun i => args.getD i.val 0) s x a v hv'
    simpa only [valAt, hv'', hv', Option.elim_some] using eq
  · intro x
    obtain ⟨v, hv', eq⟩ := emit_trace_new (tableInterp K d) op _ s x w hw
    rw [he] at hv'
    simp only [valAt, hv', hw, Option.elim_some, eq]

/-! ### Wires as functions on a sample space -/

section Track

variable {X : Type*} {inp : X → Fin N → BitVec K} {z z' : State K d N}

/-- The wire `i` exists and has the value `f x` at each sample point `x`. -/
structure Has (inp : X → Fin N → BitVec K) (z : State K d N) (i : WireId) (f : X → BitVec K) :
    Prop where
  lt : i < N + z.size
  val : ∀ x, valAt z (inp x) i = f x

/-- An extension of the program keeps the value of a wire. -/
theorem Has.mono {g r : ℕ} (h : Step z z' g r) {i : WireId} {f : X → BitVec K}
    (hi : Has inp z i f) : Has inp z' i f :=
  ⟨h.lt hi.lt, fun x => (h.old _ _ hi.lt).trans (hi.val x)⟩

/-- Change the form of the value of a wire. -/
theorem Has.congr {i : WireId} {f g : X → BitVec K} (hi : Has inp z i f) (h : ∀ x, f x = g x) :
    Has inp z i g := ⟨hi.lt, fun x => (hi.val x).trans (h x)⟩

/-- The value of each wire has the property `P`. -/
def Good (inp : X → Fin N → BitVec K) (P : (X → BitVec K) → Prop) (z : State K d N) : Prop :=
  ∀ i < N + z.size, P (fun x => valAt z (inp x) i)

variable {P : (X → BitVec K) → Prop}

/-- A program without gates is good when each input has the property. -/
theorem Good.of_size_zero (hz : z.size = 0) (h : ∀ i : Fin N, P (fun x => inp x i)) :
    Good inp P z := by
  intro i hi
  rw [hz] at hi
  have e : (fun x => valAt z (inp x) i) = fun x => inp x ⟨i, hi⟩ :=
    funext fun x => valAt_input z (inp x) i hi
  rw [e]
  exact h ⟨i, hi⟩

/-- A new wire whose value has the property keeps a program good. -/
theorem Good.step {r : ℕ} (hz : Good inp P z) (h : Step z z' 1 r) {f : X → BitVec K}
    (hf : P f) (hv : Has inp z' (N + z.size) f) : Good inp P z' := by
  intro i hi
  rw [h.size] at hi
  by_cases he : i < N + z.size
  · simpa only [h.old _ _ he] using hz i he
  · rw [show i = N + z.size by omega]
    simpa only [hv.val] using hf

variable {i j : WireId} {f g : X → BitVec K}

/-- Run a constant gate. -/
theorem run_const (z : State K d N) (v : BitVec K) :
    ∃ z', const v z = (N + z.size, z') ∧ Step z z' 1 0 ∧ Has inp z' (N + z.size) (fun _ => v) := by
  obtain ⟨z', e, h, hw⟩ := run_emitL z (.word (.const v)) [] rfl (by simp)
  exact ⟨z', e, h, h.last, fun x => hw _⟩

/-- Run a left shift gate. -/
theorem Has.shl (hi : Has inp z i f) (n : ℕ) :
    ∃ z', Tab.shl i n z = (N + z.size, z') ∧ Step z z' 1 0 ∧
      Has inp z' (N + z.size) (fun x => f x <<< n) := by
  obtain ⟨z', e, h, hw⟩ := run_emitL z (.word (.shl n)) [i] rfl (by simpa using hi.lt)
  refine ⟨z', e, h, h.last, fun x => (hw _).trans ?_⟩
  change valAt z (inp x) i <<< n = _
  rw [hi.val]

/-- Run a right shift gate. -/
theorem Has.shr (hi : Has inp z i f) (n : ℕ) :
    ∃ z', Tab.shr i n z = (N + z.size, z') ∧ Step z z' 1 0 ∧
      Has inp z' (N + z.size) (fun x => f x >>> n) := by
  obtain ⟨z', e, h, hw⟩ := run_emitL z (.word (.shr n)) [i] rfl (by simpa using hi.lt)
  refine ⟨z', e, h, h.last, fun x => (hw _).trans ?_⟩
  change valAt z (inp x) i >>> n = _
  rw [hi.val]

/-- Run an XOR gate. -/
theorem Has.xor (hi : Has inp z i f) (hj : Has inp z j g) :
    ∃ z', Tab.xor i j z = (N + z.size, z') ∧ Step z z' 1 0 ∧
      Has inp z' (N + z.size) (fun x => f x ^^^ g x) := by
  obtain ⟨z', e, h, hw⟩ := run_emitL z (.word .xor) [i, j] rfl (by simp [hi.lt, hj.lt])
  refine ⟨z', e, h, h.last, fun x => (hw _).trans ?_⟩
  change valAt z (inp x) i ^^^ valAt z (inp x) j = _
  rw [hi.val, hj.val]

/-- Run an AND gate. -/
theorem Has.and (hi : Has inp z i f) (hj : Has inp z j g) :
    ∃ z', Tab.and i j z = (N + z.size, z') ∧ Step z z' 1 0 ∧
      Has inp z' (N + z.size) (fun x => f x &&& g x) := by
  obtain ⟨z', e, h, hw⟩ := run_emitL z (.word .and) [i, j] rfl (by simp [hi.lt, hj.lt])
  refine ⟨z', e, h, h.last, fun x => (hw _).trans ?_⟩
  change valAt z (inp x) i &&& valAt z (inp x) j = _
  rw [hi.val, hj.val]

/-- Run an addition gate. -/
theorem Has.add (hi : Has inp z i f) (hj : Has inp z j g) :
    ∃ z', Tab.add i j z = (N + z.size, z') ∧ Step z z' 1 0 ∧
      Has inp z' (N + z.size) (fun x => f x + g x) := by
  obtain ⟨z', e, h, hw⟩ := run_emitL z (.word .add) [i, j] rfl (by simp [hi.lt, hj.lt])
  refine ⟨z', e, h, h.last, fun x => (hw _).trans ?_⟩
  change valAt z (inp x) i + valAt z (inp x) j = _
  rw [hi.val, hj.val]

/-- Run a subtraction gate. -/
theorem Has.sub (hi : Has inp z i f) (hj : Has inp z j g) :
    ∃ z', Tab.sub i j z = (N + z.size, z') ∧ Step z z' 1 0 ∧
      Has inp z' (N + z.size) (fun x => f x - g x) := by
  obtain ⟨z', e, h, hw⟩ := run_emitL z (.word .sub) [i, j] rfl (by simp [hi.lt, hj.lt])
  refine ⟨z', e, h, h.last, fun x => (hw _).trans ?_⟩
  change valAt z (inp x) i - valAt z (inp x) j = _
  rw [hi.val, hj.val]

/-- The wires `ts` carry the entries of a table with `2 ^ d` entries. -/
structure HasTable (inp : X → Fin N → BitVec K) (z : State K d N) (ts : List WireId)
    (T : ℕ → X → BitVec K) : Prop where
  len : ts.length = 2 ^ d
  entry : ∀ j (h : j < ts.length), Has inp z ts[j] (T j)

/-- An extension of the program keeps the entries of a table. -/
theorem HasTable.mono {g r : ℕ} (h : Step z z' g r) {ts : List WireId} {T : ℕ → X → BitVec K}
    (ht : HasTable inp z ts T) : HasTable inp z' ts T :=
  ⟨ht.len, fun j hj => (ht.entry j hj).mono h⟩

/-- Run a lookup: the value is the entry at the address. -/
theorem HasTable.lookup {ts : List WireId} {T : ℕ → X → BitVec K} (ht : HasTable inp z ts T)
    (hi : Has inp z i f) :
    ∃ z', Tab.lookup i ts z = (N + z.size, z') ∧ Step z z' 1 0 ∧
      Has inp z' (N + z.size) (fun x => T ((f x).toNat % 2 ^ d) x) := by
  obtain ⟨z', e, h, hw⟩ := run_emitL z .lookup (i :: ts) (by simp [ht.len]) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hi.lt
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact (ht.entry j hj).lt)
  refine ⟨z', e, h, h.last, fun x => (hw _).trans ?_⟩
  change valAt z (inp x) ((i :: ts).getD ((valAt z (inp x) i).toNat % 2 ^ d + 1) 0) = _
  rw [hi.val]
  have hj : (f x).toNat % 2 ^ d < ts.length := by
    rw [ht.len]
    exact Nat.mod_lt _ (Nat.two_pow_pos d)
  rw [List.getD_cons_succ, ← List.getElem_eq_getD (h := hj)]
  exact (ht.entry _ hj).val x

/-- Build a table: each call of `entry` adds `g` gates and gives one entry. -/
theorem run_table {entry : ℕ → BuildM (tableSignature K d) N WireId} {T : ℕ → X → BitVec K}
    {g : ℕ} (xs : List ℕ) (hz : Good inp P z)
    (he : ∀ (u : State K d N) n, Step z u n 0 → Good inp P u → ∀ a, ∃ o t,
      entry a u = (o, t) ∧ Step u t g 0 ∧ Good inp P t ∧ Has inp t o (T a)) :
    ∃ ts z', xs.mapM entry z = (ts, z') ∧ Step z z' (xs.length * g) 0 ∧ Good inp P z' ∧
      ts.length = xs.length ∧ ∀ j (h : j < ts.length) (h' : j < xs.length),
        Has inp z' ts[j] (T xs[j]) := by
  induction xs generalizing z with
  | nil => exact ⟨[], z, rfl, (Step.refl z).cast (by simp) rfl, hz, rfl, by simp⟩
  | cons a xs ih =>
    obtain ⟨o, t, e, h, ht, ho⟩ := he z 0 (.refl z) hz a
    obtain ⟨ts, z', e', h', hz', hl, hv⟩ := ih ht fun u n hu => he u _ (h.trans hu)
    refine ⟨o :: ts, z', ?_, (h.trans h').cast (by simp [Nat.succ_mul, Nat.add_comm]) rfl, hz',
      by simp [hl], fun j hj hj' => ?_⟩
    · rw [List.mapM_cons]
      exact bind_eq e (bind_eq e' rfl)
    · cases j with
      | zero => exact ho.mono h'
      | succ j => exact hv j (by simpa using hj) (by simpa using hj')

/-- Run the loop `acc ← (acc ≪ c) + v`. Each intermediate value must have the property `P`. -/
theorem run_tabRep (c : ℕ) {v : WireId} (m : ℕ) {acc : WireId} {fa : X → BitVec K}
    (hz : Good inp P z) (hv : Has inp z v g) (ha : Has inp z acc fa)
    (hP : ∀ j, P (fun x => ((fun a : BitVec K => a <<< c + g x)^[j] (fa x)) <<< c) ∧
      P (fun x => (fun a : BitVec K => a <<< c + g x)^[j + 1] (fa x))) :
    ∃ o z', tabRep c v m acc z = (o, z') ∧ Step z z' (2 * m) 0 ∧ Good inp P z' ∧
      Has inp z' o (fun x => (fun a : BitVec K => a <<< c + g x)^[m] (fa x)) := by
  induction m generalizing z acc fa with
  | zero => exact ⟨acc, z, rfl, .refl z, hz, ha⟩
  | succ m ih =>
    obtain ⟨z₁, e₁, h₁, v₁⟩ := ha.shl c
    have g₁ := hz.step h₁ (hP 0).1 v₁
    obtain ⟨z₂, e₂, h₂, v₂⟩ := v₁.add (hv.mono h₁)
    have g₂ := g₁.step h₂ (hP 0).2 v₂
    obtain ⟨o, z', e, h, hg, ho⟩ := ih g₂ (hv.mono (h₁.trans h₂)) v₂ fun j => hP (j + 1)
    exact ⟨o, z', bind_eq e₁ (bind_eq e₂ e), ((h₁.trans h₂).trans h).cast (by omega) rfl, hg, ho⟩

end Track

/-! ### The gadget of a circuit -/

section Layout

variable {m n o r : ℕ}

/-- The input vector at the wire of an input share. -/
theorem inputs_share (x : Fin m → Fin n → BitVec K) (ρ : Fin r → BitVec K) (i : Fin m)
    (j : Fin n) (h : shareId n i j < m * n + r) :
    Word.inputs x ρ ⟨shareId n i j, h⟩ = x i j := by
  rw [Word.inputs, stdSrc_shareId m n r i j]

/-- The input vector at the wire of a random word. -/
theorem inputs_rand (x : Fin m → Fin n → BitVec K) (ρ : Fin r → BitVec K) (q : Fin r)
    (h : randId m n q < m * n + r) : Word.inputs x ρ ⟨randId m n q, h⟩ = ρ q := by
  rw [Word.inputs, stdSrc_randId m n r q]

/-- The value of a wire of the circuit is the value in the state of the builder. -/
theorem wire_val (body : BuildM (tableSignature K d) (m * n + r) (List (List WireId)))
    (x : Fin m → Fin n → BitVec K) (ρ : Fin r → BitVec K) (a : WireId) :
    (MaskedCircuit.build m n o 1 r body).wireValue (tableInterp K d) x ρ
      (resolve (m * n + r) body.run'.2.size a) = valAt body.run'.2 (Word.inputs x ρ) a := by
  have hx : (MaskedCircuit.build m n o 1 r body).inputVec x ρ = Word.inputs x ρ := by
    funext i
    simp only [MaskedCircuit.inputVec, MaskedCircuit.build, Word.inputs]
    cases stdSrc m n r i <;> rfl
  unfold valAt
  cases resolve (m * n + r) body.run'.2.size a with
  | none => rfl
  | some w =>
    exact congrArg (fun y => body.run'.2.program.trace (tableInterp K d) y w) hx

/-- The output shares of a circuit with one output sharing and two shares. -/
theorem output_two {body : BuildM (tableSignature K d) (m * n + r) (List (List WireId))}
    {i j : WireId} {t : State K d (m * n + r)} (e : body.run' = ([[i, j]], t))
    (x : Fin m → Fin n → BitVec K) (ρ : Fin r → BitVec K) :
    ((MaskedCircuit.build m n 2 1 r body).toGadget (tableInterp K d)).output x ρ 0 =
      ![valAt t (Word.inputs x ρ) i, valAt t (Word.inputs x ρ) j] := by
  have h (l : Fin 2) (a : WireId) (ha : ([i, j] : List WireId)[l.val]? = some a) :
      ((MaskedCircuit.build m n 2 1 r body).toGadget (tableInterp K d)).output x ρ 0 l =
        valAt t (Word.inputs x ρ) a := by
    have hv := wire_val (o := 2) body x ρ a
    simp only [Gadget.output, MaskedCircuit.toGadget, MaskedCircuit.build, e, Fin.val_zero,
      List.getElem?_cons_zero, Option.bind_some, ha]
    exact hv.trans (by rw [e])
  funext l
  match l with
  | 0 => exact h 0 i rfl
  | 1 => exact h 1 j rfl

/-- The check of the builder for a circuit with two output shares. -/
theorem buildOk_two {body : BuildM (tableSignature K d) (m * n + r) (List (List WireId))}
    {i j : WireId} {t : State K d (m * n + r)} (e : body.run' = ([[i, j]], t))
    (hok : t.ok = true) (hr : t.nextRand = r) (hi : i < m * n + r + t.size)
    (hj : j < m * n + r + t.size) : MaskedCircuit.buildOk m n 2 1 r body = true := by
  simp [MaskedCircuit.buildOk, e, hok, hr, resolve_isSome_iff, hi, hj]

/-- The size of the circuit is the size of the program. -/
theorem size_build {body : BuildM (tableSignature K d) (m * n + r) (List (List WireId))}
    {ys : List (List WireId)} {t : State K d (m * n + r)} (e : body.run' = (ys, t)) :
    (MaskedCircuit.build m n o 1 r body).size = t.size := congrArg (fun p => p.2.size) e

end Layout

end Masking.Tab
