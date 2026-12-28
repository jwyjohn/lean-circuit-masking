/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution
public import Masking.Explore.Refresh4.Criterion

/-!
# Refresh circuits from a list of gates

This file makes a masked circuit from a list of word gates. Each gate gives its operation and the
identifiers of its arguments. The identifiers are the identifiers of the standard layout: the `n`
shares, then the `m` random words, then the gates in sequence.

To find the value of each wire, it is sufficient to give a table of values and to compare each
gate with the table (`Masking.Netlist.wire_eq`). Each comparison uses one gate only.
Thus the proof does not evaluate the complete circuit.

## Main definitions

* `Masking.Netlist.circuit n m k gates outs`: the masked circuit with one input sharing and one
  output sharing.
* `Masking.Netlist.Ok`: the check that each gate is well-formed.
* `Masking.Netlist.Table`: the comparison of the gates with a table of values.
-/

@[expose] public section

namespace Masking

namespace Netlist

open Cslib.Circuits Word

/-- A gate: an operation and the identifiers of its arguments. -/
abbrev Gate (k : ℕ) := WordOp k × List WireId

variable {k N n m : ℕ}

/-- Add all gates of a list. -/
def emitAll : List (Gate k) → BuildM (wordSignature k) N Unit
  | [] => pure ()
  | g :: gs => do
      let _ ← emitL g.1 g.2
      emitAll gs

/-- The check that each gate is well-formed. The number `w` is the number of the wires before
the first gate. -/
def Ok : ℕ → List (Gate k) → Bool
  | _, [] => true
  | w, g :: gs =>
      g.2.length == (wordSignature k).Arity g.1 && g.2.all (fun a => decide (a < w)) &&
        Ok (w + 1) gs

/-- The value of each gate in the table `f` is the operation on the values of its arguments.
The number `w` is the identifier of the first gate. -/
def Table (f : ℕ → BitVec k) : ℕ → List (Gate k) → Prop
  | _, [] => True
  | w, g :: gs => f w = wordInterp k g.1 (fun i => f (g.2.getD i.val 0)) ∧ Table f (w + 1) gs

/-- The program: allocate the random words, add the gates, and give the output shares. -/
def body (n m k : ℕ) (gates : List (Gate k)) (outs : List WireId) :
    BuildM (wordSignature k) (1 * n + m) (List (List WireId)) := do
  let _ ← freshRands (randId 1 n 0) m
  emitAll gates
  pure [outs]

/-- The masked circuit of a list of gates. -/
def circuit (n m k : ℕ) (gates : List (Gate k)) (outs : List WireId) :
    MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 m (body n m k gates outs)

/-- The state after all gates. -/
theorem emitAll_run (gates : List (Gate k)) (s : State k N) (h : Ok (N + s.size) gates = true) :
    (emitAll gates s).2.size = s.size + gates.length ∧ (emitAll gates s).2.ok = s.ok ∧
      (emitAll gates s).2.nextRand = s.nextRand ∧
      ∀ x (f : ℕ → BitVec k), (∀ a, a < N + s.size → valAt s x a = f a) →
        Table f (N + s.size) gates →
        ∀ a, a < N + (s.size + gates.length) → valAt (emitAll gates s).2 x a = f a := by
  induction gates generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, fun x f hf _ a ha => hf a ha⟩
  | cons g gs ih =>
    simp only [Ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, ha⟩, hgs⟩ := h
    obtain ⟨t, et, ht, vt⟩ := run_emitL s g.1 g.2 hl ha
    have e : emitAll (g :: gs) s = emitAll gs t := by
      change emitAll gs (emitL g.1 g.2 s).2 = _
      rw [et]
    have hs : N + s.size + 1 = N + t.size := by rw [ht.size, Nat.add_assoc]
    obtain ⟨h1, h2, h3, h4⟩ := ih t (hs ▸ hgs)
    rw [e]
    refine ⟨by rw [h1, ht.size, List.length_cons]; omega, h2.trans ht.ok,
      h3.trans (ht.rand.trans (Nat.add_zero _)), ?_⟩
    intro x f hf htab a hlt
    refine h4 x f (fun b hb => ?_) (hs ▸ htab.2) a (by
      rw [ht.size]
      rw [List.length_cons] at hlt
      omega)
    rcases Nat.lt_or_ge b (N + s.size) with hb' | hb'
    · rw [ht.old x b hb', hf b hb']
    · obtain rfl : b = N + s.size := by omega
      rw [vt, htab.1]
      congr 1
      funext i
      have hi : i.val < g.2.length := hl.symm ▸ i.isLt
      refine hf _ ?_
      rw [← List.getElem_eq_getD (h := hi)]
      exact ha _ (List.getElem_mem hi)

variable (gates : List (Gate k)) (outs : List WireId)

/-- The state of the builder after the random words. -/
private theorem body_run' : (body n m k gates outs).run' =
    ([outs], (emitAll gates
      { BuildState.empty (wordSignature k) (1 * n + m) with nextRand := 0 + m }).2) := rfl

variable {gates outs}

/-- The number of gates of the circuit. -/
theorem size_eq (h : Ok (1 * n + m) gates = true) :
    (circuit n m k gates outs).size = gates.length := by
  change (body n m k gates outs).run'.2.size = _
  rw [body_run']
  exact (emitAll_run gates _ h).1.trans (Nat.zero_add _)

private theorem countOps_emitL (s : State k N) (op : WordOp k) (args : List WireId)
    (pred : WordOp k → Bool) (h : pred op = false) :
    countOps (emitL op args s).2.program pred = countOps s.program pred := by
  unfold emitL
  by_cases hl : args.length = (wordSignature k).Arity op
  · rw [ite_eq_left hl]
    unfold emit
    by_cases hv : ∀ i : Fin ((wordSignature k).Arity op),
        (resolve N s.size (args.getD i.val 0)).isSome
    · rw [dite_eq_left hv]
      refine (countOps_gate _ _ _).trans ?_
      simp [h]
    · rw [dite_eq_right hv]
  · rw [ite_eq_right hl]

private theorem countOps_emitAll (gates : List (Gate k)) (pred : WordOp k → Bool)
    (h : ∀ g ∈ gates, pred g.1 = false) (s : State k N) :
    countOps (emitAll gates s).2.program pred = countOps s.program pred := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change countOps (emitAll gs (emitL g.1 g.2 s).2).2.program pred = _
    rw [ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
    exact countOps_emitL s g.1 g.2 pred (h g List.mem_cons_self)

/-- If no gate of the list has an operation with the property `pred`, then the circuit has no gate
with this property. -/
theorem countOps_eq_zero (pred : WordOp k → Bool) (h : ∀ g ∈ gates, pred g.1 = false) :
    (circuit n m k gates outs).countOps pred = 0 := by
  change countOps (body n m k gates outs).run'.2.program pred = 0
  rw [body_run']
  exact countOps_emitAll gates pred h _

/-- The check `MaskedCircuit.buildOk` of the library succeeds under three conditions: each gate is
well-formed (`Ok`), the list `outs` has `n` elements, and each element of `outs` is the identifier of
an input or of a gate. -/
theorem buildOk (h : Ok (1 * n + m) gates = true) (hl : outs.length = n)
    (ho : ∀ a ∈ outs, a < 1 * n + m + gates.length) :
    MaskedCircuit.buildOk 1 n n 1 m (body n m k gates outs) = true := by
  obtain ⟨h1, h2, h3, -⟩ := emitAll_run gates
    ({ BuildState.empty (wordSignature k) (1 * n + m) with nextRand := 0 + m } :
      State k (1 * n + m)) h
  refine buildOk_single (body_run' gates outs) h2 (h3.trans (Nat.zero_add m)) ?_ hl
  intro a ha
  rw [h1]
  exact Nat.lt_of_lt_of_eq (ho a ha) (by simp [BuildState.empty])

/-- **The values of the wires.** The table `f` has the shares, the random words, and a value for
each gate that agrees with the operation of the gate. Then the table gives the value of each
wire. -/
theorem wire_eq (h : Ok (1 * n + m) gates = true) (x : Fin 1 → Fin n → BitVec k)
    (r : Fin m → BitVec k) (f : ℕ → BitVec k) (hx : ∀ i : Fin n, f i.val = x 0 i)
    (hr : ∀ q : Fin m, f (n + q.val) = r q) (ht : Table f (1 * n + m) gates) :
    (∀ w, ((circuit n m k gates outs).toGadget (wordInterp k)).wire (some w) x r =
        f (Wire.toId w)) ∧
      ∀ i : Fin n, ∀ hi : i.val < outs.length, outs[i.val] < 1 * n + m + gates.length →
        ((circuit n m k gates outs).toGadget (wordInterp k)).output x r 0 i = f outs[i.val] := by
  let s : State k (1 * n + m) :=
    { BuildState.empty (wordSignature k) (1 * n + m) with nextRand := 0 + m }
  have hs : (body n m k gates outs).run'.2 = (emitAll gates s).2 := rfl
  obtain ⟨h1, -, -, h4⟩ := emitAll_run gates s h
  have start : ∀ a, a < 1 * n + m + s.size → valAt s (inputs x r) a = f a := by
    intro a ha
    have ha' : a < 1 * n + m := ha
    rcases Nat.lt_or_ge a n with hn | hn
    · have e := valAt_share (m := 1) s x r 0 ⟨a, hn⟩
      rw [show shareId n (0 : Fin 1).val a = a by simp [shareId]] at e
      exact e.trans (hx ⟨a, hn⟩).symm
    · have hq : a - n < m := by omega
      have e := valAt_rand (m := 1) (n := n) s x r ⟨a - n, hq⟩
      have ea : n + (a - n) = a := Nat.add_sub_of_le hn
      have ea' : randId 1 n (a - n) = a := by rw [randId, Nat.one_mul, ea]
      change valAt s (inputs x r) (randId 1 n (a - n)) = r ⟨a - n, hq⟩ at e
      rw [ea'] at e
      exact e.trans ((hr ⟨a - n, hq⟩).symm.trans (congrArg f ea))
  have all : ∀ a, a < 1 * n + m + gates.length →
      valAt (body n m k gates outs).run'.2 (inputs x r) a = f a := by
    intro a ha
    rw [hs]
    exact h4 _ f start ht a (by simpa [s, BuildState.empty] using ha)
  have size : (body n m k gates outs).run'.2.size = gates.length := size_eq (outs := outs) h
  constructor
  · intro w
    change Wire (1 * n + m) (body n m k gates outs).run'.2.size at w
    have hw : Wire.toId w < 1 * n + m + (body n m k gates outs).run'.2.size :=
      (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl)
    have e := wire_val (o := n) (body n m k gates outs) x r (Wire.toId w)
    rw [resolve_toId] at e
    exact e.trans (all _ (size ▸ hw))
  · intro i hi hlt
    have e := wire_val (o := n) (body n m k gates outs) x r outs[i.val]
    refine Eq.trans ?_ (e.trans (all _ hlt))
    simp only [Gadget.output, circuit, MaskedCircuit.toGadget, MaskedCircuit.build, body_run',
      Fin.val_zero, List.getElem?_cons_zero, Option.bind_some, List.getElem?_eq_getElem hi]

/-- **A table of values gives the form `Masking.IsMaskRefresh`.**
The table `f x r` gives the value of each wire. Each entry is a function of one input share, or of
one output share, or of one word that does not use the shares. The theorem gives the form of the
wires only. The correctness of the circuit needs a separate proof. -/
theorem isMaskRefresh_of_table {A : Type*} (h : Ok (1 * n + m) gates = true)
    (hl : outs.length = n) (ho : ∀ a ∈ outs, a < 1 * n + m + gates.length)
    (f : (Fin n → BitVec k) → (Fin m → BitVec k) → ℕ → BitVec k)
    (hx : ∀ x r, ∀ i : Fin n, f x r i.val = x i) (hr : ∀ x r, ∀ q : Fin m, f x r (n + q.val) = r q)
    (ht : ∀ x r, Table (f x r) (1 * n + m) gates)
    (t : Fin n → (Fin m → BitVec k) → BitVec k) (L : A → (Fin m → BitVec k) → BitVec k)
    (hout : ∀ x r, ∀ i : Fin n, f x r (outs.getD i.val 0) = x i ^^^ t i r)
    (hw : ∀ a, a < 1 * n + m + gates.length →
      (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, f x r a = g (x i)) ∨
      (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, f x r a = g (x i ^^^ t i r)) ∨
      (∃ b, ∃ g : BitVec k → BitVec k, ∀ x r, f x r a = g (L b r)))
    (i₀ : Fin n)
    (mask_xor : ∀ i r r', t i (fun q => r q ^^^ r' q) = t i r ^^^ t i r')
    (rand_xor : ∀ a r r', L a (fun q => r q ^^^ r' q) = L a r ^^^ L a r') :
    IsMaskRefresh (m := m) ((circuit n m k gates outs).toGadget (wordInterp k)) t L where
  output i x r := by
    have hi : i.val < outs.length := hl.symm ▸ i.isLt
    have e := (wire_eq (outs := outs) h x r (f (x 0) r) (hx _ _) (hr _ _) (ht _ _)).2 i hi
      (ho _ (List.getElem_mem hi))
    refine e.trans (Eq.trans ?_ (hout (x 0) r i))
    rw [List.getElem_eq_getD (h := hi)]
  wire w := by
    cases w with
    | none => exact .inl ⟨i₀, fun _ => default, fun _ _ => rfl⟩
    | some w =>
      have e := fun x r =>
        (wire_eq (outs := outs) h x r (f (x 0) r) (hx _ _) (hr _ _) (ht _ _)).1 w
      have hlt : Wire.toId w < 1 * n + m + gates.length := by
        have hs := size_eq (outs := outs) h
        cases w with
        | input i => exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
        | gate j => exact Nat.add_lt_add_left (hs ▸ j.isLt) _
      rcases hw _ hlt with ⟨i, g, he⟩ | ⟨i, g, he⟩ | ⟨b, g, he⟩
      · exact .inl ⟨i, g, fun x r => (e x r).trans (he _ _)⟩
      · exact .inr (.inl ⟨i, g, fun x r => (e x r).trans (he _ _)⟩)
      · exact .inr (.inr ⟨b, g, fun x r => (e x r).trans (he _ _)⟩)
  mask_xor := mask_xor
  rand_xor := rand_xor

end Netlist

end Masking
