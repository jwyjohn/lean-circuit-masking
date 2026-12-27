/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution

/-!
# Trace lists for fixed word programs

The same list invariant works for the usual word interpretation and for gate depths.
Each extension uses the trace lemmas of the builder.
-/

@[expose] public section

namespace Masking.Word

open Cslib.Circuits

variable {k N : ℕ} {V : Type} {I : Interpretation (wordSignature k) V}
  {s : State k N} {x : Fin N → V} {vs : List V}

/-- The values of all inputs and gates in wire identifier order. -/
structure TraceList (I : Interpretation (wordSignature k) V) (s : State k N)
    (x : Fin N → V) (vs : List V) : Prop where
  /-- The list has one entry per wire. -/
  len : vs.length = N + s.size
  /-- Each index resolves to a wire with the specified value. -/
  atId : ∀ i (hi : i < vs.length), ∃ w, resolve N s.size i = some w ∧
    s.program.trace I x w = vs[i]

/-- A state without gates has exactly the input values. -/
theorem TraceList.inputs (I : Interpretation (wordSignature k) V)
    (s : State k N) (hs : s.size = 0) (x : Fin N → V) :
    TraceList I s x (List.ofFn x) := by
  refine ⟨by simp [hs], fun i hi => ?_⟩
  have h : i < N := by simpa using hi
  exact ⟨.input ⟨i,h⟩, by simp [resolve, h], by simp⟩

/-- Appending a gate appends the value of its operation at the listed arguments. -/
theorem TraceList.push [Inhabited V] (h : TraceList I s x vs)
    (op : WordOp k) (args : List WireId)
    (ha : args.length = (wordSignature k).Arity op)
    (hb : ∀ i ∈ args, i < vs.length) :
    TraceList I (emitL op args s).2 x
      (vs ++ [I op (fun i => vs.getD (args.getD i.val 0) default)]) := by
  let a := fun i : Fin ((wordSignature k).Arity op) => args.getD i.val 0
  have hv (i) : a i < vs.length := by
    have hi : i.val < args.length := ha.symm ▸ i.isLt
    unfold a
    rw [← List.getElem_eq_getD (h := hi)]
    exact hb _ (List.getElem_mem hi)
  unfold emitL
  rw [ite_eq_left ha]
  obtain ⟨hs, _, he⟩ := emit_size_of_wellFormed op a s (fun i => h.len ▸ hv i)
  refine ⟨by rw [List.length_append, h.len, hs, Nat.add_assoc]; rfl, fun i hi => ?_⟩
  by_cases lt : i < vs.length
  · obtain ⟨w, hw, eq⟩ := h.atId i lt
    obtain ⟨v, hv', ev⟩ := emit_trace_old I op a s x i w hw
    rw [List.getElem_append_left lt]
    exact ⟨v, hv', ev.trans eq⟩
  · simp only [List.length_append, List.length_singleton] at hi
    have eq : i = vs.length := by omega
    subst i
    choose w hw ew using fun i => h.atId _ (hv i)
    obtain ⟨v, hv', ev⟩ := emit_trace_new I op a s x w hw
    rw [he, ← h.len] at hv'
    refine ⟨v, hv', ev.trans ?_⟩
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    apply congrArg (I op)
    funext i
    exact (ew i).trans (List.getElem_eq_getD (h := hv i) default)

/-- Read a specified gate from the list of all wire values. -/
theorem TraceList.gate (h : TraceList I s x vs) (i : Fin s.size) :
    s.program.eval I x i = vs[N + i.val]'(by rw [h.len]; omega) := by
  obtain ⟨w, hw, ew⟩ := h.atId (N + i.val) (by rw [h.len]; omega)
  have e : (Wire.gate i : Wire N s.size) = w :=
    Option.some.inj ((resolve_toId (.gate i)).symm.trans hw)
  subst w
  exact ew

end Masking.Word
