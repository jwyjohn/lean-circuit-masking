/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution
public import Masking.Security.Relations

/-!
# The wires of a small fixed circuit

This file has helper statements for a word-level circuit with one input sharing and with a fixed
number of gates. The list `vals x ρ` gives the values of all wires, in the sequence of the
identifiers. The security proofs then use the list only.

* `Masking.FixedProgram.Values`: the list has the values of all wires of a builder state.
* `Masking.FixedProgram.Values.gate`: one more gate adds one value to the list.
* `Masking.FixedProgram.wire_eq`: the value of each wire of the gadget is an element of the list.
* `Masking.FixedProgram.isSNI_of_labels`: a sufficient condition for `(n - 1)`-SNI with one share
  index for each wire.
-/

@[expose] public section

namespace Masking.FixedProgram

open Cslib.Circuits
open Word (valAt inputs)

variable {k n o r N : ℕ}

/-- The list `vs` has the values of all wires of the program, in the sequence of the
identifiers. -/
structure Values (s : Word.State k N) (x : Fin N → BitVec k) (vs : List (BitVec k)) : Prop where
  /-- The list has one value for each wire. -/
  len : vs.length = N + s.size
  /-- Element `i` of the list is the value of the wire with the identifier `i`. -/
  get : ∀ i (hi : i < vs.length), valAt s x i = vs[i]

/-- One more gate adds one value to the list. -/
theorem Values.gate {s : Word.State k N} {x : Fin N → BitVec k}
    {vs : List (BitVec k)} (h : Values s x vs) (op : WordOp k) (args : List WireId)
    (ha : args.length = (wordSignature k).Arity op) (hb : ∀ i ∈ args, i < vs.length) :
    Values (emitL op args s).2 x
      (vs ++ [wordInterp k op (fun i => vs[args.getD i.val 0]?.getD 0)]) := by
  obtain ⟨t, et, ht, vt⟩ := Word.run_emitL s op args ha (fun i hi => h.len ▸ hb i hi)
  rw [et]
  refine ⟨by simp [h.len, ht.size, Nat.add_assoc], fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases he : i < vs.length
  · rw [List.getElem_append_left he, ht.old x i (h.len ▸ he), h.get i he]
  · obtain rfl : i = vs.length := by omega
    simp only [List.getElem_append_right (Nat.le_refl vs.length), Nat.sub_self,
      List.getElem_cons_zero]
    rw [← h.len] at vt
    rw [vt]
    congr 1
    funext j
    have hj : j.val < args.length := ha.symm ▸ j.isLt
    have hj' := hb args[j.val] (List.getElem_mem hj)
    rw [← List.getElem_eq_getD (h := hj), h.get _ hj', List.getElem?_eq_getElem hj']
    rfl

/-- The value of each wire of the gadget is an element of the list. -/
theorem wire_eq {body : BuildM (wordSignature k) (1 * n + r) (List (List WireId))}
    {x : Fin 1 → Fin n → BitVec k} {ρ : Fin r → BitVec k} {vs : List (BitVec k)}
    (h : Values body.run'.2 (inputs x ρ) vs) (w : Wire (1 * n + r) body.run'.2.size) :
    Wire.toId w < vs.length ∧
      (MaskedCircuit.build 1 n o 1 r body).wireValue (wordInterp k) x ρ (some w) =
        vs.getD (Wire.toId w) 0 := by
  have ha : Wire.toId w < vs.length := by
    rw [h.len, ← resolve_isSome_iff, resolve_toId]
    rfl
  refine ⟨ha, ?_⟩
  have e := Word.wire_val (o := o) body x ρ (Wire.toId w)
  rw [resolve_toId] at e
  rw [← List.getElem_eq_getD (h := ha), ← h.get _ ha]
  exact e

/-- The list of the output shares. The list `ys` has their identifiers. -/
theorem output_eq {body : BuildM (wordSignature k) (1 * n + r) (List (List WireId))}
    {x : Fin 1 → Fin n → BitVec k} {ρ : Fin r → BitVec k} {vs : List (BitVec k)}
    (h : Values body.run'.2 (inputs x ρ) vs) {ys : List WireId} (e : body.run'.1 = [ys])
    (hl : ys.length = o) (hy : ∀ a ∈ ys, a < vs.length) :
    List.ofFn (((MaskedCircuit.build 1 n o 1 r body).toGadget (wordInterp k)).output x ρ 0) =
      ys.map (vs.getD · 0) := by
  have e' : body.run' = ([ys], body.run'.2) := Prod.ext e rfl
  rw [Word.output_list e' hl]
  refine List.map_congr_left fun a ha => ?_
  rw [h.get a (hy a ha), List.getElem_eq_getD]

/-- Give each wire a share index. Assume that for each index `p` and for each two inputs, a
permutation of the randomness keeps all wires with an index `l ≠ p` at which the inputs agree, and
all output shares `j ≠ p`. Then the gadget is `(n - 1)`-SNI. -/
theorem isSNI_of_labels {V R W : Type*} [Fintype R] [DecidableEq V]
    [DecidableEq W] (G : Gadget (Fin 1) (Fin 1) n n V R W) (label : W → Fin n)
    (sim : ∀ (p : Fin n) (x x' : Fin 1 → Fin n → V), ∃ e : R ≃ R, ∀ r,
      (∀ w, label w ≠ p → x 0 (label w) = x' 0 (label w) → G.wire w x' (e r) = G.wire w x r) ∧
        ∀ j, j ≠ p → G.output x' (e r) 0 j = G.output x r 0 j) :
    IsSNI G (n - 1) := by
  by_cases hn : n = 0
  · subst hn
    exact isSNI_zero G
  intro P O h
  let S := P.image label
  let A := O.image Prod.snd
  have hc : (S ∪ A).card < (Finset.univ : Finset (Fin n)).card := by
    have h₁ := Finset.card_union_le S A
    have h₂ : S.card ≤ P.card := Finset.card_image_le
    have h₃ : A.card ≤ O.card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨fun _ => S, fun _ => Finset.card_image_le, fun x x' hx => ?_⟩
  obtain ⟨e, he⟩ := sim p x x'
  refine sameDist_of_equiv e fun r => funext fun w => ?_
  rcases Finset.mem_union.mp w.2 with hw | hw
  · have hl : label w.1 ∈ S := Finset.mem_image_of_mem _ hw
    exact (he r).1 w.1 (fun h => hp (Finset.mem_union_left _ (h ▸ hl))) (hx 0 _ hl)
  · obtain ⟨⟨l, j⟩, hj, hw⟩ := Finset.mem_image.mp hw
    obtain rfl : l = 0 := Subsingleton.elim _ _
    have hl : j ∈ A := Finset.mem_image_of_mem Prod.snd hj
    simp only [Gadget.obs, ← hw]
    exact (he r).2 j (fun h => hp (Finset.mem_union_right _ (h ▸ hl)))

/-- The XOR of three shares. -/
theorem xorSum_three (x : Fin 3 → BitVec k) : xorSum x = x 0 ^^^ (x 1 ^^^ x 2) := by
  rw [xorSum_succ, xorSum_succ, xorSum_succ, xorSum_zero]
  simp

end Masking.FixedProgram
