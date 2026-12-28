/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.LowerBound
public import Masking.Gadgets.Goubin
import Masking.Circuit.Execution
import Mathlib.Tactic.IntervalCases

/-!
# A model for the cost of a first-order A2B as a function of the word size

A conversion from arithmetic masking to Boolean masking (A2B) with two shares gets the shares
`A` and `r` with the secret `x = A + r mod 2 ^ k`. It gives two shares `x'` and `r'` with
`x = x' ⊕ r'`. The library circuit `Masking.goubinA2B` retains `r`. It is secure at every
width and has `5 * k + 5` gates for `k ≥ 1`. At width zero it has ten gates and the minimum
is zero. The papers surveyed in research notes 02 and 04 give no constant-cost A2B or
growing lower bound in this word model.

This file states the question in two forms.

* The **non-uniform form** (`Masking.A2BConstantCostQuestion`): a number `C` exists such that
  for each `k` some first-order secure A2B circuit on `k`-bit words has at most `C` gates.
  The circuits for different `k` can be different.
* The **uniform form** (`Masking.UniformA2BQuestion`): one program text (`Masking.UniformA2B`)
  passes the builder check and gives a first-order secure A2B for each `k`.

The uniform form implies the non-uniform form (`Masking.A2BConstantCostQuestion.of_uniform`).

## The rule for constants and shifts in the uniform form

A uniform program can have a constant gate `const z` for a fixed integer `z`. Its value for the
word size `k` is `BitVec.ofInt k z`: the integer `z` modulo `2 ^ k`. This is the two's
complement value of `z`. Thus `0`, `1` and `-1` (the word with all bits one) have the same
meaning for each `k`. A shift gate has a fixed amount.

The reasons for this rule:

* A program for a processor has immediate constants and shift amounts in its text. The text does
  not change with the register width. Two's complement is the usual meaning of a negative
  immediate value.
* The word `100…0` is `~~~(-1 >>> 1)`, three gates of a uniform program.
* A fixed integer has a constant sign extension. This excludes the alternating family
  `0101…01` as the value of a single constant instruction across all widths.

## Main definitions

* `Masking.A2BCircuit k`: a masked circuit on `k`-bit words with one input sharing and one
  output sharing, two shares each.
* `Masking.IsSecureA2B c`: `c` is well-formed, converts arithmetic shares to Boolean shares,
  and is first-order probing secure.
* `Masking.a2bGateComplexity k`: the least number of gates of such a circuit.
* `Masking.UniformOp`, `Masking.UniformA2B`: uniform programs.
* `Masking.A2BConstantCostQuestion`, `Masking.UniformA2BQuestion`: the open question.

## Main statements

* `Masking.isSecureA2B_goubinA2B`, `Masking.a2bGateComplexity_le_goubin`: the upper bound
  `5 * k + 5` from Goubin's algorithm for `k ≥ 1`.
* `Masking.a2bGateComplexity_eq_zero`: for `k ≤ 1` the least number of gates is zero.
* `Masking.a2bGateComplexity_le_iff`: the complexity in terms of circuits.
* `Masking.UniformA2B.size_circuit_eq` gives the exact size of a valid text.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### The circuits and the complexity -/

/-- A first-order A2B circuit on `k`-bit words: one input sharing and one output sharing with two
shares each. The random values are additional circuit inputs. -/
abbrev A2BCircuit (k : ℕ) : Type := MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2

/-- The circuit `c` is a first-order secure A2B: it is well-formed, the XOR of its two output
shares is the sum of its two input shares modulo `2 ^ k`, and each single wire has a
distribution that does not depend on the secret. -/
def IsSecureA2B {k : ℕ} (c : A2BCircuit k) : Prop :=
  IsProbingSecureImpl (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) 1 c

/-- The least number of gates of a first-order secure A2B on `k`-bit words.
The number of random values is not bounded. The value is `⊤` if no such circuit exists. -/
noncomputable def a2bGateComplexity (k : ℕ) : ℕ∞ :=
  probingComplexity (wordInterp k) (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) 1
    (fun c : A2BCircuit k => c.size)

/-- A bound on the complexity is a circuit with at most that number of gates. -/
theorem a2bGateComplexity_le_iff (k C : ℕ) :
    a2bGateComplexity k ≤ C ↔ ∃ c : A2BCircuit k, IsSecureA2B c ∧ c.size ≤ C := by
  constructor
  · intro h
    have hne : ∃ c : A2BCircuit k, IsSecureA2B c := by
      by_contra hc
      push Not at hc
      have htop : a2bGateComplexity k = ⊤ := minCost_eq_top_iff.mpr hc
      rw [htop] at h
      exact ENat.natCast_ne_top C (top_le_iff.mp h)
    obtain ⟨c, hc, he⟩ := exists_cost_eq_minCost (cost := fun c : A2BCircuit k => c.size) hne
    refine ⟨c, hc, ?_⟩
    have h' : ((c.size : ℕ) : ℕ∞) ≤ C := by
      rw [show ((c.size : ℕ) : ℕ∞) = a2bGateComplexity k from he]
      exact h
    exact_mod_cast h'
  · rintro ⟨c, hc, hs⟩
    exact (minCost_le (cost := fun c : A2BCircuit k => c.size) hc).trans (by exact_mod_cast hs)

/-! ### The upper bound of Goubin -/

/-- Goubin's conversion is a first-order secure A2B for each word size. -/
theorem isSecureA2B_goubinA2B (k : ℕ) : IsSecureA2B (goubinA2B k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinA2B_buildOk k),
    goubinA2B_implements k, goubinA2B_isProbingSecure k⟩

/-- The upper bound `5 * k + 5` from Goubin's circuit for positive widths. -/
theorem a2bGateComplexity_le_goubin (k : ℕ) (hk : 1 ≤ k) : a2bGateComplexity k ≤ 5 * k + 5 :=
  (a2bGateComplexity_le_iff k _).mpr ⟨goubinA2B k, isSecureA2B_goubinA2B k,
    (goubinA2B_size k hk).le⟩

/-! ### Word sizes zero and one -/

/-- The circuit without gates: the outputs are the two input shares. -/
def a2bWires (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 0 (pure [[shareId 2 0 0, shareId 2 0 1]])

/-- The circuit `a2bWires` has no gates. -/
theorem a2bWires_size (k : ℕ) : (a2bWires k).size = 0 := rfl

/-- The program of `a2bWires` passes the check of the builder. -/
theorem a2bWires_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 2 2 1 0
      (pure [[shareId 2 0 0, shareId 2 0 1]] : BuildM (wordSignature k) _ _) = true := rfl

/-- The outputs of the circuit without gates are the input shares. -/
theorem a2bWires_output (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k)
    (ρ : Fin (a2bWires k).randCount → BitVec k) :
    ((a2bWires k).toGadget (wordInterp k)).output x ρ 0 = ![x 0 0, x 0 1] := by
  apply List.ofFn_injective
  refine (Word.output_list (o := 2)
    (body := (pure [[shareId 2 0 0, shareId 2 0 1]] : BuildM (wordSignature k) (1 * 2 + 0) _))
    (ys := [shareId 2 0 0, shareId 2 0 1]) (t := BuildState.empty _ _) rfl rfl x ρ 0).trans ?_
  have h₀ : Word.valAt (BuildState.empty (wordSignature k) (1 * 2 + 0)) (Word.inputs x ρ)
      (shareId 2 0 0) = x 0 0 := Word.valAt_share _ x ρ 0 0
  have h₁ : Word.valAt (BuildState.empty (wordSignature k) (1 * 2 + 0)) (Word.inputs x ρ)
      (shareId 2 0 1) = x 0 1 := Word.valAt_share _ x ρ 0 1
  rw [List.map_cons, List.map_cons, List.map_nil, h₀, h₁]
  rfl

/-- Each program wire is an input share. The gadget also has the constant probe `none`.
The circuit is first-order probing secure for each word size. -/
theorem a2bWires_isProbingSecure (k : ℕ) :
    IsProbingSecure ((a2bWires k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1 := by
  apply IsNI.isProbingSecure _ (addEncoding_isPrivate 1 (BitVec k))
  apply isNI_of_share_local
  intro w
  rcases w with _ | w
  · exact ⟨fun _ => ∅, by simp, fun x x' _ r => rfl⟩
  · rcases w with a | j
    · cases hs : (a2bWires k).src a with
      | inl p =>
        refine ⟨fun i => if i = p.1 then {p.2} else ∅, ?_, ?_⟩
        · intro i
          by_cases hi : i = p.1 <;> simp [hi]
        · intro x x' hx r
          rw [MaskedCircuit.toGadget_wire_input_share _ _ _ _ a p hs,
            MaskedCircuit.toGadget_wire_input_share _ _ _ _ a p hs]
          exact hx p.1 p.2 (by simp)
      | inr q => exact q.elim0
    · exact absurd j.isLt (by simp [a2bWires_size])

/-- For one bit, the sum is the XOR. -/
theorem xor_eq_add_of_le_one {k : ℕ} (hk : k ≤ 1) (a b : BitVec k) : a ^^^ b = a + b := by
  interval_cases k <;> revert a b <;> decide

/-- For `k ≤ 1` the circuit without gates is a first-order secure A2B. -/
theorem isSecureA2B_a2bWires {k : ℕ} (hk : k ≤ 1) : IsSecureA2B (a2bWires k) := by
  refine ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (a2bWires_buildOk k), ?_,
    a2bWires_isProbingSecure k⟩
  intro x ρ i
  rw [Subsingleton.elim i 0, a2bWires_output]
  simp [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two, xor_eq_add_of_le_one hk]

/-- For `k ≤ 1` the least number of gates is zero. -/
theorem a2bGateComplexity_eq_zero {k : ℕ} (hk : k ≤ 1) : a2bGateComplexity k = 0 := by
  refine le_antisymm ?_ zero_le
  exact_mod_cast (a2bGateComplexity_le_iff k 0).mpr
    ⟨a2bWires k, isSecureA2B_a2bWires hk, (a2bWires_size k).le⟩

/-! ### Uniform programs -/

/-- An operation of a uniform program. The constant `const z` has the value `z mod 2 ^ k`
for the word size `k` (two's complement). The shift amounts are fixed. -/
inductive UniformOp where
  /-- The constant `z mod 2 ^ k`. -/
  | const (value : ℤ)
  /-- Bitwise complement. -/
  | not
  /-- Arithmetic negation. -/
  | neg
  /-- Left shift by a fixed amount. -/
  | shl (amount : ℕ)
  /-- Logical right shift by a fixed amount. -/
  | shr (amount : ℕ)
  /-- Bitwise exclusive OR. -/
  | xor
  /-- Bitwise conjunction. -/
  | and
  /-- Bitwise disjunction. -/
  | or
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  deriving DecidableEq, Repr

/-- The word operation of a uniform operation for the word size `k`. -/
def UniformOp.toWordOp (k : ℕ) : UniformOp → WordOp k
  | .const z => .const (BitVec.ofInt k z)
  | .not => .not
  | .neg => .neg
  | .shl s => .shl s
  | .shr s => .shr s
  | .xor => .xor
  | .and => .and
  | .or => .or
  | .add => .add
  | .sub => .sub

/-- A uniform A2B program. The circuit inputs have the identifiers `0` (the share `A`), `1` (the
share `r`), and `2, …, randCount + 1` (the random words). In a text that passes the builder
check, gate `j` has the identifier `randCount + 2 + j`. -/
structure UniformA2B where
  /-- The number of random words. -/
  randCount : ℕ
  /-- The gates: an operation and the identifiers of its arguments. -/
  gates : List (UniformOp × List WireId)
  /-- The identifiers of the two output shares. -/
  out : WireId × WireId

/-- Process the instructions in order. A wrong arity or an invalid argument makes
`emitL` skip the instruction and clear the builder's `ok` flag. -/
def emitGates (k : ℕ) {N : ℕ} : List (UniformOp × List WireId) → BuildM (wordSignature k) N Unit
  | [] => pure ()
  | g :: gs => do
    let _ ← emitL (g.1.toWordOp k) g.2
    emitGates k gs

/-- The program of a uniform A2B for the word size `k`. It first allocates the random inputs
(as `MaskedCircuit.buildOk` expects), then adds the gates. -/
def UniformA2B.body (P : UniformA2B) (k : ℕ) :
    BuildM (wordSignature k) (1 * 2 + P.randCount) (List (List WireId)) := do
  let _ ← freshRands (randId 1 2 0) P.randCount
  emitGates k P.gates
  pure [[P.out.1, P.out.2]]

/-- The circuit of a uniform A2B for the word size `k`. -/
def UniformA2B.circuit (P : UniformA2B) (k : ℕ) : A2BCircuit k :=
  MaskedCircuit.build 1 2 2 1 P.randCount (P.body k)

private theorem emitL_size_le {σ : Signature.{0}} {N : ℕ} (op : σ.Op) (args : List WireId)
    (s : BuildState σ N) : (emitL op args s).2.size ≤ s.size + 1 := by
  unfold emitL emit
  split
  · split <;> simp
  · simp

private theorem emitGates_size_le (k : ℕ) {N : ℕ} (gs : List (UniformOp × List WireId))
    (s : BuildState (wordSignature k) N) : (emitGates k gs s).2.size ≤ s.size + gs.length := by
  induction gs generalizing s with
  | nil => exact Nat.le_add_right _ _
  | cons g gs ih =>
    change (emitGates k gs (emitL (g.1.toWordOp k) g.2 s).2).2.size ≤ _
    refine (ih _).trans ?_
    have := emitL_size_le (g.1.toWordOp k) g.2 s
    simp only [List.length_cons]
    omega

/-- The circuit of a uniform program has at most as many gates as the program text. -/
theorem UniformA2B.size_circuit_le (P : UniformA2B) (k : ℕ) :
    (P.circuit k).size ≤ P.gates.length := by
  have h := emitGates_size_le k (N := 1 * 2 + P.randCount) P.gates
    (freshRands (randId 1 2 0) P.randCount (BuildState.empty (wordSignature k) _)).2
  exact h.trans (by simp [BuildState.empty, freshRands])

private theorem emitL_size_eq {σ : Signature.{0}} {N : ℕ} (op : σ.Op) (args : List WireId)
    (s : BuildState σ N) (h : (emitL op args s).2.ok = true) :
    s.ok = true ∧ (emitL op args s).2.size = s.size + 1 := by
  unfold emitL emit at h ⊢
  split at h
  · rename_i len
    rw [ite_eq_left len]
    split at h
    · rename_i valid
      rw [dite_eq_left valid]
      exact ⟨h, rfl⟩
    · contradiction
  · contradiction

private theorem emitGates_size_eq (k : ℕ) {N : ℕ} (gs : List (UniformOp × List WireId))
    (s : BuildState (wordSignature k) N) (h : (emitGates k gs s).2.ok = true) :
    s.ok = true ∧ (emitGates k gs s).2.size = s.size + gs.length := by
  induction gs generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons g gs ih =>
    let t := (emitL (g.1.toWordOp k) g.2 s).2
    obtain ⟨ht, hs⟩ := ih t h
    obtain ⟨ok, size⟩ := emitL_size_eq _ _ _ ht
    refine ⟨ok, hs.trans ?_⟩
    change t.size = _ at size
    rw [size, List.length_cons]
    omega

/-- A text that passes the builder check contributes exactly one gate per instruction. -/
theorem UniformA2B.size_circuit_eq (P : UniformA2B) (k : ℕ)
    (h : MaskedCircuit.buildOk 1 2 2 1 P.randCount (P.body k) = true) :
    (P.circuit k).size = P.gates.length := by
  simp only [MaskedCircuit.buildOk, Bool.and_eq_true] at h
  have e := emitGates_size_eq k (N := 1 * 2 + P.randCount) P.gates
    (freshRands (randId 1 2 0) P.randCount (BuildState.empty (wordSignature k) _)).2 h.1.1.1
  exact e.2.trans (by simp [BuildState.empty, freshRands])

/-! ### The open question -/

/-- **The open question, non-uniform form.** Is there a number `C` such that for each word size
`k` a first-order secure A2B with at most `C` gates exists?
This is a definition of a proposition. The library does not prove it or its negation. -/
def A2BConstantCostQuestion : Prop :=
  ∃ C : ℕ, ∀ k, a2bGateComplexity k ≤ C

/-- **The open question, uniform form.** Does one program text pass the builder check and
give a first-order secure A2B for each word size?
This is a definition of a proposition. The library does not prove it or its negation. -/
def UniformA2BQuestion : Prop :=
  ∃ P : UniformA2B, ∀ k, MaskedCircuit.buildOk 1 2 2 1 P.randCount (P.body k) = true ∧
    IsSecureA2B (P.circuit k)

/-- The uniform form implies the non-uniform form. -/
theorem A2BConstantCostQuestion.of_uniform (h : UniformA2BQuestion) : A2BConstantCostQuestion := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P.gates.length, fun k =>
    (a2bGateComplexity_le_iff k _).mpr
      ⟨P.circuit k, (hP k).2, (P.size_circuit_eq k (hP k).1).le⟩⟩

/-- The non-uniform form in terms of circuits. -/
theorem a2bConstantCostQuestion_iff :
    A2BConstantCostQuestion ↔
      ∃ C : ℕ, ∀ k, ∃ c : A2BCircuit k, IsSecureA2B c ∧ c.size ≤ C := by
  simp only [A2BConstantCostQuestion, a2bGateComplexity_le_iff]

end Masking
