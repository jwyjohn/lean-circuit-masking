/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures
public import Masking.Security.Relations

/-!
# Execution of a builder on an arbitrary gate basis

The file `Masking.Circuit.Execution` tracks the wire values of word circuits.
This file gives the same facts for each gate basis. The bit-level conversion needs them.

## Main definitions

* `Masking.RandomFreeB2A.val`: the value of a wire identifier in a builder state.
* `Masking.RandomFreeB2A.Extends`: a state has all wires of an earlier state, with the same
  values.
* `Masking.RandomFreeB2A.stdInputs`: the input vector of the standard layout.

## Main statements

* `Masking.RandomFreeB2A.run_emitL`: the effect of one gate.
* `Masking.RandomFreeB2A.wireValue_build` and `Masking.RandomFreeB2A.output_build`: the
  connection of a builder state with the gadget of `MaskedCircuit.build`.
* `Masking.RandomFreeB2A.isProbingSecure_one_of_equiv`: to prove first-order probing security,
  use one sample space for all secrets.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

open Cslib.Circuits

variable {σ : Signature.{0}} {U : Type} [Inhabited U] {N : ℕ}

/-- The value of the wire `a`. A wire that does not exist has the value `default`. -/
def val (I : Interpretation σ U) (s : BuildState σ N) (x : Fin N → U) (a : WireId) : U :=
  (resolve N s.size a).elim default (s.program.trace I x)

theorem val_input (I : Interpretation σ U) (s : BuildState σ N) (x : Fin N → U) (a : WireId)
    (ha : a < N) : val I s x a = x ⟨a, ha⟩ := by
  simp [val, resolve, ha]

/-- The state `t` has `g` more gates than the state `s`. Each wire of `s` keeps its value.
The number `d` counts the new gates whose operation satisfies `pred`. -/
structure Extends (I : Interpretation σ U) (pred : σ.Op → Bool) (s t : BuildState σ N)
    (g d : ℕ) : Prop where
  size : t.size = s.size + g
  rand : t.nextRand = s.nextRand
  ok : t.ok = s.ok
  count : countOps t.program pred = countOps s.program pred + d
  old : ∀ x a, a < N + s.size → val I t x a = val I s x a

/-- The effect of one well-formed gate. -/
theorem run_emitL (I : Interpretation σ U) (pred : σ.Op → Bool) (s : BuildState σ N)
    (op : σ.Op) (args : List WireId) (len : args.length = σ.Arity op)
    (ha : ∀ a ∈ args, a < N + s.size) :
    ∃ t, emitL op args s = (N + s.size, t) ∧
      Extends I pred s t 1 (if pred op then 1 else 0) ∧
      ∀ x, val I t x (N + s.size) = I op (fun i => val I s x (args.getD i.val 0)) := by
  have hb : ∀ i : Fin (σ.Arity op), args.getD i.val 0 < N + s.size := by
    intro i
    have hi : i.val < args.length := len.symm ▸ i.isLt
    rw [← List.getElem_eq_getD (h := hi)]
    exact ha _ (List.getElem_mem hi)
  have hv := fun i => (resolve_isSome_iff _ _ _).2 (hb i)
  let w := fun i => (resolve N s.size (args.getD i.val 0)).get (hv i)
  have hw : ∀ i, resolve N s.size (args.getD i.val 0) = some (w i) :=
    fun _ => (Option.some_get _).symm
  obtain ⟨hs, ho, he⟩ := emit_size_of_wellFormed op (fun i => args.getD i.val 0) s hb
  have el : emitL op args s = emit op (fun i => args.getD i.val 0) s := by
    unfold emitL
    rw [ite_eq_left len]
  refine ⟨(emit op (fun i => args.getD i.val 0) s).2, el.trans (Prod.ext he rfl),
    ⟨hs, ?_, ho, ?_, ?_⟩, ?_⟩
  · unfold emit
    rw [dite_eq_left hv]
  · unfold emit
    rw [dite_eq_left hv]
    exact countOps_gate _ _ _
  · intro x a h
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).2 h)
    obtain ⟨v', hv'', eq⟩ := emit_trace_old I op (fun i => args.getD i.val 0) s x a v hv'
    simpa only [val, hv'', hv', Option.elim_some] using eq
  · intro x
    obtain ⟨v, hv', eq⟩ := emit_trace_new I op (fun i => args.getD i.val 0) s x w hw
    rw [he] at hv'
    simp only [val, hv', hw, Option.elim_some, eq]

/-! ### The standard layout -/

section Layout

variable {m n o l r : ℕ}

/-- The input vector of the standard layout. -/
def stdInputs (x : Fin m → Fin n → U) (ρ : Fin r → U) (a : Fin (m * n + r)) : U :=
  match stdSrc m n r a with
  | .inl p => x p.1 p.2
  | .inr q => ρ q

theorem shareId_lt (i : Fin m) (j : Fin n) : shareId n i j < m * n + r := by
  have h : shareId n i j = (finProdFinEquiv (i, j)).val := Nat.add_comm _ _
  exact h ▸ Nat.lt_add_right r (finProdFinEquiv (i, j)).isLt

theorem val_share (I : Interpretation σ U) (s : BuildState σ (m * n + r))
    (x : Fin m → Fin n → U) (ρ : Fin r → U) (i : Fin m) (j : Fin n) :
    val I s (stdInputs x ρ) (shareId n i j) = x i j := by
  rw [val_input I s _ _ (shareId_lt i j), stdInputs, stdSrc_shareId m n r i j]

theorem val_rand (I : Interpretation σ U) (s : BuildState σ (m * n + r))
    (x : Fin m → Fin n → U) (ρ : Fin r → U) (q : Fin r) :
    val I s (stdInputs x ρ) (randId m n q) = ρ q := by
  have h : randId m n q < m * n + r := Nat.add_lt_add_left q.isLt (m * n)
  rw [val_input I s _ (randId m n q) h, stdInputs, stdSrc_randId m n r q]

/-- A wire of a circuit that `MaskedCircuit.build` makes has the value of its identifier. -/
theorem wireValue_build (I : Interpretation σ U)
    (body : BuildM σ (m * n + r) (List (List WireId))) (x : Fin m → Fin n → U)
    (ρ : Fin r → U) (a : WireId) :
    (MaskedCircuit.build m n o l r body).wireValue I x ρ
      (resolve (m * n + r) body.run'.2.size a) = val I body.run'.2 (stdInputs x ρ) a := by
  have hx : (MaskedCircuit.build m n o l r body).inputVec x ρ = stdInputs x ρ := by
    funext i
    simp only [MaskedCircuit.inputVec, MaskedCircuit.build, stdInputs]
    cases stdSrc m n r i <;> rfl
  unfold val
  cases resolve (m * n + r) body.run'.2.size a with
  | none => rfl
  | some w => exact congrArg (fun y => body.run'.2.program.trace I y w) hx

/-- Each wire of a circuit that `MaskedCircuit.build` makes is the constant wire or has an
identifier. -/
theorem wire_build_cases (I : Interpretation σ U)
    (body : BuildM σ (m * n + r) (List (List WireId)))
    (w : Option (Wire (m * n + r) body.run'.2.size)) :
    (∀ x ρ, (MaskedCircuit.build m n o l r body).wireValue I x ρ w = default) ∨
      ∃ a < m * n + r + body.run'.2.size, ∀ x ρ,
        (MaskedCircuit.build m n o l r body).wireValue I x ρ w =
          val I body.run'.2 (stdInputs x ρ) a := by
  cases w with
  | none => exact .inl fun _ _ => rfl
  | some w =>
    refine .inr ⟨Wire.toId w, (resolve_isSome_iff _ _ _).mp (by rw [resolve_toId]; rfl), ?_⟩
    intro x ρ
    have h := wireValue_build (o := o) (l := l) I body x ρ (Wire.toId w)
    rw [resolve_toId] at h
    exact h

/-- The value of an output share. -/
theorem output_build (I : Interpretation σ U)
    (body : BuildM σ (m * n + r) (List (List WireId))) (x : Fin m → Fin n → U)
    (ρ : Fin r → U) (i : Fin l) (j : Fin o) {ys : List WireId} {a : WireId}
    (hi : body.run'.1[i.val]? = some ys) (hj : ys[j.val]? = some a) :
    ((MaskedCircuit.build m n o l r body).toGadget I).output x ρ i j =
      val I body.run'.2 (stdInputs x ρ) a := by
  rw [← wireValue_build (o := o) (l := l)]
  simp only [Gadget.output, MaskedCircuit.toGadget, MaskedCircuit.build, hi, hj, Option.bind_some]

end Layout

/-! ### One sample space for all secrets -/

/-- To prove first-order probing security, give for each secret a bijection from one fixed
sample space to the sharings and the random values. Then compare the wires on that space. -/
theorem isProbingSecure_one_of_equiv {ι κ V R W Z : Type*} {nI nO : ℕ} [Fintype R]
    [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype Z] [Nonempty Z]
    (G : Gadget ι κ nI nO V R W) (enc : Encoding nI V)
    (e : (s : ι → V) → Z ≃ (((i : ι) → enc.Sharing (s i)) × R))
    (h : ∀ w s s', SameDist (fun z => G.wire w (fun i => ((e s z).1 i).1) (e s z).2)
      (fun z => G.wire w (fun i => ((e s' z).1 i).1) (e s' z).2)) :
    IsProbingSecure G enc 1 := by
  apply isProbingSecure_one_of_wire
  intro w s s'
  let f (a : ι → V) := fun p : ((i : ι) → enc.Sharing (a i)) × R => G.wire w (fun i => (p.1 i).1) p.2
  have h₁ : SameDist (f s ∘ e s) (f s) := sameDist_comp_equiv _ _
  have h₂ : SameDist (f s' ∘ e s') (f s') := sameDist_comp_equiv _ _
  exact h₁.symm.trans ((h w s s').trans h₂)

end Masking.RandomFreeB2A
