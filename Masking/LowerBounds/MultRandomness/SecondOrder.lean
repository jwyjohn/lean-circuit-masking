/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.MultRandomness.Condition
public import Masking.Circuit.Execution
public import Masking.Security.Encoding
import Mathlib.Tactic.FinCases

/-!
# A second-order AND gadget with two random bits

The circuit `Masking.MultRandomness.and32` is an AND gadget on bits with three Boolean shares and two
random bits. This file proves that it is correct and 2-NI. The theorem
`Masking.MultRandomness.niComplexity_bool_two` in the file
`Masking.LowerBounds.MultRandomness.Comparison` uses this result: the lower bound `d ≤ m` is tight
for `d = 2` on bits.

## The proof of the security

Each wire of `and32` has the form `f x ⊕ (ρ₀ ∧ r 0) ⊕ (ρ₁ ∧ r 1)`. The pair `(ρ₀, ρ₁)` is the mask of
the wire. The theorem `isNI_two_of_masks` gives a sufficient condition for such a gadget:

* a wire with the mask zero needs at most one share of each input;
* for each mask that is not zero, all wires with this mask together need at most two shares of each
  input.

The condition examines each wire one time. It does not examine pairs of wires.

## The values of the wires

The reduction of `Masking.MaskedCircuit.wireValue` for a program with 19 gates is slow. The structure
`HasValues` gives a table with the value of each wire. The theorem `HasValues.bind_emitL` adds one
gate. Thus the proof examines the program one time.

## Main statements

* `Masking.MultRandomness.isNI_two_of_masks`: the condition is sufficient for 2-NI.
* `Masking.MultRandomness.and32_implements`: the circuit is correct.
* `Masking.MultRandomness.and32_isNI`: the circuit is 2-NI.

## References

* S. Belaïd, F. Benhamouda, A. Passelègue, E. Prouff, A. Thillard, D. Vergnaud,
  *Randomness Complexity of Private Circuits for Multiplication*, EUROCRYPT 2016.
  The research note `docs/research/04-lower-bounds-and-complexity.md`, Section 1.1, says that the
  paper has a construction with two random bits for `d = 2`. The circuit of this file is a
  reconstruction, not compared with the paper.
-/

@[expose] public section

namespace Masking

namespace MultRandomness

open Cslib.Circuits

/-! ### A sufficient condition for second-order non-interference -/

section Masks

/-- The random part of a wire with the mask `ρ`. -/
def maskValue (ρ : Bool × Bool) (r : Fin 2 → Bool) : Bool := (ρ.1 && r 0) ^^ (ρ.2 && r 1)

/-- The random part is linear in the randomness. -/
theorem maskValue_xor (ρ : Bool × Bool) (r q : Fin 2 → Bool) :
    maskValue ρ (fun i => r i ^^ q i) = (maskValue ρ r ^^ maskValue ρ q) := by
  have h : ∀ a b c d e f : Bool, ((a && (c ^^ d)) ^^ (b && (e ^^ f))) =
      (((a && c) ^^ (b && e)) ^^ ((a && d) ^^ (b && f))) := by decide
  exact h ρ.1 ρ.2 (r 0) (q 0) (r 1) (q 1)

/-- A mask that is not zero gives each value. -/
theorem exists_maskValue_eq : ∀ ρ : Bool × Bool, ρ ≠ (false, false) → ∀ s : Bool,
    ∃ q : Fin 2 → Bool, maskValue ρ q = s := by
  decide

/-- Two different masks that are not zero give each pair of values. -/
theorem exists_maskValue_eq_pair : ∀ ρ σ : Bool × Bool, ρ ≠ (false, false) → σ ≠ (false, false) →
    ρ ≠ σ → ∀ s t : Bool, ∃ q : Fin 2 → Bool, maskValue ρ q = s ∧ maskValue σ q = t := by
  decide

variable {κ W : Type*} {n nO : ℕ} {G : Gadget (Fin 2) κ n nO Bool (Fin 2 → Bool) W}
variable {mask : W → Bool × Bool} {f : W → (Fin 2 → Fin n → Bool) → Bool}

/-- A simulation from a shift of the randomness. For each two inputs that agree on `S`, one shift `q`
gives the change of each probed wire. -/
theorem simulatable_of_shift (hwire : ∀ w x r, G.wire w x r = (f w x ^^ maskValue (mask w) r))
    {P : Finset W} {S : Fin 2 → Finset (Fin n)}
    (h : ∀ x x', AgreeOn S x x' → ∃ q, ∀ w ∈ P, maskValue (mask w) q = (f w x ^^ f w x')) :
    Simulatable (G.obs P) S := by
  intro x x' hx
  obtain ⟨q, hq⟩ := h x x' hx
  let e : (Fin 2 → Bool) ≃ (Fin 2 → Bool) :=
    Function.Involutive.toPerm (fun r i => r i ^^ q i) fun r => by funext i; simp
  refine sameDist_of_equiv e fun r => ?_
  funext w
  change G.wire w.1 x' (fun i => r i ^^ q i) = G.wire w.1 x r
  rw [hwire, hwire, maskValue_xor, hq w.1 w.2]
  cases f w.1 x <;> cases f w.1 x' <;> simp

/-- A sufficient condition for second-order non-interference with two random bits.
Each wire has the form `f w x ⊕ maskValue (mask w) r`. A wire with the mask zero needs at most one
share of each input. For each other mask, all wires with this mask together need at most two shares
of each input. -/
theorem isNI_two_of_masks (hwire : ∀ w x r, G.wire w x r = (f w x ^^ maskValue (mask w) r))
    (hzero : ∀ w, mask w = (false, false) → ∃ S : Fin 2 → Finset (Fin n),
      (∀ u, (S u).card ≤ 1) ∧ ∀ x x', AgreeOn S x x' → f w x = f w x')
    (hclass : ∀ ρ, ρ ≠ (false, false) → ∃ S : Fin 2 → Finset (Fin n),
      (∀ u, (S u).card ≤ 2) ∧ ∀ w, mask w = ρ → ∀ x x', AgreeOn S x x' → f w x = f w x') :
    IsNI G 2 := by
  classical
  have zero (q : Fin 2 → Bool) : maskValue (false, false) q = false := by simp [maskValue]
  -- One probe.
  have one (w : W) : ∃ S : Fin 2 → Finset (Fin n), (∀ u, (S u).card ≤ 1) ∧
      ∀ x x', AgreeOn S x x' → ∃ q, maskValue (mask w) q = (f w x ^^ f w x') := by
    by_cases hw : mask w = (false, false)
    · obtain ⟨S, hS, hs⟩ := hzero w hw
      exact ⟨S, hS, fun x x' hx => ⟨fun _ => false, by rw [hw, zero, hs x x' hx, Bool.xor_self]⟩⟩
    · exact ⟨fun _ => ∅, by simp, fun x x' _ => exists_maskValue_eq _ hw _⟩
  -- Two probes. The first case is a wire with the mask zero and an arbitrary second wire.
  have mixed (w v : W) (hw : mask w = (false, false)) : ∃ S : Fin 2 → Finset (Fin n),
      (∀ u, (S u).card ≤ 2) ∧ ∀ x x', AgreeOn S x x' → ∃ q,
        maskValue (mask w) q = (f w x ^^ f w x') ∧ maskValue (mask v) q = (f v x ^^ f v x') := by
    obtain ⟨S, hS, hs⟩ := hzero w hw
    obtain ⟨T, hT, ht⟩ := one v
    refine ⟨fun u => S u ∪ T u, fun u => (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hS u) (hT u)), fun x x' hx => ?_⟩
    obtain ⟨hxS, hxT⟩ := (agreeOn_union S T x x').mp hx
    obtain ⟨q, hq⟩ := ht x x' hxT
    exact ⟨q, by rw [hw, zero, hs x x' hxS, Bool.xor_self], hq⟩
  have two (w v : W) : ∃ S : Fin 2 → Finset (Fin n),
      (∀ u, (S u).card ≤ 2) ∧ ∀ x x', AgreeOn S x x' → ∃ q,
        maskValue (mask w) q = (f w x ^^ f w x') ∧ maskValue (mask v) q = (f v x ^^ f v x') := by
    by_cases hw : mask w = (false, false)
    · exact mixed w v hw
    by_cases hv : mask v = (false, false)
    · obtain ⟨S, hS, hs⟩ := mixed v w hv
      exact ⟨S, hS, fun x x' hx => (hs x x' hx).imp fun _ h => ⟨h.2, h.1⟩⟩
    by_cases he : mask w = mask v
    · obtain ⟨S, hS, hs⟩ := hclass _ hv
      refine ⟨S, hS, fun x x' hx => ⟨fun _ => false, ?_, ?_⟩⟩
      · rw [hs w he x x' hx]; simp [maskValue]
      · rw [hs v rfl x x' hx]; simp [maskValue]
    · exact ⟨fun _ => ∅, by simp, fun x x' _ => exists_maskValue_eq_pair _ _ hw hv he _ _⟩
  intro P hP
  have hcard : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  rcases hcard with h | h | h
  · obtain rfl := Finset.card_eq_zero.mp h
    exact isNI_zero G ∅ (by simp)
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨S, hS, hs⟩ := one w
    refine ⟨S, by simpa using hS, simulatable_of_shift hwire fun x x' hx => ?_⟩
    simpa using hs x x' hx
  · obtain ⟨w, v, _, rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨S, hS, hs⟩ := two w v
    refine ⟨S, fun u => (hS u).trans h.ge, simulatable_of_shift hwire fun x x' hx => ?_⟩
    simpa using hs x x' hx

end Masks

/-! ### A table of the values of the wires -/

section Evaluation

variable {σ : Signature.{0}} {N : ℕ} {V : Type*} [Inhabited V]

/-- The value of the wire with the identifier `a` in a state of the builder. -/
def valueAt (I : Interpretation σ V) (x : Fin N → V) (s : BuildState σ N) (a : WireId) : V :=
  (resolve N s.size a).elim default (s.program.trace I x)

/-- The value at the identifier of a wire is the value of the wire. -/
theorem valueAt_toId (I : Interpretation σ V) (x : Fin N → V) (s : BuildState σ N)
    (w : Wire N s.size) : valueAt I x s (Wire.toId w) = s.program.trace I x w := by
  rw [valueAt, resolve_toId]
  rfl

/-- The state `s` has `n` gates and `q` allocated random values. The table `T` gives the value of
each wire. -/
structure HasValues (I : Interpretation σ V) (x : Fin N → V) (T : ℕ → V) (n q : ℕ)
    (s : BuildState σ N) : Prop where
  /-- The number of gates. -/
  size : s.size = n
  /-- The number of allocated random values. -/
  rand : s.nextRand = q
  /-- The table gives the value of each wire. -/
  value : ∀ a < N + n, valueAt I x s a = T a

variable {I : Interpretation σ V} {x : Fin N → V} {T : ℕ → V} {n q n' q' : ℕ} {α : Type}
variable {s : BuildState σ N}

/-- The allocation of a random value does not change the values. -/
theorem HasValues.bind_rand (h : HasValues I x T n q s) {base : ℕ} {g : WireId → BuildM σ N α}
    (next : ∀ t, HasValues I x T n (q + 1) t → HasValues I x T n' q' (g (base + q) t).2) :
    HasValues I x T n' q' ((freshRand base >>= g) s).2 := by
  obtain ⟨hn, rfl, hv⟩ := h
  exact next { s with nextRand := s.nextRand + 1 } ⟨hn, rfl, hv⟩

/-- One gate adds one entry of the table. -/
theorem HasValues.bind_emitL (h : HasValues I x T n q s) {op : σ.Op} {args : List WireId}
    {g : WireId → BuildM σ N α} (len : args.length = σ.Arity op) (ha : ∀ a ∈ args, a < N + n)
    (hT : I op (fun i => T (args.getD i.val 0)) = T (N + n))
    (next : ∀ t, HasValues I x T (n + 1) q t → HasValues I x T n' q' (g (N + n) t).2) :
    HasValues I x T n' q' ((emitL op args >>= g) s).2 := by
  obtain ⟨rfl, rfl, hv⟩ := h
  let ids : Fin (σ.Arity op) → WireId := fun i => args.getD i.val 0
  have hi (i : Fin (σ.Arity op)) : ids i < N + s.size := by
    have hi : i.val < args.length := len.symm ▸ i.isLt
    change args.getD i.val 0 < _
    rw [← List.getElem_eq_getD (h := hi)]
    exact ha _ (List.getElem_mem hi)
  have hsome := fun i => (resolve_isSome_iff N s.size (ids i)).2 (hi i)
  have hw (i : Fin (σ.Arity op)) : resolve N s.size (ids i) =
      some ((resolve N s.size (ids i)).get (hsome i)) := (Option.some_get _).symm
  have he : emitL op args s = emit op ids s := by rw [emitL, ite_eq_left len]
  obtain ⟨hs, _, hid⟩ := emit_size_of_wellFormed op ids s hi
  rw [BuildM.bind_apply, he, hid]
  refine next _ ⟨hs, by rw [emit, dite_eq_left hsome], fun a hlt => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (show a < N + s.size + 1 from hlt) with hlt | rfl
  · obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff N s.size a).2 hlt)
    obtain ⟨v', hv'', eq⟩ := emit_trace_old I op ids s x a v hv'
    rw [← hv a hlt]
    simp only [valueAt, hv'', hv', Option.elim_some, eq]
  · obtain ⟨v, hv', eq⟩ := emit_trace_new I op ids s x _ hw
    rw [hid] at hv'
    refine Eq.trans ?_ hT
    rw [valueAt, hv', Option.elim_some, eq]
    refine congrArg (I op) (funext fun i => ?_)
    exact (congrArg (fun o => Option.elim o default (s.program.trace I x)) (hw i)).symm.trans
      (hv _ (hi i))

end Evaluation

/-! ### The circuit -/

/-- The program of an AND gadget with three shares and two random bits.
`c₀ = ((a₀b₀ ⊕ r₀) ⊕ a₀b₂) ⊕ a₂b₀`, `c₁ = ((a₁b₁ ⊕ r₁) ⊕ a₀b₁) ⊕ a₁b₀`,
`c₂ = (((a₂b₂ ⊕ r₀) ⊕ r₁) ⊕ a₁b₂) ⊕ a₂b₁`.
This is a reconstruction, not compared with a paper. -/
def and32Body : BuildM boolSignature (2 * 3 + 2) (List (List WireId)) := do
  let a := shareId 3 0
  let b := shareId 3 1
  let r₀ ← freshRand (randId 2 3 0)
  let r₁ ← freshRand (randId 2 3 0)
  let p₀₀ ← Bit.and (a 0) (b 0)
  let p₀₂ ← Bit.and (a 0) (b 2)
  let p₂₀ ← Bit.and (a 2) (b 0)
  let p₁₁ ← Bit.and (a 1) (b 1)
  let p₀₁ ← Bit.and (a 0) (b 1)
  let p₁₀ ← Bit.and (a 1) (b 0)
  let p₂₂ ← Bit.and (a 2) (b 2)
  let p₁₂ ← Bit.and (a 1) (b 2)
  let p₂₁ ← Bit.and (a 2) (b 1)
  let u ← Bit.xor p₀₀ r₀
  let u ← Bit.xor u p₀₂
  let c₀ ← Bit.xor u p₂₀
  let v ← Bit.xor p₁₁ r₁
  let v ← Bit.xor v p₀₁
  let c₁ ← Bit.xor v p₁₀
  let w ← Bit.xor p₂₂ r₀
  let w ← Bit.xor w r₁
  let w ← Bit.xor w p₁₂
  let c₂ ← Bit.xor w p₂₁
  pure [[c₀, c₁, c₂]]

/-- The AND gadget with three shares and two random bits. -/
def and32 : MaskedCircuit boolSignature (Fin 2) (Fin 1) 3 3 :=
  MaskedCircuit.build 2 3 3 1 2 and32Body

theorem and32_buildOk : MaskedCircuit.buildOk 2 3 3 1 2 and32Body = true := by
  rfl

theorem and32_randCount : and32.randCount = 2 := by
  rfl

/-- The value of an input of the circuit. -/
def and32InputValue (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) : Fin 8 → Bool :=
  ![x 0 0, x 0 1, x 0 2, x 1 0, x 1 1, x 1 2, r 0, r 1]

/-- The value of a gate, in the form of the circuit. -/
def and32GateValue (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) : Fin 19 → Bool :=
  let p := fun i j => x 0 i && x 1 j
  ![p 0 0, p 0 2, p 2 0, p 1 1, p 0 1, p 1 0, p 2 2, p 1 2, p 2 1,
    p 0 0 ^^ r 0, p 0 0 ^^ r 0 ^^ p 0 2, p 0 0 ^^ r 0 ^^ p 0 2 ^^ p 2 0,
    p 1 1 ^^ r 1, p 1 1 ^^ r 1 ^^ p 0 1, p 1 1 ^^ r 1 ^^ p 0 1 ^^ p 1 0,
    p 2 2 ^^ r 0, p 2 2 ^^ r 0 ^^ r 1, p 2 2 ^^ r 0 ^^ r 1 ^^ p 1 2,
    p 2 2 ^^ r 0 ^^ r 1 ^^ p 1 2 ^^ p 2 1]

/-- The values of the wires in the sequence of the identifiers. -/
def and32Table (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) (a : ℕ) : Bool :=
  if h : a < 8 then and32InputValue x r ⟨a, h⟩
  else if h : a - 8 < 19 then and32GateValue x r ⟨a - 8, h⟩ else false

theorem and32_inputVec (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) :
    and32.inputVec x r = and32InputValue x r := by
  funext a
  change Fin 8 at a
  fin_cases a <;> rfl

/-- The table gives the value of each wire. The proof examines each gate one time. -/
theorem and32_hasValues (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) :
    HasValues boolInterp (and32InputValue x r) (and32Table x r) 19 2 and32Body.run'.2 := by
  have h : HasValues (N := 2 * 3 + 2) boolInterp (and32InputValue x r) (and32Table x r) 0 0
      (BuildState.empty _ _) := by
    refine ⟨rfl, rfl, fun a ha => ?_⟩
    have ha : a < 8 := ha
    simp [valueAt, resolve, ha, and32Table, Program.trace]
  unfold and32Body BuildM.run'
  refine h.bind_rand fun _ h => ?_
  refine h.bind_rand fun _ h => ?_
  iterate 19 refine h.bind_emitL rfl (by decide) rfl fun _ h => ?_
  exact h

theorem and32_input (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) (a : Fin 8) :
    and32.wireValue boolInterp x r (some (.input a)) = and32InputValue x r a := by
  rw [← and32_inputVec]
  rfl

theorem and32_gate (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) (j : Fin 19) :
    and32.wireValue boolInterp x r (some (.gate j)) = and32GateValue x r j := by
  have h := (and32_hasValues x r).value (8 + j.val) (Nat.add_lt_add_left j.isLt 8)
  have ht : and32Table x r (8 + j.val) = and32GateValue x r j := by simp [and32Table]
  rw [← ht, ← h, ← and32_inputVec]
  exact (valueAt_toId boolInterp (and32.inputVec x r) and32Body.run'.2 (.gate j)).symm

/-! ### The correctness -/

theorem and32_out (j : Fin 3) :
    and32.out 0 j = some (.gate (![(11 : Fin 19), (14 : Fin 19), (18 : Fin 19)] j)) := by
  fin_cases j <;> rfl

theorem and32_output (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) (j : Fin 3) :
    (and32.toGadget boolInterp).output x r 0 j =
      and32GateValue x r (![(11 : Fin 19), (14 : Fin 19), (18 : Fin 19)] j) :=
  (congrArg (and32.wireValue boolInterp x r) (and32_out j)).trans (and32_gate x r _)

/-- The gadget is correct. -/
theorem and32_implements :
    Implements (and32.toGadget boolInterp) (boolEncoding 3) (boolEncoding 3)
      (fun s _ => s 0 && s 1) := by
  intro x r i
  rw [Subsingleton.elim i 0, show (and32.toGadget boolInterp).output x r 0 = _ from
    funext (and32_output x r)]
  have correct : ∀ a₀ a₁ a₂ b₀ b₁ b₂ r₀ r₁ : Bool,
      (((((a₀ && b₀) ^^ r₀) ^^ (a₀ && b₂)) ^^ (a₂ && b₀)) ^^
        ((((a₁ && b₁) ^^ r₁) ^^ (a₀ && b₁)) ^^ (a₁ && b₀) ^^
          ((((((a₂ && b₂) ^^ r₀) ^^ r₁) ^^ (a₁ && b₂)) ^^ (a₂ && b₁)) ^^ false))) =
        ((a₀ ^^ (a₁ ^^ (a₂ ^^ false))) && (b₀ ^^ (b₁ ^^ (b₂ ^^ false)))) := by decide
  exact correct (x 0 0) (x 0 1) (x 0 2) (x 1 0) (x 1 1) (x 1 2) (r (0 : Fin 2)) (r (1 : Fin 2))

/-! ### The security -/

/-- The mask of an input of the circuit. The random bits have the masks `(1, 0)` and `(0, 1)`. -/
def and32InputMask : Fin 8 → Bool × Bool :=
  ![(false, false), (false, false), (false, false), (false, false), (false, false), (false, false),
    (true, false), (false, true)]

/-- The part of a circuit input that does not depend on the randomness. -/
def and32InputPart (x : Fin 2 → Fin 3 → Bool) : Fin 8 → Bool :=
  ![x 0 0, x 0 1, x 0 2, x 1 0, x 1 1, x 1 2, false, false]

/-- The mask of a gate. -/
def and32GateMask : Fin 19 → Bool × Bool :=
  ![(false, false), (false, false), (false, false), (false, false), (false, false), (false, false),
    (false, false), (false, false), (false, false),
    (true, false), (true, false), (true, false), (false, true), (false, true), (false, true),
    (true, false), (true, true), (true, true), (true, true)]

/-- The part of a gate that does not depend on the randomness. -/
def and32GatePart (x : Fin 2 → Fin 3 → Bool) : Fin 19 → Bool :=
  let p := fun i j => x 0 i && x 1 j
  ![p 0 0, p 0 2, p 2 0, p 1 1, p 0 1, p 1 0, p 2 2, p 1 2, p 2 1,
    p 0 0, p 0 0 ^^ p 0 2, p 0 0 ^^ p 0 2 ^^ p 2 0,
    p 1 1, p 1 1 ^^ p 0 1, p 1 1 ^^ p 0 1 ^^ p 1 0,
    p 2 2, p 2 2, p 2 2 ^^ p 1 2, p 2 2 ^^ p 1 2 ^^ p 2 1]

/-- The mask of a wire of `and32`. -/
def and32Mask : Option (Wire and32.inputCount and32.size) → Bool × Bool
  | none => (false, false)
  | some (.input a) => and32InputMask a
  | some (.gate j) => and32GateMask j

/-- The part of a wire of `and32` that does not depend on the randomness. -/
def and32Part : Option (Wire and32.inputCount and32.size) → (Fin 2 → Fin 3 → Bool) → Bool
  | none, _ => false
  | some (.input a), x => and32InputPart x a
  | some (.gate j), x => and32GatePart x j

theorem and32InputValue_eq (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) (a : Fin 8) :
    and32InputValue x r a = (and32InputPart x a ^^ maskValue (and32InputMask a) r) := by
  fin_cases a <;> simp [and32InputValue, and32InputPart, and32InputMask, maskValue]

theorem and32GateValue_eq (x : Fin 2 → Fin 3 → Bool) (r : Fin 2 → Bool) (j : Fin 19) :
    and32GateValue x r j = (and32GatePart x j ^^ maskValue (and32GateMask j) r) := by
  cases h₀ : r 0 <;> cases h₁ : r 1 <;> fin_cases j <;>
    simp [and32GateValue, and32GatePart, and32GateMask, maskValue, h₀, h₁, -Bool.not_and]

/-- Each wire is the sum of a part without randomness and a sum of random bits. -/
theorem and32_wire (w : Option (Wire and32.inputCount and32.size)) (x : Fin 2 → Fin 3 → Bool)
    (r : Fin 2 → Bool) :
    (and32.toGadget boolInterp).wire w x r = (and32Part w x ^^ maskValue (and32Mask w) r) := by
  rcases w with _ | (a | j)
  · have h : ∀ a b : Bool, false = (false ^^ ((false && a) ^^ (false && b))) := by decide
    exact h (r 0) (r 1)
  · exact (and32_input x r a).trans (and32InputValue_eq x r a)
  · exact (and32_gate x r j).trans (and32GateValue_eq x r j)

/-- A function of one share of each input. -/
theorem and32_local (i j : Fin 3) (g : Bool → Bool → Bool) :
    ∃ S : Fin 2 → Finset (Fin 3), (∀ u, (S u).card ≤ 1) ∧
      ∀ x x' : Fin 2 → Fin 3 → Bool, AgreeOn S x x' → g (x 0 i) (x 1 j) = g (x' 0 i) (x' 1 j) := by
  refine ⟨fun u => {if u = 0 then i else j}, by simp, fun x x' hx => ?_⟩
  rw [hx 0 i (by simp), hx 1 j (by simp)]

/-- A wire with the mask zero needs at most one share of each input. -/
theorem and32Part_local (w : Option (Wire and32.inputCount and32.size))
    (hw : and32Mask w = (false, false)) : ∃ S : Fin 2 → Finset (Fin 3),
      (∀ u, (S u).card ≤ 1) ∧ ∀ x x', AgreeOn S x x' → and32Part w x = and32Part w x' := by
  rcases w with _ | (a | j)
  · exact ⟨fun _ => ∅, by simp, fun _ _ _ => rfl⟩
  · change Fin 8 at a
    fin_cases a
    · exact and32_local 0 0 fun a _ => a
    · exact and32_local 1 0 fun a _ => a
    · exact and32_local 2 0 fun a _ => a
    · exact and32_local 0 0 fun _ b => b
    · exact and32_local 0 1 fun _ b => b
    · exact and32_local 0 2 fun _ b => b
    all_goals exact absurd hw (by decide)
  · change Fin 19 at j
    fin_cases j
    · exact and32_local 0 0 and
    · exact and32_local 0 2 and
    · exact and32_local 2 0 and
    · exact and32_local 1 1 and
    · exact and32_local 0 1 and
    · exact and32_local 1 0 and
    · exact and32_local 2 2 and
    · exact and32_local 1 2 and
    · exact and32_local 2 1 and
    all_goals exact absurd hw (by decide)

/-- The shares that the wires with one mask need: the shares 0 and 2 for the mask `(1, 0)`, the
shares 0 and 1 for the mask `(0, 1)`, and the shares 1 and 2 for the mask `(1, 1)`. -/
def and32Shares : Bool × Bool → Finset (Fin 3)
  | (true, false) => {0, 2}
  | (false, true) => {0, 1}
  | (true, true) => {1, 2}
  | (false, false) => ∅

theorem and32InputPart_class (a : Fin 8) (ha : and32InputMask a ≠ (false, false))
    (x x' : Fin 2 → Fin 3 → Bool) : and32InputPart x a = and32InputPart x' a := by
  fin_cases a
  iterate 6 exact absurd rfl ha
  all_goals rfl

theorem and32GatePart_class (j : Fin 19) (hj : and32GateMask j ≠ (false, false))
    (x x' : Fin 2 → Fin 3 → Bool) (hx : AgreeOn (fun _ => and32Shares (and32GateMask j)) x x') :
    and32GatePart x j = and32GatePart x' j := by
  have h (u : Fin 2) (i : Fin 3) (hi : i ∈ and32Shares (and32GateMask j)) : x u i = x' u i :=
    hx u i hi
  fin_cases j
  iterate 9 exact absurd rfl hj
  iterate 3
    · simp [and32GatePart, h 0 0 (by decide), h 0 2 (by decide), h 1 0 (by decide),
        h 1 2 (by decide)]
  iterate 3
    · simp [and32GatePart, h 0 0 (by decide), h 0 1 (by decide), h 1 0 (by decide),
        h 1 1 (by decide)]
  · simp [and32GatePart, h 0 2 (by decide), h 1 2 (by decide)]
  iterate 3
    · simp [and32GatePart, h 0 1 (by decide), h 0 2 (by decide), h 1 1 (by decide),
        h 1 2 (by decide)]

/-- All wires with one mask that is not zero need at most two shares of each input. -/
theorem and32Part_class (ρ : Bool × Bool) (hρ : ρ ≠ (false, false)) :
    ∃ S : Fin 2 → Finset (Fin 3), (∀ u, (S u).card ≤ 2) ∧
      ∀ w, and32Mask w = ρ → ∀ x x', AgreeOn S x x' → and32Part w x = and32Part w x' := by
  have hcard : ∀ ρ, (and32Shares ρ).card ≤ 2 := by decide
  refine ⟨fun _ => and32Shares ρ, fun _ => hcard ρ, ?_⟩
  rintro w rfl x x' hx
  rcases w with _ | (a | j)
  · rfl
  · exact and32InputPart_class a hρ x x'
  · exact and32GatePart_class j hρ x x' hx

/-- The gadget is 2-NI. -/
theorem and32_isNI : IsNI (and32.toGadget boolInterp) 2 :=
  isNI_two_of_masks and32_wire and32Part_local and32Part_class

end MultRandomness

end Masking
