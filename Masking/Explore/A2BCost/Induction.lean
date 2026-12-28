/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Model

/-!
# Induction over the wires of a program

The value of each wire of a straight-line program is a function of the circuit inputs.
This file gives one induction principle for such functions
(`Masking.A2BCost.trace_induction`). A property that holds for the inputs and that each permitted gate
keeps holds for each wire. The property can have a grade, for example a bound on the algebraic
degree that grows with the number of AND gates.

The file also gives elementary facts about `countOps` and the correctness equation of an
A2B circuit (`Masking.A2BCircuit.out_xor_out`).
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

namespace A2BCost

section Induction

variable {σ : Signature.{0}} {n : ℕ} {U : Type}

/-- Graded induction over the wires of a program.
Each gate has a weight `wt`. If the inputs have the property `P 0`, if `P` is monotone in the
grade, and if a permitted gate on arguments with `P c` gives a value with `P (c + wt op)`, then
each wire has the property `P` for the total weight of the program.
All gates must be permitted: `countOps p (fun op => !ok op) = 0`. -/
theorem trace_induction (I : Interpretation σ U) (ok : σ.Op → Bool) (wt : σ.Op → ℕ)
    (P : ℕ → ((Fin n → U) → U) → Prop)
    (mono : ∀ c c' f, c ≤ c' → P c f → P c' f)
    (hin : ∀ i : Fin n, P 0 (fun x => x i))
    (hgate : ∀ op, ok op = true → ∀ (args : Fin (σ.Arity op) → (Fin n → U) → U) (c : ℕ),
      (∀ j, P c (args j)) → P (c + wt op) (fun x => I op (fun j => args j x)))
    {g : ℕ} (p : Program σ n g) (hp : countOps p (fun op => !ok op) = 0) :
    ∀ w, P (weightedSize p wt) (fun x => p.trace I x w) := by
  induction p with
  | empty =>
    intro w
    cases w with
    | input i => exact hin i
    | gate j => exact j.elim0
  | gate q line ih =>
    rw [countOps_gate] at hp
    have hq : countOps q (fun op => !ok op) = 0 := by omega
    have hok : ok line.op = true := by
      cases h : ok line.op
      · simp [h] at hp
      · rfl
    have ih := ih hq
    intro w
    rw [weightedSize_gate]
    cases w with
    | input i => exact mono 0 _ _ (Nat.zero_le _) (hin i)
    | gate j =>
      induction j using Fin.lastCases with
      | last =>
        have h := hgate line.op hok (fun j x => q.trace I x (line.wires j)) _
          (fun j => ih (line.wires j))
        refine (congrArg (P _) ?_).mp h
        funext x
        show _ = (q.gate line).eval I x (Fin.last _)
        rw [Program.eval_gate_last]
        rfl
      | cast j =>
        apply mono _ _ _ (Nat.le_add_right _ _)
        refine (congrArg (P _) ?_).mp (ih (.gate j))
        funext x
        exact (Program.trace_gate_castSucc q line I x (.gate j)).symm

/-- Without a weight: a property that holds for the inputs and that each permitted gate keeps
holds for each wire. -/
theorem trace_induction' (I : Interpretation σ U) (ok : σ.Op → Bool)
    (P : ((Fin n → U) → U) → Prop)
    (hin : ∀ i : Fin n, P (fun x => x i))
    (hgate : ∀ op, ok op = true → ∀ (args : Fin (σ.Arity op) → (Fin n → U) → U),
      (∀ j, P (args j)) → P (fun x => I op (fun j => args j x)))
    {g : ℕ} (p : Program σ n g) (hp : countOps p (fun op => !ok op) = 0) :
    ∀ w, P (fun x => p.trace I x w) :=
  trace_induction I ok (fun _ => 0) (fun _ => P) (fun _ _ _ _ h => h) hin
    (fun op hop args _ h => hgate op hop args h) p hp

/-! ### Counting gates -/

variable {g : ℕ}

/-- A predicate that implies a second predicate counts at most as many gates. -/
theorem countOps_mono (p : Program σ n g) {pred pred' : σ.Op → Bool}
    (h : ∀ op, pred op = true → pred' op = true) : countOps p pred ≤ countOps p pred' := by
  induction p with
  | empty => exact le_rfl
  | gate q line ih =>
    rw [countOps_gate, countOps_gate]
    have := h line.op
    rcases hp : pred line.op <;> rcases hp' : pred' line.op <;> simp [hp, hp'] at this ⊢ <;>
      omega

/-- Two predicates that are never true together count at most all gates. -/
theorem countOps_add_le (p : Program σ n g) {pred pred' : σ.Op → Bool}
    (h : ∀ op, pred op = true → pred' op = false) : countOps p pred + countOps p pred' ≤ g := by
  induction p with
  | empty => exact le_rfl
  | gate q line ih =>
    rw [countOps_gate, countOps_gate]
    have := h line.op
    rcases hp : pred line.op <;> rcases hp' : pred' line.op <;> simp [hp, hp'] at this ⊢ <;>
      omega

/-- Inclusion and exclusion: the gates with both properties. -/
theorem countOps_add_le_countOps_and (p : Program σ n g) (pred pred' : σ.Op → Bool) :
    countOps p pred + countOps p pred' ≤ countOps p (fun op => pred op && pred' op) + g := by
  induction p with
  | empty => exact le_rfl
  | gate q line ih =>
    rw [countOps_gate, countOps_gate, countOps_gate]
    cases pred line.op <;> cases pred' line.op <;> simp <;> omega

end Induction

/-! ### A2B circuits -/

/-- The value of a wire of the gadget of a masked circuit. -/
theorem MaskedCircuit.toGadget_wire {ι κ : Type*} {nI nO : ℕ} {V : Type} [Inhabited V]
    {σ : Signature.{0}} (c : MaskedCircuit σ ι κ nI nO) (I : Interpretation σ V)
    (w : Option (Wire c.inputCount c.size)) (x : ι → Fin nI → V) (r : Fin c.randCount → V) :
    (c.toGadget I).wire w x r = w.elim default (c.program.trace I (c.inputVec x r)) := by
  cases w <;> rfl

end A2BCost

variable {k : ℕ}

/-- The correctness equation of an A2B circuit: the XOR of the two output shares is the sum of
the two input shares. -/
theorem A2BCircuit.out_xor_out {c : A2BCircuit k}
    (h : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s))
    (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin c.randCount → BitVec k) :
    (c.toGadget (wordInterp k)).wire (c.out 0 0) x ρ ^^^
      (c.toGadget (wordInterp k)).wire (c.out 0 1) x ρ = x 0 0 + x 0 1 := by
  have e := h x ρ 0
  simp only [xorEncoding, addEncoding, xorSum_two, Fin.sum_univ_two, Gadget.output_apply,
    MaskedCircuit.toGadget_out] at e
  exact e

namespace A2BCost

/-- The circuit inputs are additive in the shares and the random values. -/
theorem MaskedCircuit.inputVec_add {ι κ : Type*} {nI nO : ℕ} {σ : Signature.{0}}
    (c : MaskedCircuit σ ι κ nI nO) (x x' : ι → Fin nI → BitVec k)
    (r r' : Fin c.randCount → BitVec k) :
    c.inputVec (x + x') (r + r') = c.inputVec x r + c.inputVec x' r' := by
  funext a
  simp only [MaskedCircuit.inputVec, Pi.add_apply]
  cases c.src a <;> rfl

/-- The circuit inputs are zero for zero shares and zero random values. -/
theorem MaskedCircuit.inputVec_zero {ι κ : Type*} {nI nO : ℕ} {σ : Signature.{0}}
    (c : MaskedCircuit σ ι κ nI nO) :
    c.inputVec (0 : ι → Fin nI → BitVec k) (0 : Fin c.randCount → BitVec k) = 0 := by
  funext a
  simp only [MaskedCircuit.inputVec, Pi.zero_apply]
  cases c.src a <;> rfl

/-- The circuit inputs are XOR-linear in the shares and the random values. -/
theorem MaskedCircuit.inputVec_xor {ι κ : Type*} {nI nO : ℕ} {σ : Signature.{0}}
    (c : MaskedCircuit σ ι κ nI nO) (x x' : ι → Fin nI → BitVec k)
    (r r' : Fin c.randCount → BitVec k) (a : Fin c.inputCount) :
    c.inputVec (fun i j => x i j ^^^ x' i j) (fun q => r q ^^^ r' q) a =
      c.inputVec x r a ^^^ c.inputVec x' r' a := by
  unfold MaskedCircuit.inputVec
  cases c.src a <;> rfl

end A2BCost

end Masking
