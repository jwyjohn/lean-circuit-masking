/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Seq
public import Masking.Robust.Circuit

/-!
# Erasing registers under standard probes

Translate each register output to the wire at its input. Keep each
ordinary gate once. The map from the old wires onto the new wires
preserves all stable values and all designated outputs.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

namespace Erase

variable {σ : Signature.{0}} {N g m : ℕ} {V : Type*}

/-- A program on the plain signature and the destination of every old wire. -/
structure Image (σ : Signature.{0}) (N g : ℕ) where
  /-- Number of ordinary gates. -/
  size : ℕ
  /-- Ordinary gates in program order. -/
  prog : Program σ N size
  /-- Destination of a signal, including aliases. -/
  wire : Wire N g → Wire N size

/-- Extend a wire map to the newest gate. -/
def extend (f : Wire N g → Wire N m) (u : Wire N m) :
    Wire N (g+1) → Wire N m
  | .input i => f (.input i)
  | .gate j => if h : j.val < g then f (.gate ⟨j.val,h⟩) else u

private theorem extend_old (f : Wire N g → Wire N m) (u : Wire N m) (w : Wire N g) :
    extend f u w.castSucc = f w := by
  cases w <;> simp [extend]

private theorem extend_new (f : Wire N g → Wire N m) (u : Wire N m) :
    extend f u (.gate (Fin.last _)) = u := by simp [extend]

/-- Extend the program by an ordinary gate or alias the input of a register. -/
def append (q : Image σ N g) : Line (regSignature σ) N g → Image σ N (g+1)
  | ⟨.reg, args⟩ => ⟨q.size, q.prog, extend q.wire (q.wire (args 0))⟩
  | ⟨.gate op, args⟩ =>
    ⟨q.size + 1, q.prog.gate ⟨op, q.wire ∘ args⟩,
      extend (Wire.castSucc ∘ q.wire) (.gate (Fin.last _))⟩

/-- Replace all register operations by aliases. -/
def lower : {g : ℕ} → Program (regSignature σ) N g → Image σ N g
  | _, .empty => ⟨0,.empty,id⟩
  | _, .gate p l => append (lower p) l

private theorem cases_wire (w : Wire N (g+1)) :
    (∃ v : Wire N g, w = v.castSucc) ∨ w = .gate (Fin.last _) := by
  cases w with
  | input i => exact .inl ⟨.input i,rfl⟩
  | gate j =>
    cases j using Fin.lastCases with
    | last => exact .inr rfl
    | cast i => exact .inl ⟨.gate i,rfl⟩

private theorem extension_onto (f : Wire N g → Wire N m) (u : Wire N m)
    (h : ∀ w, (∃ v, f v = w) ∨ w = u) : Function.Surjective (extend f u) := by
  intro w
  rcases h w with ⟨v,rfl⟩ | rfl
  · exact ⟨v.castSucc, extend_old _ _ _⟩
  exact ⟨.gate (Fin.last _),extend_new _ _⟩

/-- Each remaining wire has an old representative. -/
theorem onto (p : Program (regSignature σ) N g) : Function.Surjective (lower p).wire := by
  induction p with
  | empty => exact Function.surjective_id
  | gate p l ih =>
    obtain ⟨op,args⟩ := l
    cases op with
    | reg => exact extension_onto _ _ fun w => Or.inl (ih w)
    | gate op =>
      apply extension_onto (Wire.castSucc ∘ (lower p).wire) (.gate (Fin.last _))
      intro w
      rcases cases_wire w with ⟨v,rfl⟩ | rfl
      · obtain ⟨u,rfl⟩ := ih v
        exact .inl ⟨u,rfl⟩
      exact .inr rfl

private theorem last (p : Program σ N g) (l : Line σ N g) (I : Interpretation σ V)
    (x : Fin N → V) : (p.gate l).trace I x (.gate (Fin.last _)) =
      I l.op (fun i => p.trace I x (l.wires i)) := Program.eval_gate_last ..

/-- The wire map preserves stable values for every interpretation. -/
theorem trace (p : Program (regSignature σ) N g) (I : Interpretation σ V) (x : Fin N → V)
    (w : Wire N g) : (lower p).prog.trace I x ((lower p).wire w) = p.trace (regInterp I) x w := by
  induction p with
  | empty => cases w with
    | input => rfl
    | gate j => exact j.elim0
  | gate p l ih =>
    obtain ⟨op,args⟩ := l
    rcases cases_wire w with ⟨v,rfl⟩ | rfl
    · rw [Program.trace_gate_castSucc]
      cases op <;> simp only [lower, append, extend_old, Function.comp_apply,
        Program.trace_gate_castSucc, ih]
    rw [last]
    cases op with
    | reg =>
      simp only [lower,append,extend_new,regInterp,ih]
    | gate op =>
      simp only [lower,append,extend_new,last,regInterp,Function.comp_apply,ih]

/-- The output size excludes exactly the explicit register gates. -/
theorem count (p : Program (regSignature σ) N g) :
    (lower p).size + (Finset.univ.filter fun j => isRegGate p j = true).card = g := by
  induction p with
  | empty => simp [lower]
  | gate p l ih =>
    have eq : (Finset.univ.filter fun j => isRegGate (p.gate l) j = true).card =
        (Finset.univ.filter fun j => isRegGate p j = true).card + if l.op.isReg then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by simp [isRegGate]
      · simp [isRegGate]
    rw [eq]
    obtain ⟨op,args⟩ := l
    cases op <;> simp [lower,append,RegOp.isReg] <;> omega

end Erase

variable {σ : Signature.{0}} {ι κ : Type*} {n m t : ℕ} {V : Type*}

/-- Remove explicit registers and retain the entire input and random layout. -/
def eraseRegisters (c : RegisterCircuit (regSignature σ) ι κ n m) :
    MaskedCircuit σ ι κ n m :=
  let q := Erase.lower c.program
  ⟨c.inputCount,c.randCount,q.size,q.prog,c.src,fun l j => (c.out l j).map q.wire⟩

/-- Exact gate and tape counts for an accurately marked circuit. -/
theorem eraseRegisters_cost (c : RegisterCircuit (regSignature σ) ι κ n m)
    (hc : c.isReg = isRegGate c.program) :
    (eraseRegisters c).size + c.regCount = c.size ∧
    (eraseRegisters c).randCount = c.randCount := by
  rw [RegisterCircuit.regCount,hc]
  exact ⟨Erase.count c.program,rfl⟩

/-- The erased circuit still has all outputs and all input ports. -/
theorem eraseRegisters_valid (c : RegisterCircuit (regSignature σ) ι κ n m)
    (h : c.WellFormed ∧ c.Complete) :
    (eraseRegisters c).WellFormed ∧ (eraseRegisters c).Complete :=
  ⟨fun l j => by simp [eraseRegisters,h.1 l j], h.2⟩

private theorem stable [Inhabited V] (c : RegisterCircuit (regSignature σ) ι κ n m)
    (I : Interpretation σ V) (w : Option (Wire c.inputCount c.size)) (x : ι → Fin n → V)
    (ρ : Fin c.randCount → V) :
    ((eraseRegisters c).toGadget I).wire (w.map (Erase.lower c.program).wire) x ρ =
      (c.toGadget (regInterp I)).wire w x ρ := by
  cases w with
  | none => rfl
  | some w =>
    have h : (eraseRegisters c).inputVec x ρ = c.inputVec x ρ := by
      funext a
      unfold MaskedCircuit.inputVec
      simp only [eraseRegisters]
      cases c.src a <;> rfl
    simp only [MaskedCircuit.toGadget, MaskedCircuit.wireValue, h]
    exact Erase.trace c.program I (c.inputVec x ρ) w

/-- The conversion equation is unchanged by erasure. -/
theorem eraseRegisters_implements [Inhabited V] {c : RegisterCircuit (regSignature σ) ι κ n m}
    {I : Interpretation σ V} {E : Encoding n V} {F : Encoding m V} {f : (ι → V) → κ → V}
    (h : Implements (c.toGadget (regInterp I)) E F f) :
    Implements ((eraseRegisters c).toGadget I) E F f := by
  intro x ρ l
  exact (congrArg F.decode (funext fun j => stable c I (c.out l j) x ρ)).trans (h x ρ l)

/-- Robust PINI on the registered program gives ordinary PINI on the erased program. -/
theorem eraseRegisters_isPINI [Inhabited V] [Fintype V] [DecidableEq V] [Fintype κ]
    {c : RegisterCircuit (regSignature σ) ι κ n n} {I : Interpretation σ V}
    (h : IsRobustPINI (c.toGadget (regInterp I)) c.glitchExt t) :
    IsPINI ((eraseRegisters c).toGadget I) t := by
  refine isPINI_of_wireMap (Option.map (Erase.lower c.program).wire) (Equiv.refl _)
    (stable c I) ?_ (fun _ _ => rfl) (h.isPINI (c.isExtension_glitchExt _))
  rintro (_ | w)
  · exact ⟨none,rfl⟩
  obtain ⟨v,rfl⟩ := Erase.onto c.program w
  exact ⟨some v,rfl⟩

end Masking.PINIConv
