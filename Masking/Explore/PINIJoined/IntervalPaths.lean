/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.Modulus
public import Masking.Explore.PINIJoined.RegisteredPaths
public import Masking.Explore.PINIModQ.TreeWidth
public import Masking.Explore.PINIModQ.IntervalComparison
public import Masking.Explore.PINIConv.RegisterErasure

/-!
# Registered residue addition and erasure of composed programs

Two copies of the interval conversion use independent tapes in parallel.
The adder receives their Boolean outputs. Erasure applies to any compiled
path, including paths with several input ports.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed PINIConv PINIModQ BCZ

variable {n k : ℕ}

/-- Two copies of the conversion and one modular adder. -/
def residueBudget (a : RegisteredConversion n k) (q : ℕ) : Budget :=
  let c := robustAddQ n k q
  ⟨2*a.size+c.size, 2*a.regCount+c.regCount, 2*a.randCount+c.randCount,
    a.depth regCost+c.depth regCost⟩

/-- The registered sum has robust PINI at every order. For positive q the
domain below is exact for correctness of both cells on residue inputs.
Each arithmetic share must be below q. -/
theorem interval_modulus (n k q : ℕ) :
    let a := robustRecA2BQ n k q
    let c := robustAddQ n k q
    let i := regInterp (wordInterp k)
    let u := ((a.toGadget i).par (a.toGadget i)).comapOutputs pairIdx
    let s := (c.toGadget i).comp u
    let e := compExt u (parExt a.glitchExt a.glitchExt) c.glitchExt c.inputSrc
    (∀ t, IsRobustPINI s e t) ∧
    (0 < q → (FromResidues q (a.toGadget i) ∧ CorrectSum (c.toGadget i) q ∧
      AddsResidues q s ↔ n = 0 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k)) := by
  constructor
  · intro t
    have a := robustRecA2BQ_isRobustPINI n k q t
    have c := robustAddQ_isRobustPINI n k q t
    have e := (robustRecA2BQ n k q).isExtension_glitchExt (regInterp (wordInterp k))
    exact c.comp ((a.par a).comapOutputs pairIdx) (Gadget.IsExtension.par e e)
      ((robustAddQ n k q).isInputMap_inputSrc _)
  · intro hq
    refine ⟨fun h => (robustAddQ_width_iff n k q hq).mp h.2.1, fun h => ?_⟩
    have ha : FromResidues q ((robustRecA2BQ n k q).toGadget (regInterp (wordInterp k))) :=
      (robustRecA2BQ_width_iff n k q hq).mpr (by omega)
    have hc := (robustAddQ_width_iff n k q hq).mpr h
    exact ⟨ha,hc,addsResidues_of_cells hq ha hc⟩

/-- The path saves twice the difference in each conversion count.
Both conversion trees have the same register depth. -/
theorem interval_savings (n k q : ℕ) :
    let a := robustRecA2BQ n k q
    let b := robustA2BQ n k q
    let p := residueBudget a q
    let u := residueBudget b q
    p = ⟨2*intervalQGates n k+RegSum.size n k,
      2*intervalQRegs n k+RegSum.registers n k,
      2*intervalQWords n k+RegSum.words n k,
      if n = 0 then 0 else (Nat.clog 2 n+1)*RegSum.depth k⟩ ∧
    u.gates-p.gates = 2*(b.size-a.size) ∧ u.regs-p.regs = 2*(b.regCount-a.regCount) ∧
    u.words-p.words = 2*(b.randCount-a.randCount) ∧ p.stages = u.stages ∧
    (p.gates < u.gates ↔ 2 ≤ n) ∧ (p.regs < u.regs ↔ 2 ≤ n) ∧
    (p.words < u.words ↔ 3 ≤ n) := by
  dsimp only [residueBudget]
  constructor
  · obtain ⟨g,r,w,d⟩ := robustRecA2BQ_cost n k q
    obtain ⟨s,t,v,e⟩ := robustAddQ_cost n k q
    rw [g,r,w,d,s,t,v,e]
    split
    next h => simp [h]
    next => rw [Nat.add_mul,one_mul]
  · obtain ⟨g,r,w,d,_⟩ := robustRecA2BQ_vs_robustA2BQ n k q
    rw [d]
    omega

/-- Erasure preserves each output share for the same input and tape,
even for a composed program with several input or output ports. -/
theorem erased_output {ι κ : Type} (c : RegisterCircuit (regSignature (wordSignature k)) ι κ n n) :
    ((eraseRegisters c).toGadget (wordInterp k)).output =
      (c.toGadget (regInterp (wordInterp k))).output := by
  funext x r i j
  have e : (eraseRegisters c).inputVec x r = c.inputVec x r := by
    funext a
    unfold MaskedCircuit.inputVec
    simp only [eraseRegisters]
    cases c.src a <;> rfl
  change ((eraseRegisters c).toGadget (wordInterp k)).wire
    ((c.out i j).map (Erase.lower c.program).wire) x r =
    (c.toGadget (regInterp (wordInterp k))).wire (c.out i j) x r
  cases c.out i j with
  | none => rfl
  | some w =>
    simp only [MaskedCircuit.toGadget, MaskedCircuit.wireValue, e]
    exact Erase.trace c.program (wordInterp k) (c.inputVec x r) w

/-- A path with accurate register marks loses exactly its register gates.
All tape positions and output shares agree. The security conclusion uses
ordinary probes at each order. -/
theorem erase_path {ι κ : Type} [Fintype κ]
    (c : RegisterCircuit (regSignature (wordSignature k)) ι κ n n)
    (hm : c.isReg = isRegGate c.program) (hv : c.WellFormed ∧ c.Complete)
    (hp : ∀ t, IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) :
    let d := eraseRegisters c
    d.WellFormed ∧ d.Complete ∧ d.size+c.regCount = c.size ∧ d.randCount = c.randCount ∧
    (d.toGadget (wordInterp k)).output = (c.toGadget (regInterp (wordInterp k))).output ∧
    ∀ t, IsPINI (d.toGadget (wordInterp k)) t := by
  obtain ⟨f,u⟩ := eraseRegisters_valid c hv
  obtain ⟨g,w⟩ := eraseRegisters_cost c hm
  exact ⟨f,u,g,w,erased_output c,fun t => eraseRegisters_isPINI (hp t)⟩

end Masking.PINIJoined
