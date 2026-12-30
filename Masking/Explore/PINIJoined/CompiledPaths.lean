/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.IntervalPaths
public import Masking.Explore.PINIMixed.StageFacts

/-!
# Exact register depth of compiled paths

Two input branches have equal depth. Each branch reads one operand.
Their outputs feed one common stage. The stage compiler certifies the
actual register operations, the depth and the glitch extension.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed PINIConv PINIModQ Pipeline

variable {n k : ℕ}

/-- One registered circuit with two word inputs and one word output. -/
abbrev SumCircuit (n k : ℕ) :=
  RegisterCircuit (regSignature (wordSignature k)) (Fin 2) (Fin 1) n n

/-- Exact costs and security of one circuit and its erased form. -/
def Compiled (c : SumCircuit n k) (p : Budget) : Prop :=
  let d := eraseRegisters c
  c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program ∧
  c.size = p.gates ∧ c.regCount = p.regs ∧ c.randCount = p.words ∧
  c.depth regCost = p.stages ∧
  (∀ t, IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) ∧
  d.WellFormed ∧ d.Complete ∧ d.size + p.regs = p.gates ∧ d.randCount = p.words ∧
  (d.toGadget (wordInterp k)).output = (c.toGadget (regInterp (wordInterp k))).output ∧
  ∀ t, IsPINI (d.toGadget (wordInterp k)) t

namespace Path

variable (F : Stage n k (Fin 1) (Fin 1)) (C : Stage n k (Fin 2) (Fin 1))

/-- Select one operand by wiring and apply the unary stage. -/
def branch (i : Fin 2) : Stage n k (Fin 2) (Fin 1) :=
  (Box.delay n k i 0).stage.seq F

/-- The two copies share the input interface and have disjoint tapes. -/
def inputs : Stage n k (Fin 2) (Fin 2) :=
  (branch F 0).fork (branch F 1) pairIdx rfl

/-- A complete compiled path with two identical input conversions. -/
def join : Stage n k (Fin 2) (Fin 1) := (inputs F).seq C

/-- The operands of the final stage come from two executions of F. -/
theorem operands (x : Data n k (Fin 2)) (r : Tape k (inputs F).r) (i : Fin 2) :
    ∃ u, (inputs F).run x r i = F.run (fun _ => x i) u 0 := by
  let t := splitTape (branch F 0).r (branch F 1).r r
  fin_cases i
  · exact ⟨(splitTape 0 F.r t.1).2,rfl⟩
  · exact ⟨(splitTape 0 F.r t.2).2,rfl⟩

/-- A parallel pair contributes one conversion depth to the whole program.
The result also holds for zero shares. -/
theorem compile :
    let a := F.circuit
    let b := C.circuit
    Compiled (join F C).circuit
      ⟨2*a.size+b.size,2*a.regCount+b.regCount,2*a.randCount+b.randCount,
        a.depth regCost+b.depth regCost⟩ := by
  let s := join F C
  have costs : s.circuit.size = 2*F.circuit.size+C.circuit.size ∧
      s.circuit.regCount = 2*F.circuit.regCount+C.circuit.regCount ∧
      s.circuit.randCount = 2*F.circuit.randCount+C.circuit.randCount ∧
      s.circuit.depth regCost = F.circuit.depth regCost+C.circuit.depth regCost := by
    obtain ⟨g,q,r,d⟩ := s.cost_exact
    obtain ⟨a,b,c,e⟩ := F.cost_exact
    obtain ⟨x,y,z,h⟩ := C.cost_exact
    rw [g,q,r,d,a,b,c,e,x,y,z,h]
    change (n*0+F.g)+(n*0+F.g)+C.g = _ ∧ (n*0+F.q)+(n*0+F.q)+C.q = _ ∧
      (0+F.r)+(0+F.r)+C.r = _ ∧ (if n = 0 then 0 else 0+F.d+C.d) = _
    simp only [Nat.mul_zero,Nat.zero_add,two_mul]
    split <;> simp
  obtain ⟨g,q,r,d⟩ := costs
  obtain ⟨a,b,u,v,w,z⟩ := erase_path s.circuit rfl s.valid s.secure
  exact ⟨s.valid.1,s.valid.2,rfl,g,q,r,d,s.secure,a,b,by rw [← q,← g]; exact u,
    v.trans r,w,z⟩

/-- One addition per share at the current register depth. -/
def add (n k : ℕ) : Stage n k (Fin 2) (Fin 1) :=
  localStage 1 0 0 (fun x j => x 0 j + x 1 j) (fun _ z _ _ _ _ hs p => by
    let u := Pipeline.binary .add hs (p 0) (p 1)
    exact u.give (u.result.cast (fun _ => rfl) (max_self z)))

variable (A : Stage n k (Fin 1) (Fin 1))

/-- Two B2A branches, local addition, then one A2B. -/
def word : SumCircuit n k := (join F ((add n k).seq A)).circuit

/-- The actual register depth equals the serial budget of both conversions. -/
theorem word_budget : Compiled (word F A) (registeredBudget F.circuit A.circuit) := by
  have h := compile F ((add n k).seq A)
  obtain ⟨g,r,w,d⟩ := ((add n k).seq A).cost_exact
  obtain ⟨i,j,u,v⟩ := A.cost_exact
  have hr : (addGadget n k).combinational.regCount = 0 := by
    simp [RegisterCircuit.regCount, MaskedCircuit.combinational]
  unfold word registeredBudget
  dsimp only at h
  rw [g,r,w,d] at h
  rw [addGadget_size,hr,show (addGadget n k).randCount = 0 from rfl,i,j,u,v]
  convert h using 1
  change Budget.mk _ _ _ _ = ⟨2*F.circuit.size+(n*1+A.g),2*F.circuit.regCount+(n*0+A.q),
    2*F.circuit.randCount+(0+A.r),F.circuit.depth regCost+(if n = 0 then 0 else 0+A.d)⟩
  simp [Nat.add_assoc]

private theorem run_word
    (hf : Implements (F.circuit.toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s))
    (ha : Implements (A.circuit.toGadget (regInterp (wordInterp k)))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s))
    (x : Data n k (Fin 2)) (b : Tape k (inputs F).r)
    (a : Tape k ((add n k).seq A).r) (i : Fin 1) :
    xorSum (((add n k).seq A).run ((inputs F).run x b) a i) = xorSum (x 0) + xorSum (x 1) := by
  let y := (inputs F).run x b
  have sum (j : Fin 2) : ∑ l, y j l = xorSum (x j) := by
    obtain ⟨u,h⟩ := operands F x b j
    have e := hf (fun _ => x j) u 0
    rw [F.output,← h] at e
    exact e
  have e := ha (fun _ j => y 0 j + y 1 j) (splitTape 0 A.r a).2 i
  rw [A.output] at e
  refine Eq.trans ?_ (e.trans ?_)
  · rfl
  change (∑ j, (y 0 j + y 1 j)) = xorSum (x 0) + xorSum (x 1)
  rw [Finset.sum_add_distrib,sum,sum]

private theorem join_implements
    (h : ∀ x b a i, xorSum (C.run ((inputs F).run x b) a i) = xorSum (x 0) + xorSum (x 1)) :
    Implements ((join F C).circuit.toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0 + s 1) := by
  intro x r i
  let t := splitTape (inputs F).r C.r r
  exact (congrArg xorSum ((join F C).output x r i)).trans (h x t.1 t.2 i)

/-- Correct conversion stages give a sum on each tape. -/
theorem word_implements
    (hf : Implements (F.circuit.toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s))
    (ha : Implements (A.circuit.toGadget (regInterp (wordInterp k)))
      (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s)) :
    Implements ((word F A).toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0 + s 1) := by
  unfold word
  exact join_implements F ((add n k).seq A) (run_word F A hf ha)

end Path

end Masking.PINIJoined
