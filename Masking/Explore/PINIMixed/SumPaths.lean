/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.SumComparison
public import Masking.Explore.PINIJoined.CompiledPaths

/-!
# Compiling a path through arithmetic sharings

Use one unary stage per operand in parallel and local arithmetic
additions at their common depth. One last stage converts the total
to a Boolean sharing. Identity input stages accept arithmetic shares.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline PINIJoined
variable {n k m : ℕ}

/-- The registered path with m+1 parallel input stages and one output stage. -/
def totalBudget (B A : RegisteredConversion n k) (m : ℕ) : Budget :=
  ⟨(m+1)*B.size + m*n + A.size,(m+1)*B.regCount + A.regCount,
    (m+1)*B.randCount + A.randCount,B.depth regCost + A.depth regCost⟩

/-- For two operands the path has exactly the existing budget. -/
theorem totalBudget_one (B A : RegisteredConversion n k) :
    totalBudget B A 1 = registeredBudget B A := by
  have hr : (addGadget n k).combinational.regCount = 0 := by
    simp [RegisterCircuit.regCount, MaskedCircuit.combinational]
  simp [totalBudget,registeredBudget,addGadget_size,hr,
    show (addGadget n k).randCount = 0 from rfl]

/-- The full contract of a registered sum with a Boolean output. -/
def TotalSpec (c : RegisteredTotal n k m) (E : Encoding n (BitVec k)) (p : Budget) : Prop :=
  let G := c.toGadget (regInterp (wordInterp k))
  c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program ∧
    Implements G E (xorEncoding n k) (fun s _ => ∑ i, s i) ∧
    (∀ t, IsRobustPINI G c.glitchExt t) ∧
    c.size = p.gates ∧ c.regCount = p.regs ∧ c.randCount = p.words ∧ c.depth regCost = p.stages

namespace Pipeline.TotalPath
variable {p l : ℕ} (F : Stage n k (Fin 1) (Fin 1)) (E : Encoding n (BitVec k))

/-- The running total after p+1 input stages, with arithmetic output. -/
structure Part (idx : Fin (p+1) → Fin l) where
  /-- A program with all original operands available. -/
  stage : Stage n k (Fin l) (Fin 1)
  /-- The output shares sum to the selected decoded inputs. -/
  correct : ∀ x r, ∑ j, stage.run x r 0 j = ∑ i, E.decode (x (idx i))
  /-- All conversion gates and p additions per share. -/
  size : stage.g = (p+1)*F.g + p*n
  /-- All registers come from input stages. -/
  regs : stage.q = (p+1)*F.q
  /-- Each copy receives its own random words. -/
  words : stage.r = (p+1)*F.r
  /-- The local additions preserve register depth. -/
  depth : stage.d = F.d

variable (hf : Implements (F.circuit.toGadget (regInterp (wordInterp k)))
  E (addEncoding n (BitVec k)) (fun s => s))

include hf in
/-- One copy returns an arithmetic sharing of its selected operand. -/
theorem one_correct (x : Data n k (Fin l)) (i : Fin l) (r : Tape k F.r) :
    ∑ j, F.run (fun _ => x i) r 0 j = E.decode (x i) := by
  have e := hf (fun _ => x i) r 0
  rw [F.output] at e
  exact e

/-- Compile parallel copies of the unary stage and sum their outputs locally. -/
def fold (hf : Implements (F.circuit.toGadget (regInterp (wordInterp k)))
    E (addEncoding n (BitVec k)) (fun s => s))
    (p : ℕ) (idx : Fin (p+1) → Fin l) : Part F E idx := by
  induction p with
  | zero =>
    let B := (Box.delay n k (idx 0) 0).stage.seq F
    refine ⟨B,?_,?_,?_,?_,?_⟩
    · intro x r
      rw [Fin.sum_univ_one]
      exact one_correct F E hf x (idx 0) (splitTape 0 F.r r).2
    · change n*0+F.g = _
      simp
    · change n*0+F.q = _
      simp
    · change 0+F.r = _
      simp
    · exact Nat.zero_add _
  | succ p ih =>
    let L := (Box.delay n k (idx 0) 0).stage.seq F
    let R := ih (idx ∘ Fin.succ)
    let P := L.fork R.stage pairIdx ((Nat.zero_add _).trans R.depth.symm)
    let S := P.seq (Path.add n k)
    refine ⟨S,?_,?_,?_,?_,?_⟩
    · intro x r
      let u := (splitTape P.r 0 r).1
      let t := splitTape L.r R.stage.r u
      change ∑ j, (L.run x t.1 0 j + R.stage.run x t.2 0 j) = _
      rw [Finset.sum_add_distrib,Fin.sum_univ_succ (fun i => E.decode (x (idx i))),R.correct]
      exact congrArg₂ (· + ·) (one_correct F E hf x (idx 0) (splitTape 0 F.r t.1).2) rfl
    · change n*0+F.g+R.stage.g+n*1 = _
      rw [R.size]
      ring
    · change n*0+F.q+R.stage.q+n*0 = _
      rw [R.regs]
      ring
    · change 0+F.r+R.stage.r+0 = _
      rw [R.words]
      ring
    · change 0+F.d+0 = _
      simp

variable (A : Stage n k (Fin 1) (Fin 1))

/-- One program for the complete sequence. -/
def compile (hf : Implements (F.circuit.toGadget (regInterp (wordInterp k)))
    E (addEncoding n (BitVec k)) (fun s => s)) (m : ℕ) : RegisteredTotal n k m :=
  ((fold F E hf m id).stage.seq A).indexedCircuit

/-- The path budget counts every emitted gate and gives the actual depth. -/
theorem spec (ha : Implements (A.circuit.toGadget (regInterp (wordInterp k)))
    (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s)) (m : ℕ) :
    TotalSpec (compile F E A hf m) E (totalBudget F.circuit A.circuit m) := by
  let B := fold F E hf m id
  let S := B.stage.seq A
  rw [compile,Stage.indexedCircuit_eq]
  refine ⟨S.valid.1,S.valid.2,rfl,?_,S.secure,?_⟩
  · intro x r i
    let z := splitTape B.stage.r A.r r
    have e := ha (B.stage.run x z.1) z.2 i
    rw [A.output,Subsingleton.elim i 0] at e
    rw [Subsingleton.elim i 0]
    exact (congrArg xorSum (S.output x r 0)).trans (e.trans (B.correct x z.1))
  · obtain ⟨g,q,w,d⟩ := S.cost_exact
    obtain ⟨a,b,c,e⟩ := F.cost_exact
    obtain ⟨i,j,u,v⟩ := A.cost_exact
    change S.circuit.size = _ ∧ S.circuit.regCount = _ ∧ S.circuit.randCount = _ ∧
      S.circuit.depth regCost = _
    simp only [totalBudget,g,q,w,d,a,b,c,e,i,j,u,v]
    change B.stage.g+A.g = _ ∧ B.stage.q+A.q = _ ∧ B.stage.r+A.r = _ ∧
      (if n = 0 then 0 else B.stage.d+A.d) = _
    rw [B.size,B.regs,B.words,B.depth]
    split <;> simp

end Pipeline.TotalPath
end Masking.PINIMixed
