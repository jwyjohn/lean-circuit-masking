/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.PathInstances
public import Masking.Explore.PINIMixed.RobustCsaB2A

/-!
# Registered sums with an arbitrary positive number of operands

Each branch converts a distinct operand. The arithmetic gates see one
share index each. They add no register depth.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed PINIConv Pipeline

variable {n k m l : ℕ}

/-- One program with an arbitrary input count and one result. -/
abbrev ManyCircuit (n k l : ℕ) :=
  RegisterCircuit (regSignature (wordSignature k)) (Fin l) (Fin 1) n n

/-- The compiled certificate for l input sharings. -/
def CompiledMany (c : ManyCircuit n k l) (p : Budget) : Prop :=
  let d := eraseRegisters c
  c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program ∧
  c.size = p.gates ∧ c.regCount = p.regs ∧ c.randCount = p.words ∧
  c.depth regCost = p.stages ∧
  (∀ t, IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) ∧
  d.WellFormed ∧ d.Complete ∧ d.size + p.regs = p.gates ∧ d.randCount = p.words ∧
  (d.toGadget (wordInterp k)).output = (c.toGadget (regInterp (wordInterp k))).output ∧
  ∀ t, IsPINI (d.toGadget (wordInterp k)) t

/-- The earlier two-input contract is the specialization with two inputs. -/
theorem compiled_two (c : SumCircuit n k) (p : Budget) : CompiledMany c p ↔ Compiled c p := Iff.rfl

/-- A stage with one result has an exact certificate, including at zero shares. -/
theorem compiled_stage (F : Stage n k (Fin l) (Fin 1)) :
    CompiledMany F.circuit ⟨F.g,F.q,F.r,if n = 0 then 0 else F.d⟩ := by
  obtain ⟨g,q,r,d⟩ := F.cost_exact
  obtain ⟨a,b,u,v,w,z⟩ := erase_path F.circuit rfl F.valid F.secure
  exact ⟨F.valid.1,F.valid.2,rfl,g,q,r,d,F.secure,a,b,by rw [← q,← g]; exact u,
    v.trans r,w,z⟩

/-- A partial sum with a specification on the actual shares. -/
structure PartialSum (n k l : ℕ)
    (spec : Data n k (Fin l) → (Fin n → BitVec k) → Prop) (g q r d : ℕ) where
  /-- The emitted stage. -/
  stage : Stage n k (Fin l) (Fin 1)
  /-- Stable output shares on every tape. -/
  correct : ∀ x a, spec x (stage.run x a 0)
  /-- Total gate count. -/
  gates : stage.g = g
  /-- Register count. -/
  regs : stage.q = q
  /-- Random words. -/
  words : stage.r = r
  /-- Register depth at positive share counts. -/
  depth : stage.d = d

/-- Join two equal-depth parts by a local operation with no registers or tape. -/
def PartialSum.join {P Q R : Data n k (Fin l) → (Fin n → BitVec k) → Prop}
    {a b c d e f s u : ℕ} (L : PartialSum n k l P a b c d) (H : PartialSum n k l Q e f s d)
    (C : Stage n k (Fin 2) (Fin 1)) (hg : C.g = u) (hq : C.q = 0)
    (hr : C.r = 0) (hd : C.d = 0)
    (h : ∀ x y z t, P x y → Q x z → R x (C.run ![y,z] t 0)) :
    PartialSum n k l R (a+e+u) (b+f) (c+s) d := by
  let B := L.stage.fork H.stage pairIdx (L.depth.trans H.depth.symm)
  refine ⟨B.seq C,?_,congrArg₂ (· + ·) (congrArg₂ (· + ·) L.gates H.gates) hg,
    ?_,?_,?_⟩
  · intro x t
    let w := splitTape B.r C.r t
    let v := splitTape L.stage.r H.stage.r w.1
    have eq : B.run x w.1 = ![L.stage.run x v.1 0,H.stage.run x v.2 0] := by
      funext i
      fin_cases i <;> rfl
    change R x (C.run (B.run x w.1) w.2 0)
    rw [eq]
    exact h _ _ _ _ (L.correct x v.1) (H.correct x v.2)
  · change L.stage.q + H.stage.q + C.q = _
    rw [L.regs,H.regs,hq,Nat.add_zero]
  · change L.stage.r + H.stage.r + C.r = _
    rw [L.words,H.words,hr,Nat.add_zero]
  change L.stage.d + C.d = _
  rw [L.depth,hd,Nat.add_zero]

namespace Many

variable (F A : Stage n k (Fin 1) (Fin 1))

/-- A B2A stage on every input, with no sampling assumption. -/
def MaskSpec : Prop := Implements (F.circuit.toGadget (regInterp (wordInterp k)))
  (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s)

/-- An A2B stage at the end of the path. -/
def ReturnSpec : Prop := Implements (A.circuit.toGadget (regInterp (wordInterp k)))
  (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s)

/-- Apply one input conversion to a selected operand. -/
def leaf (hf : MaskSpec F) (i : Fin 1 → Fin l) :
    PartialSum n k l (fun x y => ∑ j, y j = ∑ j, xorSum (x (i j)))
      ((0+1)*F.g+0*n) ((0+1)*F.q) ((0+1)*F.r) F.d := by
    let D := (Box.delay n k (i 0) 0).stage
    refine ⟨D.seq F,?_,?_,?_,?_,?_⟩
    · intro x a
      rw [Fin.sum_univ_one]
      have h := hf (fun _ => x (i 0)) (splitTape D.r F.r a).2 0
      rw [F.output] at h
      exact h
    · change n*0+F.g = _
      simp
    · change n*0+F.q = _
      simp
    · change 0+F.r = _
      simp
    exact Nat.zero_add _

/-- Compile a list of selected operands. Every call has its own tape. -/
def collect (hf : MaskSpec F) (m : ℕ) (i : Fin (m+1) → Fin l) :
    PartialSum n k l (fun x y => ∑ j, y j = ∑ j, xorSum (x (i j)))
      ((m+1)*F.g+m*n) ((m+1)*F.q) ((m+1)*F.r) F.d := by
  induction m with
  | zero => exact leaf F hf i
  | succ m ih =>
    let L := leaf F hf (fun _ => i 0)
    let H := ih (fun j => i j.succ)
    have hg : (0+1)*F.g+0*n+((m+1)*F.g+m*n)+n = (m+1+1)*F.g+(m+1)*n := by ring
    have hu (x : ℕ) : (0+1)*x+(m+1)*x = (m+1+1)*x := by ring
    rw [← hg,← hu,← hu]
    refine L.join H (Path.add n k) (Nat.mul_one _) (Nat.mul_zero _) rfl rfl ?_
    intro x y z t hy hz
    change ∑ j, (y j + z j) = _
    rw [Finset.sum_add_distrib,hy,hz,Fin.sum_univ_one,
      Fin.sum_univ_succ (fun j => xorSum (x (i j)))]

/-- One B2A per operand, one share-wise addition per extra operand and one return. -/
def budget (B A : RegisteredConversion n k) (m : ℕ) : Budget :=
  ⟨(m+1)*B.size+m*n+A.size,(m+1)*B.regCount+A.regCount,
    (m+1)*B.randCount+A.randCount,B.depth regCost+A.depth regCost⟩

/-- The entire serial and parallel computation as one registered stage. -/
def sumStage (hf : MaskSpec F) (m : ℕ) : Stage n k (Fin (m+1)) (Fin 1) :=
  (collect F hf m id).stage.seq A

/-- The input stages run in parallel even when the number of operands grows. -/
theorem sum_cost (hf : MaskSpec F) (m : ℕ) :
    CompiledMany (sumStage F A hf m).circuit (budget F.circuit A.circuit m) := by
  let L := collect F hf m id
  have h := compiled_stage (L.stage.seq A)
  obtain ⟨g,q,r,d⟩ := F.cost_exact
  obtain ⟨a,b,c,e⟩ := A.cost_exact
  unfold budget sumStage
  rw [g,q,r,d,a,b,c,e]
  convert h using 1
  change Budget.mk _ _ _ _ = ⟨L.stage.g+A.g,L.stage.q+A.q,L.stage.r+A.r,
    if n = 0 then 0 else L.stage.d+A.d⟩
  rw [L.gates,L.regs,L.words,L.depth]
  split <;> simp

/-- The decoded output is the sum of all decoded inputs. -/
theorem sum_correct (hf : MaskSpec F) (ha : ReturnSpec A) (m : ℕ) :
    Implements ((sumStage F A hf m).circuit.toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (xorEncoding n k) (fun s _ => ∑ i, s i) := by
  intro x r i
  let L := collect F hf m id
  let t := splitTape L.stage.r A.r r
  have h := ha (L.stage.run x t.1) t.2 i
  rw [A.output,Subsingleton.elim i 0] at h
  rw [Subsingleton.elim i 0]
  exact (congrArg xorSum ((sumStage F A hf m).output x r 0)).trans
    (h.trans (L.correct x t.1))

end Many

end Masking.PINIJoined
