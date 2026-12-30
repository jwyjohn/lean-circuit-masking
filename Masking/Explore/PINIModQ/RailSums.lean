/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RailProgram

/-!
# Two sums on the same tape

The second call subtracts the public constant from share zero. Share
one and the random word stay at their original ports. The two masks
are therefore identical on every tape.
-/

@[expose] public section

namespace Masking.PINIModQ.Rail
open BCZ PINIConv Cslib.Circuits

variable {k : ℕ}

/-- Sum before the conditional subtraction. -/
def total (x : Input k) := x 0 0 + x 0 1

/-- Difference on which the sign test runs. -/
def diff (q : ℕ) (x : Input k) := total x - BitVec.ofNat k q

/-- One word subtraction in the first input domain. -/
def offset (q : ℕ) (x : Input k) : Input k :=
  fun i => ![x i 0 - BitVec.ofNat k q,x i 1]

/-- The single-probe projection of the existing SNI proof. -/
theorem safe (k : ℕ) (w : Wire 3 (goubinA2BOneRand k).size) :
    Single fun x r => (goubinA2BOneRand k).program.trace (wordInterp k) (vec x r) w :=
  ((isSNI_one_iff_wire _).mp (goubinA2BOneRand_isSNI k)).1 (some w)

/-- A call with the original inputs. -/
def start (k : ℕ) : Code k :=
  ⟨(goubinA2BOneRand k).size,(goubinA2BOneRand k).program,safe k⟩

/-- Read an output of the original call. -/
def result (k : ℕ) (i : Fin 2) : Wire 3 (goubinA2BOneRand k).size :=
  ((goubinA2BOneRand k).out 0 i).get (MaskedCircuit.wellFormed_of_buildOk
    1 2 2 1 1 _ (goubinA2BOneRand_buildOk k) 0 i)

/-- The sum and its mask in the actual program trace. -/
theorem value (x : Input k) (r : Words 1 k) (i : Fin 2) :
    (goubinA2BOneRand k).program.trace (wordInterp k) (vec x r) (result k i) =
      ![flag total x r,mask x r] i := by
  have h := congrFun (goubinA2BOneRand_output k x r) i
  refine (trace_get (wordInterp k) (goubinA2BOneRand k) x r _ _).trans (h.trans ?_)
  fin_cases i
  · simp [flag,mask,total,BitVec.xor_assoc,BitVec.xor_comm (x 0 1)]
  rfl

/-- The first masked sum. -/
def sumPin (k : ℕ) : Pin (start k) (flag total) :=
  ⟨result k 0, fun x r => value x r 0⟩

/-- The high bit of this word supplies the last selector. -/
def maskPin (k : ℕ) : Pin (start k) (flag (fun _ => 0)) :=
  ⟨result k 1, fun x r => (value x r 1).trans (by simp [flag])⟩

/-- Generate the constant and subtract it at share zero. -/
def biasShare (k q : ℕ) : Step (start k) 2 (fun x _ => offset q x 0 0) := by
  let c := constant (start k) (BitVec.ofNat k q)
  let a : Pin c.next (fun x _ => x 0 0) := ⟨.input 0,fun _ _ => rfl⟩
  refine c.thenDo (gate c.next ⟨.sub,![a.w,c.out.w]⟩ ?_
    (post a (· - BitVec.ofNat k q)))
  intro x r
  exact congrArg₂ (· - ·) (a.val x r) (c.out.val x r)

variable {p : Code k} {q : ℕ}

/-- The second call uses the original share one and the original random input. -/
def ports (v : Pin p (fun x _ => offset q x 0 0)) (j : Fin 3) : Wire 3 p.n :=
  if j = 0 then v.w else .input j

/-- Each new wire sees the offset input and the same random word. -/
theorem mapped (v : Pin p (fun x _ => offset q x 0 0)) (x : Input k) (r : Words 1 k)
    (w : Wire 3 (goubinA2BOneRand k).size) :
    (appendProgram p.prog (ports v) (goubinA2BOneRand k).program).trace
      (wordInterp k) (vec x r) (appWire (ports v) w) =
    (goubinA2BOneRand k).program.trace (wordInterp k) (vec (offset q x) r) w := by
  refine (appendProgram_trace_new ..).trans ?_
  congr 1
  funext j
  fin_cases j
  · exact v.val x r
  · rfl
  · rfl

/-- Each old wire keeps its original value. -/
theorem keep_old (v : Pin p (fun x _ => offset q x 0 0)) (x : Input k)
    (r : Words 1 k) (w : Wire 3 p.n) :
    (appendProgram p.prog (ports v) (goubinA2BOneRand k).program).trace
      (wordInterp k) (vec x r) (oldWire (goubinA2BOneRand k).size w) =
    p.prog.trace (wordInterp k) (vec x r) w := appendProgram_trace_old ..

/-- Append the second call and retain a simulation of every probe. -/
def second (v : Pin p (fun x _ => offset q x 0 0)) :
    Step p (goubinA2BOneRand k).size (flag (diff q)) := by
  let g := (goubinA2BOneRand k).size
  let prog : Program (wordSignature k) 3 (p.n + g) :=
    appendProgram p.prog (ports v) (goubinA2BOneRand k).program
  have old (w : Wire 3 p.n) :
      Single fun x r => prog.trace (wordInterp k) (vec x r) (oldWire g w) := by
    simpa only [prog,g,keep_old] using p.safe w
  have new (w : Wire 3 g) :
      Single fun x r => prog.trace (wordInterp k) (vec x r) (appWire (ports v) w) := by
    obtain ⟨S,hS,h⟩ := safe k w
    refine ⟨S,hS,fun x y hxy => ?_⟩
    have a : AgreeOn S (offset q x) (offset q y) := by
      intro i j hj
      fin_cases j <;> simp [offset] <;> exact hxy i _ hj
    simpa only [prog,mapped] using h _ _ a
  let z : Code k := ⟨_,prog,by
    intro w
    cases w with
    | input j => exact old (.input j)
    | gate j =>
      cases j using Fin.addCases with
      | left i => exact old (.gate i)
      | right i => exact new (.gate i)⟩
  refine ⟨z,⟨appWire (ports v) (result k 0),fun x r => ?_⟩,fun u =>
    ⟨oldWire g u.w,fun x r => (keep_old v x r u.w).trans (u.val x r)⟩,rfl⟩
  refine (mapped v x r _).trans ((value (offset q x) r 0).trans ?_)
  simp [flag,offset,mask,diff,total,sub_add_eq_add_sub]

end Masking.PINIModQ.Rail
