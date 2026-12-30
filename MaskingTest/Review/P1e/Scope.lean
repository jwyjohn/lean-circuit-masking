/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.ArithmeticClass
import Masking.Explore.PINILimits.OneCount
import Masking.Explore.PINILimits.GateRatios
import Masking.Explore.PINILimits.TailCounts
import MaskingTest.Review.P1d.Binary

/-! Compare the actual conversion programs with the restricted classes. -/

namespace MaskingTest.Review.P1e

open Masking Masking.PINILimits Masking.PINIConv Masking.PINIJoined Masking.A2BCostAlt

open BooleanProgram in
private theorem loop {k : ℕ} (m w t : ℕ) :
    Keeps (goubinA2BLoopM (k := k) 0 1 w m t) := by
  induction m generalizing t with
  | zero => exact ret _
  | succ m ih =>
    rw [goubinA2BLoopM]
    dsimp only [Word.and, Word.xor, Word.shl]
    repeat' first
      | with_reducible refine Keeps.bind ?_ (fun _ => ?_)
      | (with_reducible apply gate); rfl
    apply ih

open BooleanProgram in
/-- The shifted carry loop uses only shifts and bitwise gates. -/
theorem seed_rows {k : ℕ} (hk : 2 ≤ k) : RowClass (shiftSeed k) := by
  apply rowClass_of_zero hk (shiftSeed_implements k)
  apply build
  unfold shiftSeedBody seedPrefix
  dsimp only [Word.and, Word.xor, Word.shl]
  repeat' first
    | with_reducible refine Keeps.bind ?_ (fun _ => ?_)
    | with_reducible apply rand
    | with_reducible apply ret
    | with_reducible apply loop
    | (with_reducible apply gate); rfl

private theorem xor_rows {N : ℕ} (B : ℕ)
    (x : BitVec 3 → BitVec 3 → Fin N → BitVec 3) (s : Word.State 3 N) (a b : WireId) :
    RowBudget B x (Word.xor a b s).2.program ↔ RowBudget B x s.program := by
  generalize e : Word.xor a b s = y
  unfold Word.xor emitL at e
  split at e
  · unfold emit at e
    split at e
    · subst y
      rw [RowBudget]
      exact and_iff_left_of_imp fun _ h => (Bool.false_ne_true h).elim
    · subst y; rfl
  · subst y; rfl

private def budget (B : ℕ) (s : Word.State 3 3) :=
  ∃ r : BitVec 3 → Fin 1 → BitVec 3, RowBudget B
    (fun a b => thirteen.inputVec (fun _ => ![a,b]) (r b)) s.program

private theorem extend_rows (B : ℕ) (u : Word.State 3 3) (a b : WireId) :
    budget B (Word.xor a b u).2 ↔ budget B u :=
  exists_congr fun _ => xor_rows B _ u a b

private theorem program_rows (B : ℕ) (p : BuildM (wordSignature 3) 3 (List (List WireId))) :
    HasRowBudget (MaskedCircuit.build 1 2 2 1 1 p) B ↔ budget B p.run'.2 := by
  have e (x : Fin 1 → Fin 2 → BitVec 3) (r : Fin 1 → BitVec 3) :
      (MaskedCircuit.build 1 2 2 1 1 p).inputVec x r = thirteen.inputVec x r := by
    funext i
    change Fin 3 at i
    fin_cases i <;> rfl
  exact exists_congr fun r => iff_of_eq (congrArg (fun x => RowBudget B x p.run'.2.program)
    (funext fun a => funext fun b => e (fun _ => ![a,b]) (r b)))

/-- The two extra XOR gates preserve the exact question budget. -/
theorem strong_rows (B : ℕ) : HasRowBudget strongThree B ↔ 2 ≤ B := by
  let s := thirteenBody.run'.2
  have eq : strongThreeBody.run'.2 = (Word.xor 15 2 (Word.xor 12 2 s).2).2 := rfl
  rw [← thirteen_budget_iff, strongThree, thirteen, program_rows, program_rows, eq,
    extend_rows, extend_rows]

example : LowMasks P1d.binaryA2B ∧ IsPINIA2B P1d.binaryA2B :=
  ⟨P1d.binary_witness.1.low (by decide) P1d.binary_witness.2.1.1,
    P1d.binary_witness.2.1⟩

private def biased : UnaryCircuit 1 2 :=
  MaskedCircuit.build 1 2 2 1 1 do
    let r ← freshRand 2
    let y ← Word.and r (← Word.shr r 1)
    let x ← Word.xor (← Word.add 0 1) y
    pure [[x,y]]

-- A single word and reachability alone allow unequal counts.
private def freq (i : BitVec 2) := count
  (fun r => (biased.toGadget (wordInterp 2)).output 0 r 0 1) i

example : freq 0 = 3 ∧ freq 1 = 1 ∧ freq 2 = 0 := by decide
#guard decide (Implements (biased.toGadget (wordInterp 2))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) id)
#guard !fastIsPINI biased 1
#guard TailCounts.table (biased.toGadget (wordInterp 2)) (fun _ => false) == 3

private def sumOnly : UnaryCircuit 2 3 :=
  MaskedCircuit.build 1 3 3 1 1 do
    let _ ← freshRand 3
    let u ← Word.add (← Word.add 0 1) 2
    let z ← Word.xor 0 0
    pure [[u,z,z]]

#guard decide (Implements (sumOnly.toGadget (wordInterp 3))
  (addEncoding 3 (BitVec 3)) (xorEncoding 3 3) id)
#guard !fastIsPINI sumOnly 2 && sumOnly.randCount == 1
#guard TailCounts.multiplicity (sumOnly.toGadget (wordInterp 3)) 0 0 == 8
#guard Function.Injective (fun a b : BitVec 2 => (a+b).msb)

-- Check the low models on real circuits.
private def bitMasks : UnaryCircuit 1 1 :=
  MaskedCircuit.build 1 2 2 1 1 do
    let r ← freshRand 2
    let u ← Word.xor 0 r
    let v ← Word.xor 1 r
    pure [[u,v]]

example : XorMasks bitMasks ∧ bitMasks.size = 2 :=
  ⟨⟨⟨rfl,rfl⟩,⟨0,by decide⟩,⟨1,by decide⟩,by decide,
    fun _ _ _ => rfl,fun _ _ _ => rfl⟩,rfl⟩

#guard fastIsPINI bitMasks 1 && fastIsSNI bitMasks 1
#guard decide (Implements (bitMasks.toGadget (wordInterp 1))
  (addEncoding 2 (BitVec 1)) (xorEncoding 2 1) id)
#guard decide (Implements (bitMasks.toGadget (wordInterp 1))
  (xorEncoding 2 1) (addEncoding 2 (BitVec 1)) id)
#guard (goubinSNI 3).countOps outsideBinary == 0 && (goubinSNI 3).randCount == 2
#guard [thirteen,strongThree,shiftSeed 3,evenB2A 3].all fun c =>
  0 < c.countOps outsideLow
#guard fastIsPINI strongThree 1
#guard [0,1].all fun k =>
  let c := shiftSeed k
  c.size == 11 && c.randCount == 1 && fastIsPINI c 1 && fastIsSNI c 1 &&
    decide (Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) id)

private def ends (m k : ℕ) :=
  (a2bUpper m k, strongA2BUpper m k, b2aUpper m k)

#guard ([1,2,3,4,5,8,16,32].map fun k =>
  (ends 2 k,(shiftSeed k).size,Reuse.gates k + 2)) ==
  [((17,17,10),11,11), ((28,29,10),11,11), ((28,30,10),16,20), ((52,53,10),21,25),
   ((52,54,10),26,30), ((76,78,10),41,43), ((100,102,10),81,63), ((124,126,10),161,80)]
#guard ([(1,2),(3,2),(3,3),(3,4),(3,8),(4,32),(8,32)].map fun (m,k) => ends m k) ==
  [(0,0,0),(91,97,36),(91,97,36),(172,178,36),(253,259,36),(775,787,90),(3723,3779,1830)]

end MaskingTest.Review.P1e
