/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.RandomSpace
public import Masking.Tools.FastCheck.Decide
public import Masking.Explore.PINILimits.Cells
import Mathlib.Tactic.FinCases
meta import Lean.Elab.Tactic

/-!
# A single random word for three shares of two bits

The high bit of each share takes the OR of its low bit and the next low bit,
masked by one bit of randomness. The XOR of the three OR terms is the carry
of the three low bits. The two bits of the random word and their XOR form
three pairwise independent masks whose XOR vanishes.
-/

@[expose] public section

namespace Masking.PINILimits

/-- Add a masked OR of two shifted shares to a share by XOR. -/
def cycleAdjust (x a b r : WireId) : BuildM (wordSignature 2) 4 WireId := do
  let u ← Word.xor a r
  let v ← Word.or u b
  let t ← Word.and r b
  let z ← Word.xor v t
  Word.xor x z

/-- Compute the three high-bit corrections in cyclic order. -/
def cycleBody : BuildM (wordSignature 2) 4 (List (List WireId)) := do
  let r ← freshRand (randId 1 3 0)
  let s ← Word.shl r 1
  let t ← Word.and r (← Word.const 2)
  let u ← Word.xor s t
  let a ← Word.shl 0 1
  let b ← Word.shl 1 1
  let c ← Word.shl 2 1
  let x ← cycleAdjust 0 b a s
  let y ← cycleAdjust 1 c b t
  let z ← cycleAdjust 2 a c u
  pure [[x,y,z]]

/-- A three-share conversion in either direction at width two. -/
def cycleTwo : MaskedCircuit (wordSignature 2) (Fin 1) (Fin 1) 3 3 :=
  MaskedCircuit.build 1 3 3 1 1 cycleBody

/-- The builder accepts the circuit. -/
theorem cycleTwo_buildOk : MaskedCircuit.buildOk 1 3 3 1 1 cycleBody = true := rfl

/-- All output positions name program wires. -/
theorem cycleTwo_wellFormed : cycleTwo.WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ cycleTwo_buildOk

/-- The gate count includes the generation of all three masks. -/
theorem cycleTwo_size : cycleTwo.size = 22 := rfl

/-- A single random word supplies both random bits. -/
theorem cycleTwo_randCount : cycleTwo.randCount = 1 := rfl

/-- The circuit converts three Boolean shares to arithmetic shares. -/
theorem cycleTwo_implements_b2a :
    Implements (cycleTwo.toGadget (wordInterp 2)) (xorEncoding 3 2) (addEncoding 3 (BitVec 2))
      (fun s => s) := by decide +kernel

/-- The same circuit converts three arithmetic shares to Boolean shares. -/
theorem cycleTwo_implements_a2b :
    Implements (cycleTwo.toGadget (wordInterp 2)) (addEncoding 3 (BitVec 2)) (xorEncoding 3 2)
      (fun s => s) := by decide +kernel

namespace Cycle

open Layers

private abbrev B := BitVec 2

private def tape : B ≃ (Fin 1 → B) where
  toFun r _ := r
  invFun r := r 0
  left_inv _ := rfl
  right_inv r := funext fun i => congrArg r (Subsingleton.elim 0 i)

private def pad (i : Fin 3) (r : B) : B :=
  ![r <<< 1, r &&& 2, (r <<< 1) ^^^ (r &&& 2)] i

private def mask (i : Fin 3) (r : B) : Bool := pad i r == 2

private def bit (b : Bool) : B := if b then 2 else 0

private theorem pad_eq : ∀ i r, pad i r = bit (mask i r) := by decide

private theorem indep : Independent mask := by
  have h : ∀ i j : Fin 3, i ≠ j → ∀ a b : Bool, ∃ q : B, ∀ r,
      mask i (r ^^^ q) = (mask i r ^^ a) ∧ mask j (r ^^^ q) = (mask j r ^^ b) := by
    decide +kernel
  intro i j hij a b
  obtain ⟨q,hq⟩ := h i j hij a b
  exact ⟨Function.Involutive.toPerm (fun r => r ^^^ q)
    (fun r => (show ∀ s t : B, s ^^^ t ^^^ t = s by decide) r q),hq⟩

private def gate (n : Fin 5) (x y r : B) : B :=
  let a := x <<< 1
  let u := (y <<< 1) ^^^ r
  let v := u ||| a
  let t := r &&& a
  ![u,v,t,v ^^^ t,x ^^^ (v ^^^ t)] n

private theorem check : ∀ n, Translates 0 bit (gate n) := by
  unfold Translates
  decide +kernel

private def obs (i : Fin 3) (j : Fin 5) (x : Fin 3 → B) (r : B) : B :=
  gate j (x i) (x (i+1)) (pad i r)

private theorem safe (i : Fin 3) (j : Fin 5) : Probe mask (obs i j) :=
  .inr ⟨i,cell_of_translates (check j) i pad pad_eq⟩

private abbrev G := cycleTwo.toGadget (wordInterp 2)

private abbrev Entry := {f : (Fin 3 → B) → B → B // Probe mask f}

private def initial (b : B → B) : Entry := ⟨_, raw mask b⟩

private def shifted (i : Fin 3) : Entry := ⟨_, localInput mask i (fun x : B => x <<< 1)⟩

private def block (i : Fin 3) : List Entry := List.ofFn fun j => ⟨obs i j,safe i j⟩

private def table : List Entry :=
  [initial (pad 0), initial (fun _ => 2), initial (pad 1), initial (pad 2),
    shifted 0, shifted 1, shifted 2] ++ block 0 ++ block 1 ++ block 2

-- Check the full symbolic table by reflexivity in the kernel.
private theorem table_eq :
    List.ofFn (fun i : Fin cycleTwo.size => value G tape (some (.gate i))) =
      table.map Subtype.val := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
    goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem wires : ∀ w, Probe mask (value G tape w) := by
  rintro (_ | (i | j))
  · exact raw mask (fun _ => 0)
  · change Fin 4 at i
    fin_cases i
    · exact localInput mask 0 id
    · exact localInput mask 1 id
    · exact localInput mask 2 id
    · exact raw mask id
  · have h : value G tape (some (.gate j)) ∈ table.map Subtype.val := by
      rw [← table_eq, List.mem_ofFn]
      exact ⟨j,rfl⟩
    obtain ⟨f,_,e⟩ := List.mem_map.mp h
    exact e ▸ f.property

private theorem output (i : Fin 3) : value G tape (G.out 0 i) = obs i 4 := by
  fin_cases i
  all_goals
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_,_,rhs) := (← goal.getType).eq? | throwError "Expected an equality."
      goal.assign (← Lean.Meta.mkEqRefl rhs)

private theorem secure : IsPINI G 2 := by
  have cert : Valid (Probe mask) (fun i => obs i 4) (V := B) :=
    valid_cells indep fun i => cell_of_translates (check 4) i pad pad_eq
  exact cert.isPINI G tape wires output

end Cycle

/-- The circuit satisfies PINI at order two, including probes of the full random word. -/
theorem cycleTwo_isPINI : IsPINI (cycleTwo.toGadget (wordInterp 2)) 2 := Cycle.secure

/-- The least random word count for a three-share 2-PINI B2A at width two is one. -/
theorem isLeast_randCount_isPINI_b2a_three_two :
    IsLeast {m : ℕ | ∃ c : MaskedCircuit (wordSignature 2) (Fin 1) (Fin 1) 3 3,
      c.WellFormed ∧ Implements (c.toGadget (wordInterp 2)) (xorEncoding 3 2)
        (addEncoding 3 (BitVec 2)) (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 2)) 2 ∧
        c.randCount = m} 1 := by
  refine ⟨⟨cycleTwo, cycleTwo_wellFormed, cycleTwo_implements_b2a, cycleTwo_isPINI, rfl⟩, ?_⟩
  rintro _ ⟨c,_,hc,h,rfl⟩
  exact one_le_randCount_of_isPINI_b2a (by decide) le_rfl (by decide) c hc h

/-- The least random word count for a three-share 2-PINI A2B at width two is one. -/
theorem isLeast_randCount_isPINI_a2b_three_two :
    IsLeast {m : ℕ | ∃ c : MaskedCircuit (wordSignature 2) (Fin 1) (Fin 1) 3 3,
      c.WellFormed ∧ Implements (c.toGadget (wordInterp 2)) (addEncoding 3 (BitVec 2))
        (xorEncoding 3 2) (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 2)) 2 ∧
        c.randCount = m} 1 := by
  refine ⟨⟨cycleTwo, cycleTwo_wellFormed, cycleTwo_implements_a2b, cycleTwo_isPINI, rfl⟩, ?_⟩
  rintro _ ⟨c,_,hc,h,rfl⟩
  exact one_le_randCount_of_isPINI_a2b (by decide) le_rfl (by decide) c hc h

end Masking.PINILimits
