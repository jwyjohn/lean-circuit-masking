/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.StageOps
public import Masking.Gadgets.KoggeStone.Carry

/-!
# A balanced prefix adder with explicit registers

The first product and each prefix step add two register stages.
The propagate and generate updates run in parallel. The last step
only updates the generate word. Delay lines preserve the old generate
word at every step and the initial propagate word until the final XOR.
-/

@[expose] public section

namespace Masking.PINIMixed
namespace Pipeline.Prefix

open Box

/-- Gates per product. -/
def gates (n : ℕ) := n * (5 + 9 * (n - 1))

/-- Registers per product. -/
def regs (n : ℕ) := n * (3 + 4 * (n - 1))

variable (n k : ℕ)

/-- Product of the propagate word and a shifted operand. -/
def shifted (j : Fin 2) (i : ℕ) :
    Op n k 2 1 (fun x _ => x 0 &&& (x j <<< 2^i))
      (gates n + n) (regs n) (Product.pairs n) 2 := by
  let t := (pair (delay n k (0 : Fin 2) 0) (shift n k j (2^i))).seq (product n k)
  exact t.change (fun _ _ => rfl) (by unfold gates; ring) (by unfold regs; ring)
    (by omega) rfl

/-- Update the generate sharing and delay its unshifted copy. -/
def generate (i : ℕ) :
    Op n k 2 1 (fun x _ => x 1 ^^^ (x 0 &&& (x 1 <<< 2^i)))
      (gates n + 4*n) (regs n + 2*n) (Product.pairs n) 2 := by
  let t := (pair (delay n k (1 : Fin 2) 2) (shifted n k 1 i)).seq (Box.xor n k)
  exact t.change (fun _ _ => rfl) (by ring) (by ring) (by omega) rfl

/-- The initial propagate and generate words reach depth two together. -/
def initial :
    Op n k 2 2 (fun x => ![ksP (x 0) (x 1) 0,ksG (x 0) (x 1) 0])
      (gates n + 3*n) (regs n + 2*n) (Product.pairs n) 2 := by
  let t := pair ((Box.xor n k).seq (delay n k (0 : Fin 1) 2)) (product n k)
  exact t.change (fun _ _ => rfl) (by unfold gates; ring) (by unfold regs; ring)
    (by omega) rfl

/-- A complete prefix step updates both words in parallel. -/
def update (i : ℕ) :
    Op n k 2 2 (fun x => ![x 0 &&& (x 0 <<< 2^i), x 1 ^^^ (x 0 &&& (x 1 <<< 2^i))])
      (2*gates n + 5*n) (2*regs n + 2*n) (2*Product.pairs n) 2 :=
  (pair (shifted n k 0 i) (generate n k i)).change
    (fun _ _ => rfl) (by ring) (by ring) (by ring) rfl

/-- Prefix state starting with arbitrary propagate and generate words. -/
def state (x : Fin 2 → BitVec k) : ℕ → Fin 2 → BitVec k
  | 0 => x
  | i+1 =>
    let y := state x i
    ![y 0 &&& (y 0 <<< 2^i), y 1 ^^^ (y 0 &&& (y 1 <<< 2^i))]

/-- The prefix state agrees with both carry recursions. -/
theorem state_eq (x y : BitVec k) (m : ℕ) :
    state k ![ksP x y 0,ksG x y 0] m = ![ksP x y m,ksG x y m] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [state, ih]; rfl

/-- Run all steps except the last on an input pair. -/
def loop (m : ℕ) :
    Op n k 2 2 (fun x => state k x m) (m*(2*gates n + 5*n))
      (m*(2*regs n + 2*n)) (m*(2*Product.pairs n)) (2*m) := by
  induction m with
  | zero =>
    exact (Box.select n k (0 : Fin 2) 1).change (by intro _ i; fin_cases i <;> rfl)
      (by ring) (by ring) (by ring) rfl
  | succ m ih =>
    exact (ih.seq (update n k m)).change (fun _ _ => rfl)
      (by ring) (by ring) (by ring) (by ring)

/-- The final carry word has no use for another propagate product. -/
def finish (m : ℕ) :
    Op n k 2 1 (fun x _ => x 0 ^^^ (state k x (m+1) 1 <<< 1))
      (m*(2*gates n + 5*n) + gates n + 6*n + n*(2+2*m))
      (m*(2*regs n + 2*n) + regs n + 2*n + n*(2+2*m))
      (m*(2*Product.pairs n) + Product.pairs n) (2*m+2) := by
  let t := (((loop n k m).seq (generate n k m)).seq (shift n k (0 : Fin 1) 1))
  let y := pair (delay n k (0 : Fin 2) (2*m+2)) t
  exact (y.seq (Box.xor n k)).change (fun _ _ => rfl)
    (by ring) (by ring) (by ring) rfl

/-- Gates for the entire addition. -/
def addGates := 2 * ksRounds k * gates n + (7 * ksRounds k + 4) * n

/-- Register operations for the entire addition. -/
def addRegs := 2 * ksRounds k * regs n + (4 * ksRounds k + 2) * n

/-- Random words for the entire addition. -/
def addWords := 2 * ksRounds k * Product.pairs n

/-- Number of stages from the inputs to each output. -/
def addDepth := 2 * ksRounds k + 2

/-- Compose the initial products, the prefix steps and the final carry. -/
@[irreducible] def adder : Op n k 2 1 (fun x _ => x 0 + x 1)
    (addGates n k) (addRegs n k) (addWords n k) (addDepth k) := by
  let m := ksRounds k - 1
  have hm : ksRounds k = m+1 := by have := one_le_ksRounds k; omega
  refine ((initial n k).seq (finish n k m)).change ?_ ?_ ?_ ?_ ?_
  · intro x i
    change ksP (dec x 0) (dec x 1) 0 ^^^
      (state k ![ksP (dec x 0) (dec x 1) 0,ksG (dec x 0) (dec x 1) 0] (m+1) 1 <<< 1) = _
    rw [state_eq, ← hm]
    exact (add_eq_xor_ksG _ _ _ (le_two_pow_ksRounds k)).symm
  · rw [addGates, hm]; ring
  · rw [addRegs, hm]; ring
  · rw [addWords, hm]; ring
  · rw [addDepth, hm]; ring

end Pipeline.Prefix

open Pipeline.Prefix

/-- Addition on Boolean sharings as one register circuit. -/
abbrev robustKsAdd (n k : ℕ) :
    RegisterCircuit (regSignature (wordSignature k)) (Fin 2) (Fin 1) n n :=
  (adder n k).stage.circuit

/-- Complete sources and actual output wires. -/
theorem robustKsAdd_valid (n k : ℕ) :
    (robustKsAdd n k).WellFormed ∧ (robustKsAdd n k).Complete :=
  (adder n k).stage.valid

/-- For every tape, the output decodes to the sum modulo the word modulus. -/
theorem robustKsAdd_implements (n k : ℕ) :
    Implements ((robustKsAdd n k).toGadget (regInterp (wordInterp k)))
      (xorEncoding n k) (xorEncoding n k) (fun s _ => s 0 + s 1) := by
  intro x r i
  exact (congrArg xorSum ((adder n k).stage.output x r i)).trans ((adder n k).correct x r i)

/-- Robust PINI at every order for the actual register program. -/
theorem robustKsAdd_isRobustPINI (n k t : ℕ) :
    IsRobustPINI ((robustKsAdd n k).toGadget (regInterp (wordInterp k)))
      (robustKsAdd n k).glitchExt t :=
  (adder n k).stage.secure t

/-- Privacy for any set of fewer probes than shares. -/
theorem robustKsAdd_isRobustProbingSecure (n k : ℕ) :
    IsRobustProbingSecure ((robustKsAdd (n+1) k).toGadget (regInterp (wordInterp k)))
      (robustKsAdd (n+1) k).glitchExt (xorEncoding (n+1) k) n :=
  (robustKsAdd_isRobustPINI (n+1) k n).isRobustProbingSecure (xorEncoding_isPrivate n k)

/-- Exact counts with two products per prefix round in total. -/
theorem robustKsAdd_cost (n k : ℕ) :
    (robustKsAdd n k).size = addGates n k ∧
    (robustKsAdd n k).regCount = addRegs n k ∧
    (robustKsAdd n k).randCount = addWords n k ∧
    (robustKsAdd n k).depth regCost = if n = 0 then 0 else addDepth k :=
  (adder n k).cost (by decide) (by intro h; simp [h,addGates,gates])

/-- The depth bound is independent of the number of shares. -/
theorem robustKsAdd_depth_le (n k : ℕ) (hk : 2 ≤ k) :
    (robustKsAdd n k).depth regCost ≤ 4 * Nat.clog 2 k := by
  rw [(robustKsAdd_cost n k).2.2.2, addDepth, ksRounds]
  have h := Nat.clog_mono_right 2 (Nat.sub_le k 1)
  have h' := Nat.le_pow_clog (b := 2) (by decide) k
  have hpos : 0 < Nat.clog 2 k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, pow_zero] at h'
    omega
  split <;> omega

end Masking.PINIMixed
