/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.ShareGates
import Masking.Explore.PINILimits.ParityFlow
import Masking.Explore.PINILimits.Gates

/-! Check the assumptions of the binary gate bounds. -/

namespace MaskingTest.Review.P1e

open Masking Masking.MixedPINI Masking.PINILimits

variable {n k : ℕ} {I O : Encoding (n+1) (BitVec k)}

/-- Varying a single share gives a permutation of the word space. -/
theorem surjective (hi : FixesShare I) : I.IsSurjective := by
  let x (a : BitVec k) := Function.update (0 : Fin (n+1) → BitVec k) 0 a
  have inj : Function.Injective (fun a => I.decode (x a)) := by
    intro a b e
    have h := hi 0 (x a) (x b) e (fun i h => by simp [x,h])
    simpa [x] using congrFun h 0
  intro s
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj s
  exact ⟨x a,ha⟩

/-- A missing output contradicts the simulation of the other positions. -/
theorem valid (c : UnaryCircuit n k) (hk : 1 ≤ k) (hi : FixesShare I)
    (hc : Implements (c.toGadget (wordInterp k)) I O id)
    (hp : IsPINI (c.toGadget (wordInterp k)) n) : c.WellFormed := by
  intro l j
  rw [Subsingleton.elim l 0]
  cases he : c.out 0 j with
  | some => rfl
  | none =>
    let S := Finset.univ.erase j
    let x := Function.update (0 : Fin (n+1) → BitVec k) j 1
    have agree (i) (h : i ≠ j) : x i = 0 := Function.update_of_ne h _ _
    obtain ⟨p,hp'⟩ := (simulatable_outputs_of_isPINI hp S (by simp [S])
      0 (fun _ => x) (fun _ i h => (agree i (Finset.ne_of_mem_erase h)).symm)).exists_equiv
    let G := c.toGadget (wordInterp k)
    have e : G.output (fun _ => x) (p 0) 0 = G.output 0 0 0 := by
      funext i
      by_cases h : i = j
      · simp [G,Gadget.output_apply,h,he]
      exact congrFun (hp' 0) (0,⟨i,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩)
    have eq : I.decode x = I.decode 0 :=
      (hc (fun _ => x) (p 0) 0).symm.trans ((congrArg O.decode e).trans (hc 0 0 0))
    have bad : (1 : BitVec k) = 0 := by
      simpa [x] using congrFun (hi j x 0 eq agree) j
    have h := Uses.par_one hk
    rw [bad,par_zero] at h
    contradiction

/-- The general SNI bound follows with both decoder hypotheses alone
in addition to positive width, correctness and SNI. -/
theorem strong (c : UnaryCircuit n k) (hk : 1 ≤ k) (hi : FixesShare I) (ho : FixesShare O)
    (hc : Implements (c.toGadget (wordInterp k)) I O id)
    (hs : IsSNI (c.toGadget (wordInterp k)) n) : 2*n ≤ c.countOps PortCount.binary :=
  PortCount.strong c hk (surjective hi) hi ho
    (valid c hk hi hc (hs.isPINI_each_order n)) hc hs

private def collapse (a : Bool) : UnaryCircuit 2 3 :=
  MaskedCircuit.build 1 3 3 1 0 do
    let pair := if a then @Word.add 3 3 else @Word.xor 3 3
    let u ← pair 0 1
    let v ← pair u 2
    let z ← Word.xor 0 0
    pure [[v,z,z]]

private def repeatWord : UnaryCircuit 1 2 :=
  MaskedCircuit.build 1 2 2 1 1 (pure [[2,2]])

private def repeatZero : UnaryCircuit 1 2 :=
  MaskedCircuit.build 1 2 2 1 0 do
    let z ← Word.const 0
    pure [[z,z]]

example : PortCount.live repeatZero = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i
  exact i.elim0

-- The order, correctness and width conditions have separate witnesses.
#guard [false,true].all fun a =>
  let c := collapse a
  let I := addEncoding 3 (BitVec 3)
  let O := xorEncoding 3 3
  c.size == 3 && (c.out 0 0).isSome && (c.out 0 1).isSome && (c.out 0 2).isSome &&
    fastIsPINI c 0 && !fastIsPINI c 2 &&
    (if a then decide (Implements (c.toGadget (wordInterp 3)) I O id)
    else decide (Implements (c.toGadget (wordInterp 3)) O I id))
#guard repeatWord.size == 0 && fastIsSNI repeatWord 1 && fastIsPINI repeatWord 1
#guard repeatZero.size == 1 && fastIsSNI repeatZero 1 && fastIsPINI repeatZero 1 &&
  (repeatZero.out 0 0).isSome && (repeatZero.out 0 1).isSome
#guard !(decide (Implements (repeatWord.toGadget (wordInterp 2))
  (addEncoding 2 (BitVec 2)) (xorEncoding 2 2) id))
#guard !(decide (Implements (repeatWord.toGadget (wordInterp 2))
  (xorEncoding 2 2) (addEncoding 2 (BitVec 2)) id))
#guard (a2bWires 1).size == 0 && fastIsPINI (a2bWires 1) 1 && fastIsSNI (a2bWires 0) 1

end MaskingTest.Review.P1e
