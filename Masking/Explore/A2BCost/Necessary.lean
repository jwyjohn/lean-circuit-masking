/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCost.Induction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Gate classes that a first-order A2B must contain

This file proves two necessary conditions for an A2B circuit on `k`-bit words with `k ≥ 2`.
They hold for each word size and each number of random words.

* `Masking.xorNonlinearCount_pos_of_implements`: a **correct** A2B has a gate that is not
  affine over `GF(2)` (a gate `neg`, `and`, `or`, `add`, or `sub`). The proof uses correctness
  only.
* `Masking.addNonaffineCount_pos`: a **correct and first-order secure** A2B has a gate that is
  not affine over `ℤ / 2 ^ k` (a gate `shr`, `xor`, `and`, or `or`). The proof uses the security
  of the two output wires only. Without security the statement is false: a circuit with one
  `add` gate and the outputs `A + r` and the constant `0` is correct.

For `k = 1` both statements are false: the circuit without gates is a secure A2B
(`Masking.isSecureA2B_a2bWires`).

## The idea of the second proof

Suppose that each gate is affine over `ℤ / 2 ^ k`. Then each output share `u` is an affine
function of the input shares and the random words. Security of the probe on `u` gives a
direction `d` with secret `1` along which `u` does not change. Let `d_u` and `d_v` be such
directions for the two output shares `u` and `v`. Correctness at the points `0`, `d_u`, `d_v`,
and `d_u + d_v` gives `u (d_v) ⊕ v (d_u) = 1 ⊕ 1 = 0` and also `= 1 + 1 = 2`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k : ℕ}

/-- For `k ≥ 2` the word `1 + 1` is not zero. -/
theorem one_add_one_ne_zero_of_two_le (hk : 2 ≤ k) : (1 : BitVec k) + 1 ≠ 0 := by
  intro e
  have hp : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have e := congrArg BitVec.toNat e
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega),
    Nat.mod_eq_of_lt (show 2 < 2 ^ k by omega)] at e

/-! ### A gate that is not affine over `GF(2)` -/

/-- The complement commutes with an XOR of three words. -/
private theorem not_xor_xor (a b c : BitVec k) : ~~~(a ^^^ b ^^^ c) = ~~~a ^^^ ~~~b ^^^ ~~~c := by
  ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

private theorem const_xor_xor (v : BitVec k) : v = v ^^^ v ^^^ v := by
  simp

/-- A correct A2B on words of two or more bits has a gate that is not affine over `GF(2)`.
The proof uses correctness only. -/
theorem xorNonlinearCount_pos_of_implements (hk : 2 ≤ k) (c : A2BCircuit k)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s)) :
    0 < c.xorNonlinearCount := by
  rcases Nat.eq_zero_or_pos c.xorNonlinearCount with h0 | h0
  swap
  · exact h0
  exfalso
  change countOps c.program (fun op => !op.IsXorAffine) = 0 at h0
  let x₁ : Fin 1 → Fin 2 → BitVec k := fun _ => ![1, 0]
  let x₂ : Fin 1 → Fin 2 → BitVec k := fun _ => ![0, 1]
  let x₀ : Fin 1 → Fin 2 → BitVec k := fun _ => ![0, 0]
  let x₃ : Fin 1 → Fin 2 → BitVec k := fun _ => ![1, 1]
  let ρ : Fin c.randCount → BitVec k := fun _ => 0
  let z (x : Fin 1 → Fin 2 → BitVec k) := c.inputVec x ρ
  have hz (a : Fin c.inputCount) : z x₃ a = z x₁ a ^^^ z x₂ a ^^^ z x₀ a := by
    simp only [z, MaskedCircuit.inputVec]
    cases c.src a with
    | inl p =>
      obtain ⟨i, j⟩ := p
      fin_cases j <;> simp [x₀, x₁, x₂, x₃]
    | inr q => simp [ρ]
  -- Each wire keeps the relation between the four points.
  have hw := trace_induction' (wordInterp k) (fun op => op.IsXorAffine)
    (fun f => f (z x₃) = f (z x₁) ^^^ f (z x₂) ^^^ f (z x₀)) hz
    (by
      intro op hop args hargs
      cases op with
      | const v => exact const_xor_xor v
      | not =>
        change ~~~(args 0 (z x₃)) = ~~~(args 0 (z x₁)) ^^^ ~~~(args 0 (z x₂)) ^^^
          ~~~(args 0 (z x₀))
        rw [hargs 0, not_xor_xor]
      | shl s =>
        change args 0 (z x₃) <<< s = args 0 (z x₁) <<< s ^^^ args 0 (z x₂) <<< s ^^^
          args 0 (z x₀) <<< s
        rw [hargs 0, BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_xor_distrib]
      | shr s =>
        change args 0 (z x₃) >>> s = args 0 (z x₁) >>> s ^^^ args 0 (z x₂) >>> s ^^^
          args 0 (z x₀) >>> s
        rw [hargs 0, BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_xor_distrib]
      | xor =>
        change args 0 (z x₃) ^^^ args 1 (z x₃) = args 0 (z x₁) ^^^ args 1 (z x₁) ^^^
          (args 0 (z x₂) ^^^ args 1 (z x₂)) ^^^ (args 0 (z x₀) ^^^ args 1 (z x₀))
        rw [hargs 0, hargs 1]
        ac_rfl
      | neg | and | or | add | sub => simp [WordOp.IsXorAffine] at hop)
    c.program h0
  -- The output shares keep the relation.
  have hout (j : Fin 2) :
      (c.toGadget (wordInterp k)).wire (c.out 0 j) x₃ ρ =
        (c.toGadget (wordInterp k)).wire (c.out 0 j) x₁ ρ ^^^
        (c.toGadget (wordInterp k)).wire (c.out 0 j) x₂ ρ ^^^
        (c.toGadget (wordInterp k)).wire (c.out 0 j) x₀ ρ := by
    simp only [MaskedCircuit.toGadget_wire]
    cases c.out 0 j with
    | none => exact const_xor_xor _
    | some w => exact hw w
  have e₃ := A2BCircuit.out_xor_out hc x₃ ρ
  rw [hout 0, hout 1] at e₃
  have e₁ := A2BCircuit.out_xor_out hc x₁ ρ
  have e₂ := A2BCircuit.out_xor_out hc x₂ ρ
  have e₀ := A2BCircuit.out_xor_out hc x₀ ρ
  have key : ∀ a b c a' b' c' : BitVec k,
      a ^^^ b ^^^ c ^^^ (a' ^^^ b' ^^^ c') = (a ^^^ a') ^^^ (b ^^^ b') ^^^ (c ^^^ c') := by
    intro a b c a' b' c'
    ac_rfl
  rw [key, e₁, e₂, e₀] at e₃
  apply one_add_one_ne_zero_of_two_le hk
  simpa [x₀, x₁, x₂, x₃] using e₃.symm

/-! ### A gate that is not affine over `ℤ / 2 ^ k` -/

/-- The word operations that are affine over `ℤ / 2 ^ k` as functions.
This is `WordOp.IsAddAffine` together with the complement `not` (`~~~x = -1 - x`). -/
def WordOp.IsAddAffineFn {k : ℕ} : WordOp k → Bool
  | .const _ | .not | .neg | .shl _ | .add | .sub => true
  | .shr _ | .xor | .and | .or => false

/-- Each operation of `WordOp.IsAddAffine` is affine over `ℤ / 2 ^ k`. -/
theorem WordOp.isAddAffineFn_of_isAddAffine (op : WordOp k) (h : op.IsAddAffine = true) :
    op.IsAddAffineFn = true := by
  cases op <;> simp_all [WordOp.IsAddAffine, WordOp.IsAddAffineFn]

/-- If each gate is affine over `ℤ / 2 ^ k`, then each wire is an affine function of the
circuit inputs. -/
theorem trace_addAffine {n g : ℕ} (p : Program (wordSignature k) n g)
    (hp : countOps p (fun op => !op.IsAddAffineFn) = 0) (w : Wire n g)
    (z z' : Fin n → BitVec k) :
    p.trace (wordInterp k) (z + z') w =
      p.trace (wordInterp k) z w + p.trace (wordInterp k) z' w - p.trace (wordInterp k) 0 w := by
  revert z z'
  refine trace_induction' (wordInterp k) (fun op => op.IsAddAffineFn)
    (fun f => ∀ z z', f (z + z') = f z + f z' - f 0) ?_ ?_ p hp w
  · intro i z z'
    simp
  · intro op hop args hargs z z'
    cases op with
    | const v => simp [wordInterp]
    | not =>
      change ~~~(args 0 (z + z')) = ~~~(args 0 z) + ~~~(args 0 z') - ~~~(args 0 0)
      rw [hargs 0, not_eq_allOnes_sub, not_eq_allOnes_sub, not_eq_allOnes_sub,
        not_eq_allOnes_sub]
      abel
    | neg =>
      change -(args 0 (z + z')) = -(args 0 z) + -(args 0 z') - -(args 0 0)
      rw [hargs 0]
      abel
    | shl s =>
      change args 0 (z + z') <<< s = args 0 z <<< s + args 0 z' <<< s - args 0 0 <<< s
      rw [hargs 0]
      simp only [BitVec.shiftLeft_eq_mul_twoPow]
      ring
    | add =>
      change args 0 (z + z') + args 1 (z + z') =
        args 0 z + args 1 z + (args 0 z' + args 1 z') - (args 0 0 + args 1 0)
      rw [hargs 0, hargs 1]
      abel
    | sub =>
      change args 0 (z + z') - args 1 (z + z') =
        args 0 z - args 1 z + (args 0 z' - args 1 z') - (args 0 0 - args 1 0)
      rw [hargs 0, hargs 1]
      abel
    | shr _ | xor | and | or => simp [WordOp.IsAddAffineFn] at hop

/-- Equal distributions: each value of the first random variable is a value of the second. -/
theorem SameDist.exists_eq {R R' Ω : Type*} [Fintype R] [Fintype R'] [Nonempty R']
    [DecidableEq Ω] {f : R → Ω} {g : R' → Ω} (h : SameDist f g) (a : R) :
    ∃ b, g b = f a := by
  have hf : 0 < count f (f a) :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hc := h (f a)
  have hg : 0 < count g (f a) := by
    by_contra h0
    have h0 : count g (f a) = 0 := by omega
    rw [h0, Nat.zero_mul] at hc
    exact (Nat.mul_ne_zero hf.ne' Fintype.card_ne_zero) hc
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hg
  exact ⟨b, (Finset.mem_filter.mp hb).2⟩

section Secure

variable {c : A2BCircuit k}

/-- The value of output share `j` as a function of the input shares and the random words. -/
private abbrev outFn (c : A2BCircuit k) (j : Fin 2) (x : Fin 1 → Fin 2 → BitVec k)
    (ρ : Fin c.randCount → BitVec k) : BitVec k :=
  (c.toGadget (wordInterp k)).wire (c.out 0 j) x ρ

private theorem outFn_affine (hp : countOps c.program (fun op => !op.IsAddAffineFn) = 0)
    (j : Fin 2) (x x' : Fin 1 → Fin 2 → BitVec k) (ρ ρ' : Fin c.randCount → BitVec k) :
    outFn c j (x + x') (ρ + ρ') = outFn c j x ρ + outFn c j x' ρ' - outFn c j 0 0 := by
  simp only [outFn, MaskedCircuit.toGadget_wire]
  cases c.out 0 j with
  | none => simp
  | some w =>
    simp only [Option.elim_some, MaskedCircuit.inputVec_add, MaskedCircuit.inputVec_zero]
    exact trace_addAffine c.program hp w _ _

/-- Security of the probe on an output share gives a direction with secret `1` along which the
output share does not change. -/
private theorem exists_invariant_direction
    (hp : countOps c.program (fun op => !op.IsAddAffineFn) = 0)
    (hsec : IsProbingSecure (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1)
    (j : Fin 2) :
    ∃ (dx : Fin 1 → Fin 2 → BitVec k) (dρ : Fin c.randCount → BitVec k),
      dx 0 0 + dx 0 1 = 1 ∧ ∀ x ρ, outFn c j (x + dx) (ρ + dρ) = outFn c j x ρ := by
  let enc := addEncoding 2 (BitVec k)
  have hs := hsec {c.out 0 j} (by simp) (fun _ => 1) (fun _ => 0)
  have hsh (s : BitVec k) : enc.decode ![s, 0] = s := by
    simp [enc, addEncoding, Fin.sum_univ_two]
  let a₁ : ((i : Fin 1) → enc.Sharing ((fun _ => (1 : BitVec k)) i)) ×
      (Fin c.randCount → BitVec k) :=
    (fun _ => ⟨![1, 0], hsh 1⟩, 0)
  have : Nonempty (((i : Fin 1) → enc.Sharing ((fun _ => (0 : BitVec k)) i)) ×
      (Fin c.randCount → BitVec k)) := ⟨(fun _ => ⟨![0, 0], hsh 0⟩, 0)⟩
  obtain ⟨a₀, ha₀⟩ := hs.exists_eq a₁
  have hval := congrFun ha₀ ⟨c.out 0 j, Finset.mem_singleton_self _⟩
  simp only [Gadget.obs_apply] at hval
  let x₀ : Fin 1 → Fin 2 → BitVec k := fun i => (a₀.1 i).1
  let x₁ : Fin 1 → Fin 2 → BitVec k := fun i => (a₁.1 i).1
  have hx₀ : x₀ 0 0 + x₀ 0 1 = 0 := by
    have := (a₀.1 0).2
    simpa [enc, addEncoding, Fin.sum_univ_two] using this
  refine ⟨x₁ - x₀, a₁.2 - a₀.2, ?_, ?_⟩
  · simp only [Pi.sub_apply]
    have h1 : x₁ 0 0 + x₁ 0 1 = 1 := by simp [x₁, a₁]
    calc x₁ 0 0 - x₀ 0 0 + (x₁ 0 1 - x₀ 0 1) = (x₁ 0 0 + x₁ 0 1) - (x₀ 0 0 + x₀ 0 1) := by abel
      _ = 1 := by rw [h1, hx₀, sub_zero]
  · have hd : outFn c j (x₁ - x₀) (a₁.2 - a₀.2) = outFn c j 0 0 := by
      have e := outFn_affine hp j x₀ (x₁ - x₀) a₀.2 (a₁.2 - a₀.2)
      rw [add_sub_cancel, add_sub_cancel] at e
      change outFn c j x₀ a₀.2 = outFn c j x₁ a₁.2 at hval
      rw [← hval] at e
      have e' : outFn c j (x₁ - x₀) (a₁.2 - a₀.2) - outFn c j 0 0 = 0 := by
        rw [add_sub_assoc] at e
        exact (add_eq_left.mp e.symm)
      exact sub_eq_zero.mp e'
    intro x ρ
    rw [outFn_affine hp, hd, add_sub_cancel_right]

/-- A correct and first-order secure A2B on words of two or more bits has a gate that is not
affine over `ℤ / 2 ^ k`: a gate `shr`, `xor`, `and`, or `or`. -/
theorem addNonaffineCount_pos (hk : 2 ≤ k) (c : A2BCircuit k)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s))
    (hsec : IsProbingSecure (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) 1) :
    0 < c.countOps (fun op => !op.IsAddAffineFn) := by
  rcases Nat.eq_zero_or_pos (c.countOps (fun op => !op.IsAddAffineFn)) with hp | hp
  swap
  · exact hp
  exfalso
  change countOps c.program (fun op => !op.IsAddAffineFn) = 0 at hp
  obtain ⟨du, dρu, hsu, hu⟩ := exists_invariant_direction hp hsec 0
  obtain ⟨dv, dρv, hsv, hv⟩ := exists_invariant_direction hp hsec 1
  have corr := A2BCircuit.out_xor_out hc
  -- The point zero.
  have e₀ := corr 0 0
  simp only [Pi.zero_apply, add_zero] at e₀
  have e₀ : outFn c 0 0 0 = outFn c 1 0 0 := by
    have h := congrArg (· ^^^ outFn c 1 0 0) e₀
    simpa [BitVec.xor_assoc] using h
  -- The point `d_u`.
  have e₁ := corr du dρu
  have hu₀ := hu 0 0
  simp only [zero_add] at hu₀
  rw [hsu] at e₁
  change outFn c 0 du dρu ^^^ outFn c 1 du dρu = 1 at e₁
  rw [hu₀] at e₁
  -- The point `d_v`.
  have e₂ := corr dv dρv
  have hv₀ := hv 0 0
  simp only [zero_add] at hv₀
  rw [hsv] at e₂
  change outFn c 0 dv dρv ^^^ outFn c 1 dv dρv = 1 at e₂
  rw [hv₀] at e₂
  -- The point `d_v + d_u`.
  have e₃ := corr (dv + du) (dρv + dρu)
  change outFn c 0 (dv + du) (dρv + dρu) ^^^ outFn c 1 (dv + du) (dρv + dρu) = _ at e₃
  rw [hu dv dρv, add_comm dv du, add_comm dρv dρu, hv du dρu] at e₃
  simp only [Pi.add_apply] at e₃
  have hsum : du 0 0 + dv 0 0 + (du 0 1 + dv 0 1) = 1 + 1 := by
    calc du 0 0 + dv 0 0 + (du 0 1 + dv 0 1) = (du 0 0 + du 0 1) + (dv 0 0 + dv 0 1) := by abel
      _ = 1 + 1 := by rw [hsu, hsv]
  rw [hsum] at e₃
  -- Combine the three equations.
  rw [← e₀] at e₂
  have key : outFn c 0 dv dρv ^^^ outFn c 1 du dρu =
      (outFn c 0 dv dρv ^^^ outFn c 0 0 0) ^^^ (outFn c 0 0 0 ^^^ outFn c 1 du dρu) := by
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc (outFn c 0 0 0) (outFn c 0 0 0), BitVec.xor_self,
      BitVec.zero_xor]
  rw [key, e₂, e₁, BitVec.xor_self] at e₃
  exact one_add_one_ne_zero_of_two_le hk e₃.symm

end Secure

end Masking
