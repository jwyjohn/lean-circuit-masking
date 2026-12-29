/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.OverflowSum
public import Masking.Explore.PINILimits.OverflowTrace
import Masking.LowerBounds.Refresh.FixedProgram

/-!
# The four-bit random word minima

The cyclic circuits use all eight random bits. One four-bit random
word would give too few tapes by the full-order divisibility theorem.
-/

@[expose] public section

namespace Masking.PINILimits

namespace Overflow

private abbrev B := BitVec 4

private theorem correct (d : Bool) (x : Fin 1 → Fin 3 → B) (ρ : Fin 2 → B) :
    let y := ((cycleFour d).toGadget (wordInterp 4)).output x ρ 0
    (if d then y 0 ^^^ (y 1 ^^^ y 2) else y 0 + (y 1 + y 2)) =
      (if d then x 0 0 + (x 0 1 + x 0 2) else x 0 0 ^^^ (x 0 1 ^^^ x 0 2)) := by
  obtain ⟨r,rfl⟩ := physical.surjective ρ
  have out (i : Fin 3) : ((cycleFour d).toGadget (wordInterp 4)).output x (physical r) 0 i =
      result d i (x 0) r := by
    have e := congrFun (congrFun (output d i) (x 0)) r
    unfold Layers.value at e
    rw [show (fun _ : Fin 1 => x 0) = x from
      funext fun j => congrArg x (Subsingleton.elim 0 j)] at e
    exact e
  dsimp only
  rw [out,out,out]
  exact decode d (x 0) r

private theorem sum (x : Fin 3 → B) : ∑ i, x i = x 0 + (x 1 + x 2) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  rfl

end Overflow

/-- The four-bit circuit uses 205 word gates in each direction. -/
theorem cycleFour_size (d : Bool) : (cycleFour d).size = 205 := by
  cases d <;> decide +kernel

/-- Three arithmetic shares of width four convert to Boolean shares. -/
theorem cycleFour_implements_a2b :
    Implements ((cycleFour true).toGadget (wordInterp 4)) (addEncoding 3 (BitVec 4))
      (xorEncoding 3 4) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  simp only [xorEncoding, addEncoding, FixedProgram.xorSum_three, Overflow.sum]
  exact Overflow.correct true x r

/-- Three Boolean shares of width four convert to arithmetic shares. -/
theorem cycleFour_implements_b2a :
    Implements ((cycleFour false).toGadget (wordInterp 4)) (xorEncoding 3 4)
      (addEncoding 3 (BitVec 4)) (fun s => s) := by
  intro x r i
  rw [Subsingleton.elim i 0]
  simp only [xorEncoding, addEncoding, FixedProgram.xorSum_three, Overflow.sum]
  exact Overflow.correct false x r

/-- The exact A2B random word count at order two for three shares of width four. -/
theorem isLeast_randCount_isPINI_a2b_three_four :
    IsLeast {m : ℕ | ∃ c : MaskedCircuit (wordSignature 4) (Fin 1) (Fin 1) 3 3,
      c.WellFormed ∧ Implements (c.toGadget (wordInterp 4)) (addEncoding 3 (BitVec 4))
        (xorEncoding 3 4) (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 4)) 2 ∧
        c.randCount = m} 2 := by
  refine ⟨⟨cycleFour true,cycleFour_wellFormed _,cycleFour_implements_a2b,
    cycleFour_isPINI _,rfl⟩,?_⟩
  rintro _ ⟨c,_,hc,h,rfl⟩
  exact le_randCount_of_isPINI_a2b (n := 2) (by decide) c hc h

/-- The exact B2A random word count at order two for three shares of width four. -/
theorem isLeast_randCount_isPINI_b2a_three_four :
    IsLeast {m : ℕ | ∃ c : MaskedCircuit (wordSignature 4) (Fin 1) (Fin 1) 3 3,
      c.WellFormed ∧ Implements (c.toGadget (wordInterp 4)) (xorEncoding 3 4)
        (addEncoding 3 (BitVec 4)) (fun s => s) ∧ IsPINI (c.toGadget (wordInterp 4)) 2 ∧
        c.randCount = m} 2 := by
  refine ⟨⟨cycleFour false,cycleFour_wellFormed _,cycleFour_implements_b2a,
    cycleFour_isPINI _,rfl⟩,?_⟩
  rintro _ ⟨c,_,hc,h,rfl⟩
  exact le_randCount_of_isPINI_b2a (n := 2) (by decide) c hc h

end Masking.PINILimits
