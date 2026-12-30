/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Parity
public import Masking.Security.MixedPINI.OneRand

/-!
# A one-word mask for a conditional subtraction

Reserve the high bit of a common mask for the comparison. The other
bits hide the data. The choice of data can itself depend on the mask bit.
-/

@[expose] public section

namespace Masking.PINIModQ.Rail
open BCZ

variable {k : ℕ}

/-- Two arithmetic input shares. -/
abbrev Input (k : ℕ) := Fin 1 → Words 2 k

/-- The value of one wire over a one-word tape. -/
abbrev Value (k : ℕ) := Input k → Words 1 k → BitVec k

/-- A payload may depend on the high mask bit. -/
abbrev Data (k : ℕ) := Input k → Bool → BitVec k

/-- The distribution needs no input shares. -/
abbrev Free (v : Value k) := Simulatable v (fun _ => ∅)

/-- Clear the bit reserved for the comparison. -/
def cut (a : BitVec k) := a &&& ~~~(BitVec.twoPow k (k-1))

/-- Clearing the high bit respects XOR. -/
theorem cut_xor (x y : BitVec k) : cut (x ^^^ y) = cut x ^^^ cut y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [cut,BitVec.getLsbD_and,BitVec.getLsbD_xor]
  cases (~~~(BitVec.twoPow k (k-1))).getLsbD i <;> simp

/-- A residue below half the word space is unchanged. -/
theorem cut_eq {x : BitVec k} (h : x.msb = false) : cut x = x := by
  rw [BitVec.msb_eq_getLsbD_last] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases e : k-1 = i
  · subst i
    simp [cut,h]
  simp [cut,hi,Ne.symm e]

@[simp] private theorem msb_cut (x : BitVec k) : (cut x).msb = false := by
  by_cases hk : k = 0
  · simp [cut,hk]
  simp [cut,BitVec.msb_twoPow,show k-1 < k by omega]

/-- The full mask output by both one-word additions. -/
def mask (x : Input k) (r : Words 1 k) := r 0 ^^^ x 0 1

/-- A full masked word. Its high bit controls a multiplexer. -/
def flag (D : Input k → BitVec k) : Value k := fun x r => mask x r ^^^ D x

/-- A masked payload with its high bit cleared. -/
def hide (F : Data k) : Value k := fun x r => cut (mask x r ^^^ F x (mask x r).msb)

private def encode (D : Input k → BitVec k) (F : Data k) (x : Input k) (r : Words 1 k) :=
  mask x r ^^^ cut (F x (mask x r).msb ^^^ D x) ^^^ D x

private theorem encoded (D : Input k → BitVec k) (F : Data k) (x : Input k) (r : Words 1 k) :
    (encode D F x r).msb = (flag D x r).msb ∧ cut (encode D F x r) = hide F x r := by
  constructor
  · simp [encode,flag]
  unfold encode hide
  rw [cut_xor,cut_xor,cut_eq (msb_cut _),cut_xor,cut_xor]
  simp [BitVec.xor_assoc]

private noncomputable def perm (D : Input k → BitVec k) (F : Data k) (x : Input k) :
    Words 1 k ≃ BitVec k :=
  Equiv.ofBijective (encode D F x) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [Words]⟩
    intro a b h
    have m := congrArg BitVec.msb h
    simp [encode] at m
    unfold encode at h
    rw [m] at h
    have eq : a 0 = b 0 := by simpa [mask] using h
    funext i
    rw [Subsingleton.elim i 0,eq])

/-- The control bit and the masked payload jointly have an input-independent
law, even when the payload depends on the high mask bit. -/
theorem joint (D : Input k → BitVec k) (F : Data k) :
    Simulatable (fun x r => ((flag D x r).msb,hide F x r)) (fun _ => ∅) := by
  intro x y _
  let e := (perm D F x).trans (perm D F y).symm
  apply sameDist_of_equiv e
  intro r
  have he : encode D F y (e r) = encode D F x r := (perm D F y).apply_symm_apply _
  dsimp only
  rw [← (encoded D F y (e r)).1, ← (encoded D F y (e r)).2, he,
    (encoded D F x r).1, (encoded D F x r).2]

/-- The masked payload alone needs no input shares. -/
theorem hidden (F : Data k) : Free (hide F) :=
  (joint (fun _ => 0) F).comp Prod.snd

/-- Choose between two payloads under a masked control bit. -/
def pick (D : Input k → BitVec k) (A B : Data k) : Data k :=
  fun x p => if p ^^ (D x).msb then A x p else B x p

/-- Only one arm contributes. -/
theorem mux (D : Input k → BitVec k) (A B : Data k) (x : Input k) (r : Words 1 k) :
    (signMask (flag D x r) &&& hide A x r) ^^^
      ((~~~signMask (flag D x r)) &&& hide B x r) = hide (pick D A B) x r := by
  rw [signMask_eq]
  simp only [hide,pick,flag,BitVec.msb_xor]
  split <;> simp

/-- The two masked comparisons have opposite orientations. The high mask
bit selects the orientation that gives the unmasked comparison. -/
theorem pick_twice (D : Input k → BitVec k) (A B : Data k) :
    pick (fun _ => 0) (pick D B A) (pick D A B) =
      fun x p => if (D x).msb then A x p else B x p := by
  funext x p
  cases p <;> cases h : (D x).msb <;> simp [pick,h]

end Masking.PINIModQ.Rail
