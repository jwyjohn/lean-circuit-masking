/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.ThreeBits

/-!
# Parallel evaluation of three-bit samples

Each digit in base sixteen holds the three low bits of a wire on one input.
The spare bit separates carries and borrows. The first sixteen samples
test a necessary condition for a single probe at the zero input.
-/

@[expose] public section

namespace Masking.PINILimits.Lanes

/-- The two input shares and the random word, restricted to three bits. -/
abbrev Sample := BitVec 3 × BitVec 3 × BitVec 3

/-- Change one input from zero to one and keep all eight tape values. -/
def probes : List Sample :=
  (List.ofFn fun r : Fin 8 => ((1, 0, BitVec.ofFin r) : Sample)) ++
  (List.ofFn fun r : Fin 8 => ((0, 1, BitVec.ofFin r) : Sample))

/-- Additional inputs for testing the decoding equation. -/
def extra : List Sample :=
  [(0,0,1),(1,1,0),(1,1,1),(2,3,1),(1,3,2),(3,2,1),(2,1,3),(3,1,2),(1,2,3),
   (0,2,3),(2,0,3),(3,3,2),(2,2,1),(1,2,0),(2,1,0),(3,0,0),(0,3,0)]

/-- Each sample contributes one base-sixteen digit. -/
def pack (f : Sample → BitVec 3) : List Sample → ℕ
  | [] => 0
  | s :: l => 16 * pack f l + (f s).toNat

private def fill (v : ℕ) : List Sample → ℕ
  | [] => 0
  | _ :: l => 16 * fill v l + v

/-- Pack the samples of a function. -/
def code (f : Sample → BitVec 3) := pack f (probes ++ extra)

/-- Parallel addition modulo eight. -/
def add (x y : ℕ) := (x + y) &&& 0x777777777777777777777777777777777

/-- Parallel subtraction modulo eight. -/
def sub (x y : ℕ) :=
  (x + 0x888888888888888888888888888888888 - y) &&& 0x777777777777777777777777777777777

/-- Some sample among the first sixteen must return zero. -/
def possible (x : ℕ) :=
  (x + 0x7777777777777777) &&& 0x8888888888888888 != 0x8888888888888888

private theorem digit_and {x y : ℕ} (a b : ℕ) (hx : x < 16) (hy : y < 16) :
    (16 * a + x) &&& (16 * b + y) = 16 * (a &&& b) + (x &&& y) := by
  have h : x &&& y < 16 := lt_of_le_of_lt Nat.and_le_left hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add (i := 4) a hx,
    Nat.testBit_two_pow_mul_add (i := 4) b hy, Nat.testBit_two_pow_mul_add (i := 4) _ h]
  simp only [Nat.testBit_and]
  split <;> rfl

private theorem pack_xor (f g : Sample → BitVec 3) (l : List Sample) :
    pack (fun s => f s ^^^ g s) l = pack f l ^^^ pack g l := by
  induction l with
  | nil => simp [pack]
  | cons s l ih =>
    have small (x : BitVec 3) : x.toNat < 16 := lt_trans x.isLt (by decide)
    simp only [pack, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add (i := 4) _ (small _),
      Nat.testBit_two_pow_mul_add (i := 4) _ (small _),
      Nat.testBit_two_pow_mul_add (i := 4) _ (small _)]
    simp only [BitVec.toNat_xor, Nat.testBit_xor]
    split <;> rfl

private theorem pack_add (f g : Sample → BitVec 3) (l : List Sample) :
    pack (fun s => f s + g s) l = (pack f l + pack g l) &&& fill 7 l := by
  induction l with
  | nil => simp [pack, fill]
  | cons s l ih =>
    have hx := (f s).isLt
    have hy := (g s).isLt
    simp only [pack, fill, ih, BitVec.toNat_add]
    rw [show 16 * pack f l + (f s).toNat + (16 * pack g l + (g s).toNat) =
        16 * (pack f l + pack g l) + ((f s).toNat + (g s).toNat) by omega,
      digit_and _ _ (by omega) (by decide), Nat.and_two_pow_sub_one_eq_mod _ 3]

private theorem padded (g : Sample → BitVec 3) (l : List Sample) : pack g l ≤ fill 8 l := by
  induction l with
  | nil => exact le_rfl
  | cons s l ih =>
    have h := (g s).isLt
    rw [pack, fill]
    omega

private theorem pack_sub (f g : Sample → BitVec 3) (l : List Sample) :
    pack (fun s => f s - g s) l = (pack f l + fill 8 l - pack g l) &&& fill 7 l := by
  induction l with
  | nil => simp [pack, fill]
  | cons s l ih =>
    have hx := (f s).isLt
    have hy := (g s).isLt
    have h := padded g l
    simp only [pack, fill, ih, BitVec.toNat_sub]
    rw [show 16 * pack f l + (f s).toNat + (16 * fill 8 l + 8) -
        (16 * pack g l + (g s).toNat) =
        16 * (pack f l + fill 8 l - pack g l) + (8 - (g s).toNat + (f s).toNat) by omega,
      digit_and _ _ (by omega) (by decide), Nat.and_two_pow_sub_one_eq_mod _ 3]

/-- XOR commutes with packing. -/
theorem code_xor (f g : Sample → BitVec 3) :
    code (fun s => f s ^^^ g s) = code f ^^^ code g := pack_xor _ _ _

/-- The packed sum agrees with pointwise addition. -/
theorem code_add (f g : Sample → BitVec 3) :
    code (fun s => f s + g s) = add (code f) (code g) := pack_add _ _ _

/-- The packed difference agrees with pointwise subtraction. -/
theorem code_sub (f g : Sample → BitVec 3) :
    code (fun s => f s - g s) = sub (code f) (code g) := pack_sub _ _ _

private theorem no_zero (f : Sample → BitVec 3) (l : List Sample)
    (h : (pack f (l ++ extra) + fill 7 l) &&& fill 8 l = fill 8 l) :
    ∀ s ∈ l, f s ≠ 0 := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have hx := (f s).isLt
    rw [List.cons_append, pack, fill, fill,
      show 16 * pack f (l ++ extra) + (f s).toNat + (16 * fill 7 l + 7) =
        16 * (pack f (l ++ extra) + fill 7 l) + ((f s).toNat + 7) by omega,
      digit_and _ _ (by omega) (by decide)] at h
    have hle : ((f s).toNat + 7) &&& 8 ≤ 8 := Nat.and_le_right
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · intro e
      rw [e] at h
      change 16 * _ + 0 = 16 * _ + 8 at h
      omega
    · exact ih (by omega) t ht

/-- A tape matching the zero wire under either input change passes the test. -/
theorem possible_of_zero (f : Sample → BitVec 3)
    (h : ∃ r, f (1,0,r) = 0 ∨ f (0,1,r) = 0) : possible (code f) = true := by
  apply bne_iff_ne.mpr
  intro he
  obtain ⟨r, hr | hr⟩ := h
  · exact no_zero f probes he (1,0,r) (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨r.toFin, rfl⟩)) hr
  · exact no_zero f probes he (0,1,r) (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨r.toFin, rfl⟩)) hr

end Masking.PINILimits.Lanes
