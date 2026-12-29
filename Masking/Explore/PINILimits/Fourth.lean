/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Parity

/-!
# A restriction on a fourth bit after two carry layers

Take three arithmetic words x, y and z in the range from zero to three.
Share the corrections at positions one and two by independent XOR sharings.
The data at one index comprise its arithmetic word and its two corrections.
The Boolean word up to position two follows from the same data.
Three arbitrary tables on adjacent pairs of these data cannot share the
next carry by XOR. A binary linear relation between equations proves this.
-/

@[expose] public section

namespace Masking.PINILimits.Fourth

/-- A bit of a natural number as zero or one. -/
def bit (x i : ℕ) := (x >>> i) &&& 1

/-- The two bits of r and the unique third bit whose XOR with them is b. -/
def split (b r i : ℕ) :=
  if i < 2 then bit r i else b ^^^ bit r 0 ^^^ bit r 1

/-- Two bits of the local word and two bits of the local correction. -/
def view (x y z r s i : ℕ) :=
  let a := bit (x+y+z) 1 ^^^ bit x 1 ^^^ bit y 1 ^^^ bit z 1
  let b := bit (x+y+z) 2
  let u := if i = 0 then x else if i = 1 then y else z
  u + 4 * split a r i + 8 * split b s i

/-- The entry of table i on the views at i and its cyclic successor.
The three tables occupy disjoint blocks of 256 bits starting at index one. -/
def entry (x y z r s i : ℕ) :=
  1 + 256*i + 16 * view x y z r s i + view x y z r s ((i+1)%3)

/-- Each assignment of the two lower corrections must give the high bit of
the sum. Addition of one-bit words is XOR. -/
def Correct (F : ℕ → BitVec 1) : Prop :=
  ∀ x y z r s : Fin 4,
    let p := entry x y z r s
    F (p 0) + F (p 1) + F (p 2) = BitVec.ofNat 1 (bit (x+y+z : ℕ) 3)

private def row (x y z r s : Fin 4) :=
  let p := entry x y z r s
  2 ^ p 0 ^^^ 2 ^ p 1 ^^^ 2 ^ p 2 ^^^ bit (x+y+z : ℕ) 3

private def dot (F : ℕ → BitVec 1) (w : ℕ) :=
  ∑ i ∈ Finset.range 769, if w.testBit i then F i else 0

private theorem linear (F : ℕ → BitVec 1) (v w : ℕ) :
    dot F (v ^^^ w) = dot F v + dot F w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  have hh : ∀ u : BitVec 1, u + u = 0 := by decide
  cases v.testBit i <;> cases w.testBit i <;> simp [hh]

private theorem unit (F : ℕ → BitVec 1) {i : ℕ} (hi : i < 769) :
    dot F (2 ^ i) = F i := by
  simp only [dot, Nat.testBit_two_pow, decide_eq_true_eq]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · exact ite_eq_left rfl
  · exact fun j _ h => ite_eq_right (Ne.symm h)

private theorem bound : ∀ x y z r s : Fin 4,
    let p := entry x y z r s
    p 0 < 769 ∧ p 1 < 769 ∧ p 2 < 769 := by decide +kernel

private theorem satisfied {F : ℕ → BitVec 1} (hf : F 0 = 1) (h : Correct F)
    (x y z r s : Fin 4) : dot F (row x y z r s) = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := bound x y z r s
  unfold row
  dsimp only
  rw [linear, linear, linear, unit F h₀, unit F h₁, unit F h₂, h x y z r s]
  have small : ∀ x y z : Fin 4, bit (x+y+z : ℕ) 3 = 0 ∨ bit (x+y+z : ℕ) 3 = 1 := by decide
  rcases small x y z with he | he
  · rw [he]
    simp [dot]
  · have ho : dot F 1 = 1 := (unit F (i := 0) (by decide)).trans hf
    rw [he, ho]
    decide

private def certificate : ℕ :=
  137039291860921674129790546508203422657330875076225977499405555585289407854949765043666927135240365444491702805509241146006078799688860821635674787485736425146171943233855311887173111412262471223514573192487477356246065605869428506554435867569095195239331946417885201

private def selected (i : ℕ) :=
  if certificate.testBit i then
    row (Fin.ofNat 4 (i / 256)) (Fin.ofNat 4 (i / 64)) (Fin.ofNat 4 (i / 16))
      (Fin.ofNat 4 (i / 4)) (Fin.ofNat 4 i)
  else 0

private def combine : List ℕ → ℕ
  | [] => 0
  | i :: is => selected i ^^^ combine is

private theorem cancel {F : ℕ → BitVec 1} (hf : F 0 = 1) (h : Correct F)
    (l : List ℕ) : dot F (combine l) = 0 := by
  induction l with
  | nil => simp [combine, dot]
  | cons i l ih =>
    rw [combine, linear, ih, add_zero]
    unfold selected
    split
    · exact satisfied hf h _ _ _ _ _
    · simp [dot]

private def block (i : ℕ) := combine (List.range' (i * 256) 256)

private theorem check : block 0 ^^^ block 1 ^^^ block 2 ^^^ block 3 = 1 := by decide +kernel

/-- No choice of the three truth tables gives the required fourth bit. -/
theorem impossible (F : ℕ → BitVec 1) : ¬ Correct F := by
  intro h
  let G := Function.update F 0 1
  have hg : G 0 = 1 := Function.update_self _ _ _
  have hc : Correct G := by
    intro x y z r s
    have hp (i) : entry x y z r s i ≠ 0 := by unfold entry; omega
    simpa only [G, Function.update_of_ne (hp _)] using h x y z r s
  have he (i) : dot G (block i) = 0 := cancel hg hc _
  have e := congrArg (dot G) check
  have ho : dot G 1 = 1 := (unit G (i := 0) (by decide)).trans hg
  rw [linear, linear, linear, he, he, he, he, ho] at e
  exact absurd e (by decide)

end Masking.PINILimits.Fourth
