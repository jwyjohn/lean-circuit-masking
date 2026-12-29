/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisteredB2A
public import Masking.Explore.RandomFreeB2A.WordValues

/-!
# A coupling for each bit of the one-word B2A

Let `a = x XOR r`. In position `i` the first branch is a borrow
that uses only bits below `i` of `a` and `r`. The second branch is
bit `i` of `a` XOR another borrow. Replace just that bit of `a` by
the second branch bit. This change permutes the tape for fixed inputs.
The changed word and `x` determine both branch bits.
-/

@[expose] public section

namespace Masking.PINIMixed.Registered.BitB2A

open RandomFreeB2A

variable {k : ℕ}

/-- The input to the first register. -/
def masked : Val k 1 := fun u => u.x ^^^ u.ρ 0

/-- The branch that uses only the first input share and the tape. -/
def first : Val k 1 := fun u => (u.x - u.ρ 0) ^^^ masked u

/-- The branch that reads the registered mask and the second share. -/
def second : Val k 1 := fun u => goubinPhi (masked u) u.y

/-- The second output share. -/
def mask : Val k 1 := fun u => u.y ^^^ u.ρ 0

/-- The first output share. -/
def result : Val k 1 := fun u => (u.x ^^^ u.y) - mask u

/-- The first branch is the word of borrow bits. -/
theorem first_eq (u : Run k 1) : first u = borrowWord (masked u) (u.ρ 0) := by
  have h : masked u ^^^ u.ρ 0 = u.x := by simp [masked, BitVec.xor_assoc]
  rw [first, borrowWord, goubinPhi, h, BitVec.xor_comm]

/-- The branch words recombine to the desired arithmetic share. -/
theorem combine (u : Run k 1) : second u ^^^ first u = result u := by
  have h := goubinB2AFn_eq (masked u) (mask u) (u.ρ 0)
  have h₁ : u.ρ 0 ^^^ mask u = u.y := by
    simp [mask, BitVec.xor_comm u.y, ← BitVec.xor_assoc]
  have h₂ : masked u ^^^ u.ρ 0 = u.x := by simp [masked, BitVec.xor_assoc]
  have h₃ : masked u ^^^ mask u = u.x ^^^ u.y := by rw [masked, BitVec.xor_assoc, h₁]
  rw [goubinB2AFn, h₁, h₃] at h
  unfold goubinPhi at h
  rw [h₂] at h
  exact h

/-- The second branch only observes the registered mask and share one. -/
def middle : Scope k 1 := fun u v => u.y = v.y ∧ masked u = masked v

/-- A translation of the tape preserves the second branch cone. -/
theorem safeMiddle : Safe (middle : Scope k 1) := by
  refine ⟨1, fun x y x' y' h => ?_⟩
  obtain ⟨e,he⟩ := matchMask (r := 1) (fun x _ => x) 1 x y x' y' h
  exact ⟨e, fun ρ => ⟨(he ρ).1, (he ρ).2.1⟩⟩

/-- Keep one bit, at its original position. -/
def bit (i : ℕ) (z : BitVec k) := z &&& BitVec.twoPow k i

private theorem bit_eq {z z' : BitVec k} {i : ℕ} (h : z.getLsbD i = z'.getLsbD i) :
    bit i z = bit i z' := by rw [bit, bit, BitVec.and_twoPow, BitVec.and_twoPow, h]

/-- A probe sees a pair of single-bit register outputs. -/
def pair (i : ℕ) : Scope k 1 := fun u v =>
  bit i (second u) = bit i (second v) ∧ bit i (first u) = bit i (first v)

private def replace (i : ℕ) (a y : BitVec k) : BitVec k :=
  a ^^^ bit i (borrowWord a y)

private theorem replace_injective (i : ℕ) (y : BitVec k) :
    Function.Injective (fun a => replace i a y) := by
  apply injective_xor_causal
  intro a b j h
  rw [bit, bit, BitVec.getLsbD_and, BitVec.getLsbD_and,
    borrowWord_congr j h (AgreeBelow.refl j y)]

private theorem replace_below (i : ℕ) (a y : BitVec k) : AgreeBelow i a (replace i a y) := by
  intro j hj
  simp [replace, bit, BitVec.getLsbD_twoPow, (Nat.ne_of_lt hj).symm]

private theorem replace_at (i : ℕ) (a y : BitVec k) :
    (replace i a y).getLsbD i = (goubinPhi a y).getLsbD i := by
  by_cases hi : i < k
  · rw [goubinPhi_eq_xor_borrowWord]
    simp [replace, bit, hi]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

private theorem pair_of_replace {u v : Run k 1} (i : ℕ) (hx : u.x = v.x)
    (h : replace i (masked u) u.y = replace i (masked v) v.y) : pair i u v := by
  have ha : AgreeBelow i (masked u) (masked v) := by
    intro j hj
    rw [replace_below i (masked u) u.y j hj, h, ← replace_below i (masked v) v.y j hj]
  have hr : AgreeBelow i (u.ρ 0) (v.ρ 0) := by
    intro j hj
    have e := ha j hj
    simpa only [masked, BitVec.getLsbD_xor, hx, Bool.xor_right_inj] using e
  constructor
  · apply bit_eq
    rw [second, second, ← replace_at, ← replace_at, h]
  · rw [first_eq, first_eq]
    exact bit_eq (borrowWord_congr i ha hr)

/-- For every width and position, a fixed first input share suffices
for the joint observation of the two isolated branch bits. -/
theorem matchPair (i : ℕ) : Matches (pair i : Scope k 1) 0 := by
  let F (u : Run k 1) (_ : Fin 1) := replace i (masked u) u.y
  have hm : Matches (fun u v => F u = F v) 0 := by
    apply matchTuple
    intro x y a b h
    have he : x ^^^ a 0 = x ^^^ b 0 := replace_injective i y (congrFun h 0)
    funext j
    rw [Subsingleton.elim j 0]
    exact (BitVec.xor_right_inj _).mp he
  intro x y x' y' hx
  obtain ⟨e,he⟩ := hm x y x' y' hx
  exact ⟨e, fun ρ => pair_of_replace i (show x = x' from hx) (congrFun (he ρ) 0)⟩

/-- A single tape permutation couples every output bit at once. -/
theorem matchResult : Matches (same (result : Val k 1)) 0 := by
  let F (u : Run k 1) (_ : Fin 1) := result u
  have hm : Matches (fun u v => F u = F v) 0 := by
    apply matchTuple
    intro x y a b h
    funext j
    rw [Subsingleton.elim j 0]
    simpa [F, result, mask, BitVec.xor_right_inj] using congrFun h 0
  intro x y x' y' hx
  obtain ⟨e,he⟩ := hm x y x' y' hx
  exact ⟨e, fun ρ => congrFun (he ρ) 0⟩

/-- The XOR after isolating a position gives the same bit of the first output. -/
theorem combine_bit (i : ℕ) (u : Run k 1) :
    bit i (second u) ^^^ bit i (first u) = bit i (result u) := by
  rw [← combine]
  ext j hj
  simp only [bit, BitVec.getElem_xor, BitVec.getElem_and]
  cases (BitVec.twoPow k i)[j] <;> simp

/-- Assemble positions zero through `m` by XOR. -/
def parts (z : BitVec k) : ℕ → BitVec k
  | 0 => bit 0 z
  | m+1 => parts z m ^^^ bit (m+1) z

private theorem parts_bit (z : BitVec k) (m j : ℕ) (hj : j < k) :
    (parts z m)[j] = (z[j] && decide (j ≤ m)) := by
  induction m with
  | zero => simp [parts, bit, BitVec.getElem_twoPow]
  | succ m ih =>
    rw [parts, BitVec.getElem_xor, ih]
    by_cases h : j = m+1
    · simp [bit, BitVec.getElem_twoPow, h]
    · simp [bit, BitVec.getElem_twoPow, h, show j ≤ m+1 ↔ j ≤ m by omega]

/-- Assembly through the highest bit reproduces the word, also at width zero. -/
theorem parts_all (z : BitVec k) : parts z (k - 1) = z := by
  ext j hj
  simp [parts_bit z _ j hj, show j ≤ k - 1 by omega]

end Masking.PINIMixed.Registered.BitB2A
