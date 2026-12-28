/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Wire

/-!
# Bit identities and security of the serial conversion

Use the secret and the second share as coordinates. A bit taken from a triangular
permutation at position `i` and a bit taken from another such permutation at
position `i+1` can be read from a single permutation. The proof of
`safe_adjacent` uses this construction to prove security of the result of
any word valued operation on these bits.
-/

@[expose] public section

namespace Masking.A2BCostAlt.Serial

variable {k : ℕ}

/-- An observation as a function of the secret and second share. -/
abbrev Obs (k : ℕ) := BitVec k → BitVec k → BitVec k

/-- Equal distributions for all secrets with a uniform second share. -/
def Safe (f : Obs k) : Prop := ∀ x y, SameDist (f x) (f y)

/-- Deterministic processing preserves the distribution property. -/
theorem Safe.map {f : Obs k} (h : Safe f) (g : BitVec k → BitVec k) :
    Safe (fun x r => g (f x r)) := fun x y => (h x y).comp g

/-- A triangular permutation at each secret is secure. -/
theorem safe_tri {f : Obs k} (h : ∀ x, Triangular (f x)) : Safe f :=
  fun x y => (isUniform_of_bijective (h x).bijective).sameDist
    (isUniform_of_bijective (h y).bijective)

/-- Bit `i` in the least significant position of a word. -/
def bit (i : ℕ) (w : BitVec k) := (BitVec.ofBool (w.getLsbD i)).setWidth k

/-- A shift and an AND extract one bit. -/
theorem extract_eq (w : BitVec k) (i : ℕ) : (w >>> i) &&& 1 = bit i w := by
  refine (BitVec.and_one_eq_setWidth_ofBool_getLsbD (x := w >>> i)).trans ?_
  rw [BitVec.getLsbD_ushiftRight, Nat.add_zero]
  rfl

/-- Low bits of a word with zero extension. -/
def part (n : ℕ) (w : BitVec k) := (w.setWidth n).setWidth k

/-- The first bit starts the output word. -/
theorem part_one (w : BitVec k) : part 1 w = bit 0 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i <;> simp [part, bit]

/-- Append the next bit using a shift and an OR. -/
theorem part_succ (w : BitVec k) (i : ℕ) :
    part i w ||| (bit i w <<< i) = part (i+1) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [part, bit, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool]
  rcases lt_trichotomy j i with h | h | h
  · simp [h, h.trans (Nat.lt_succ_self i)]
  · subst j
    simp [hj, show 0 < k by omega]
  · simp [show ¬ j < i by omega, show ¬ j < i+1 by omega, show j-i ≠ 0 by omega]

/-- The two input bits have no incoming carry at position zero. -/
theorem first_bits (x r : BitVec k) :
    bit 0 (x-r) = bit 0 (x ^^^ r) ∧ bit 0 r = bit 0 (x ^^^ (x-r)) := by
  by_cases hk : 0 < k
  · simp [bit, getLsbD_sub_eq_borrow _ _ _ hk]
  · have : k = 0 := by omega
    subst k
    simp [bit]

/-- The current bit of the first Boolean output. -/
def left (i : ℕ) : Obs k := fun x r => bit i (x ^^^ r)

/-- The same secret bit masked by the first input share. -/
def right (i : ℕ) : Obs k := fun x r => bit i (x ^^^ (x-r))

/-- Difference of adjacent bits of the second share. -/
def delta (i : ℕ) (r : BitVec k) := bit i r ^^^ bit (i+1) r

private theorem right_step_sum (a r : BitVec k) (i : ℕ) (hi : i+1 < k) :
    (bit i ((a+r) ^^^ a) ||| delta i r) ^^^
      (bit i ((a+r) ^^^ a) &&& (bit i ((a+r) ^^^ r) ^^^ delta i r)) =
        bit (i+1) ((a+r) ^^^ a) := by
  simp only [delta, bit, BitVec.getLsbD_xor, getLsbD_add_eq_carry _ _ (i+1) hi,
    getLsbD_add_eq_carry a r i (by omega), carry_succ_eq_majority,
    ← BitVec.setWidth_xor, ← BitVec.setWidth_or, ← BitVec.setWidth_and,
    BitVec.ofBool_or_ofBool, BitVec.ofBool_and_ofBool, BitVec.ofBool_xor_ofBool]
  cases a.getLsbD i <;> cases r.getLsbD i <;> cases r.getLsbD (i+1) <;>
    cases a.getLsbD (i+1) <;> cases BitVec.carry i a r false <;> rfl

/-- Advance the carry using the two masked bits and the mask difference. -/
theorem right_step (x r : BitVec k) (i : ℕ) (hi : i+1 < k) :
    (right i x r ||| delta i r) ^^^ (right i x r &&& (left i x r ^^^ delta i r)) =
      right (i+1) x r := by
  simpa only [left, right, sub_add_cancel] using right_step_sum (x-r) r i hi

/-- The next secret bit masked by the previous bit of the second share. -/
theorem bridge (x r : BitVec k) (i : ℕ) :
    bit (i+1) (x-r) ^^^ bit i r ^^^ right (i+1) x r = bit i ((x >>> 1) ^^^ r) := by
  simp only [right, bit, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Nat.add_comm 1 i,
    ← BitVec.setWidth_xor, BitVec.ofBool_xor_ofBool]
  cases (x-r).getLsbD (i+1) <;> cases r.getLsbD i <;> cases x.getLsbD (i+1) <;> rfl

/-- Switch to the new bit of the second share. -/
theorem left_step (x r : BitVec k) (i : ℕ) :
    bit i ((x >>> 1) ^^^ r) ^^^ delta i r = left (i+1) x r := by
  simp only [left, delta, bit, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    Nat.add_comm 1 i, ← BitVec.setWidth_xor, BitVec.ofBool_xor_ofBool]
  cases r.getLsbD (i+1) <;> cases r.getLsbD i <;> cases x.getLsbD (i+1) <;> rfl

private def blend (i : ℕ) (a b : BitVec k) :=
  (a &&& BitVec.twoPow k i) ||| (b &&& ~~~(BitVec.twoPow k i))

private theorem blend_bit (a b : BitVec k) (i j : ℕ) (hj : j < k) :
    (blend i a b).getLsbD j = if i = j then a.getLsbD j else b.getLsbD j := by
  by_cases h : i = j
  · subst i
    simp [blend, hj]
  · simp [blend, h, Ne.symm h, hj]

/-- Any word valued operation on these two adjacent bits has a secure result. -/
theorem safe_adjacent {f g : Obs k} (hf : ∀ x, Triangular (f x))
    (hg : ∀ x, Triangular (g x)) (i : ℕ) (hi : i+1 < k)
    (op : BitVec k → BitVec k → BitVec k) :
    Safe (fun x r => op (bit i (f x r)) (bit (i+1) (g x r))) := by
  let p : Obs k := fun x r => blend i (f x r) (g x r)
  have hp : Safe p := by
    apply safe_tri
    intro x j hj u v h
    simp only [p, BitVec.getLsbD_xor, blend_bit _ _ _ _ hj]
    split
    · simpa only [BitVec.getLsbD_xor] using hf x j hj u v h
    · simpa only [BitVec.getLsbD_xor] using hg x j hj u v h
  have ha (x r : BitVec k) : bit i (p x r) = bit i (f x r) := by
    rw [bit, show (p x r).getLsbD i = _ from blend_bit _ _ i i (by omega), ite_eq_left rfl]
    rfl
  have hb (x r : BitVec k) : bit (i+1) (p x r) = bit (i+1) (g x r) := by
    rw [bit, show (p x r).getLsbD (i+1) = _ from blend_bit _ _ i (i+1) hi,
      ite_eq_right (by omega)]
    rfl
  simpa only [ha, hb] using hp.map (fun w => op (bit i w) (bit (i+1) w))

private theorem rightTri (x : BitVec k) : Triangular (fun r => x ^^^ (x-r)) := by
  intro i hi u v h
  simp only [BitVec.xor_assoc, BitVec.getLsbD_xor, Bool.xor_right_inj]
  simpa only [BitVec.getLsbD_xor] using triangular_sub x i hi u v h

private theorem previous : Earlier (fun r : BitVec k => r <<< 1) := by
  intro i hi u v h
  cases i with
  | zero => simp
  | succ i => simp [h i (by omega)]

/-- The OR result has the same distribution at every secret. -/
theorem safe_or (i : ℕ) (hi : i+1 < k) : Safe (k := k) (fun x r => right i x r ||| delta i r) := by
  have h := safe_adjacent (f := fun x r => x ^^^ (x-r)) (g := fun _ r => r ^^^ (r <<< 1))
    rightTri (fun _ => triangular_id.xor previous) i hi (· ||| ·)
  have eq (r : BitVec k) : bit (i+1) (r ^^^ (r <<< 1)) = delta i r := by
    simp only [bit, delta, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, Nat.add_sub_cancel,
      ← BitVec.setWidth_xor, BitVec.ofBool_xor_ofBool]
    simp [hi, Bool.xor_comm]
  simpa only [eq, right] using h

/-- The AND gate uses the next bit of the second share to mask the current secret bit. -/
theorem pad_eq (x r : BitVec k) (i : ℕ) (hi : i+1 < k) :
    left i x r ^^^ delta i r = bit (i+1) ((x <<< 1) ^^^ r) := by
  simp only [left, bit, delta, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, Nat.add_sub_cancel,
    ← BitVec.setWidth_xor, BitVec.ofBool_xor_ofBool]
  simp [hi]

/-- Security of the nonlinear product in the update. -/
theorem safe_and (i : ℕ) (hi : i+1 < k) :
    Safe (k := k) (fun x r => right i x r &&& bit (i+1) ((x <<< 1) ^^^ r)) :=
  safe_adjacent (f := fun x r => x ^^^ (x-r)) (g := fun x r => (x <<< 1) ^^^ r)
    rightTri (fun x => triangular_pad (x <<< 1)) i hi (· &&& ·)

/-- Security of the right register. -/
theorem safe_right (i : ℕ) : Safe (right (k := k) i) :=
  (safe_tri (f := fun x r => x ^^^ (x-r)) rightTri).map (bit i)

/-- Security of the first input bit XOR the preceding second input bit. -/
theorem safe_aligned (i : ℕ) (hi : i+1 < k) :
    Safe (k := k) (fun x r => bit (i+1) (x-r) ^^^ bit i r) := by
  have eq (x r : BitVec k) :
      bit (i+1) ((x-r) ^^^ (r <<< 1)) = bit (i+1) (x-r) ^^^ bit i r := by
    simp only [bit, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, Nat.add_sub_cancel,
      ← BitVec.setWidth_xor, BitVec.ofBool_xor_ofBool]
    simp [hi]
  have h : Safe (fun x r : BitVec k => (x-r) ^^^ (r <<< 1)) :=
    safe_tri (fun x => (triangular_sub x).xor previous)
  simpa only [eq] using h.map (bit (i+1))

end Masking.A2BCostAlt.Serial
