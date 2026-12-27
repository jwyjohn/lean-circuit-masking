/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.Goubin

/-!
# Powers of the masked carry update

We represent the carry out of bit `i` at position `i`. The update has the form
`z ↦ h ⊕ (P ∧ (z << d))`. Composition doubles the distance `d`.
The input and output of the update use the same mask.
-/

@[expose] public section

namespace Masking.A2BCostAlt

variable {k : ℕ}

/-- The result of the four gates that combine a shifted word with two shares. -/
def mix (r p h t : BitVec k) : BitVec k :=
  h ^^^ (r &&& t) ^^^ (p &&& t)

/-- The masked propagate shares cancel in the result of the four gates. -/
theorem mix_eq (r P h t : BitVec k) :
    mix r (P ^^^ r) h t = h ^^^ (P &&& t) := by
  ext i hi
  simp only [mix, BitVec.getElem_and, BitVec.getElem_xor]
  cases r[i] <;> cases P[i] <;> cases h[i] <;> cases t[i] <;> rfl

/-- A carry update with constant term `h` and propagate word `P`. -/
def act (d : ℕ) (P h z : BitVec k) : BitVec k :=
  h ^^^ (P &&& (z <<< d))

/-- The propagate word for a block of length `2 ^ e`. -/
def propWord (a r : BitVec k) : ℕ → BitVec k
  | 0 => a ^^^ r
  | e + 1 => propWord a r e &&& (propWord a r e <<< (2 ^ e))

/-- The constant term of the masked update for a block of length `2 ^ e`. -/
def bias (a r γ : BitVec k) : ℕ → BitVec k
  | 0 => act 1 (a ^^^ r) (γ ^^^ (a &&& r)) γ
  | e + 1 => act (2 ^ e) (propWord a r e) (bias a r γ e) (bias a r γ e)

/-- The masked carry word before the shift into the next bit position. -/
def carryOut (a r γ : BitVec k) (n : ℕ) : BitVec k :=
  γ ^^^ ((goubinU a r n &&& (a ^^^ r)) ^^^ (a &&& r))

/-- The initial five gates compute a masked generate word. -/
theorem seed_eq (a r γ : BitVec k) :
    (γ ||| r) ^^^ (r &&& (a ^^^ (r ^^^ γ))) = carryOut a r γ 0 := by
  ext i hi
  simp [carryOut, goubinU]
  cases γ[i] <;> cases a[i] <;> cases r[i] <;> rfl

/-- The low bit of the shifted word is zero. Its other bits are masked carries. -/
theorem carryOut_shift (a r γ : BitVec k) (n : ℕ) :
    carryOut a r γ n <<< 1 = (γ <<< 1) ^^^ goubinU a r (n + 1) :=
  BitVec.shiftLeft_xor_distrib _ _ _

/-- The first update is one step of Goubin's recursion. -/
theorem act_one (a r γ : BitVec k) (n : ℕ) :
    act 1 (a ^^^ r) (bias a r γ 0) (carryOut a r γ n) = carryOut a r γ (n + 1) := by
  rw [act, carryOut_shift, bias, act, carryOut]
  generalize goubinU a r (n+1) = u
  generalize a ^^^ r = P
  generalize a &&& r = g
  generalize γ <<< 1 = t
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases P[i] <;> cases γ[i] <;> cases g[i] <;> cases t[i] <;> cases u[i] <;> rfl

/-- Composition of the update with itself squares its linear part. -/
theorem act_twice (d : ℕ) (P h z : BitVec k) :
    act (d + d) (P &&& (P <<< d)) (act d P h h) z = act d P h (act d P h z) := by
  simp only [act, BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_and_distrib,
    BitVec.shiftLeft_add]
  generalize h <<< d = u
  generalize P <<< d = Q
  generalize (z <<< d) <<< d = v
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases P[i] <;> cases Q[i] <;> cases h[i] <;> cases u[i] <;> cases v[i] <;> rfl

/-- Two applications compute the next propagate word with mask `γ`. -/
theorem act_prop (d : ℕ) (P γ : BitVec k) :
    act d P (act d P γ γ) (P ^^^ γ) = (P &&& (P <<< d)) ^^^ γ := by
  simp only [act, BitVec.shiftLeft_xor_distrib]
  generalize P <<< d = Q
  generalize γ <<< d = u
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases P[i] <;> cases Q[i] <;> cases γ[i] <;> cases u[i] <;> rfl

/-- An update after `e` squarings advances the carry recursion by `2 ^ e`. -/
theorem act_carryOut (a r γ : BitVec k) (e n : ℕ) :
    act (2 ^ e) (propWord a r e) (bias a r γ e) (carryOut a r γ n) =
      carryOut a r γ (n + 2 ^ e) := by
  induction e generalizing n with
  | zero => exact act_one a r γ n
  | succ e ih =>
    rw [propWord, bias, pow_succ, Nat.mul_two, act_twice, ih, ih, Nat.add_assoc]

/-- The output XOR cancels the shifted fresh mask. -/
theorem unmask (a r γ : BitVec k) (n : ℕ) :
    a ^^^ (γ <<< 1) ^^^ (carryOut a r γ n <<< 1) = a ^^^ goubinU a r (n + 1) := by
  rw [carryOut_shift, BitVec.xor_assoc, ← BitVec.xor_assoc (γ <<< 1)]
  simp

end Masking.A2BCostAlt
