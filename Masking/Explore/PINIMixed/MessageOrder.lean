/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.JointThree

/-!
# A necessary condition on two simultaneous messages

At input zero each message map acts as the identity on the common tape.
Each decoder receives its own share and the opposite message. The two
compositions must differ at every tape for certain pairs of inputs.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Table.Three
variable {k : ℕ} {T : Type} (A B : BitVec k → T → T)
  (L R : BitVec k → T → BitVec k) (ha : ∀ r, A 0 r = r) (hb : ∀ r, B 0 r = r)
include ha hb

/-- The B2A decoding identity forces a difference between the two orders. -/
theorem b2a_order (h : ∀ x y r, L x (B y r) + R y (A x r) = x ^^^ y)
    (x y : BitVec k) (r : T) (hne : x+y ≠ x ^^^ y) : A x (B y r) ≠ B y (A x r) := by
  intro he
  have l := h x 0 (B y r)
  have q := h 0 y (A x r)
  have z := h 0 0 (B y (A x r))
  rw [hb,he] at l
  rw [ha] at q
  rw [ha,hb] at z
  simp at l q z
  apply hne
  refine (congrArg₂ (· + ·) l q).symm.trans (Eq.trans ?_ (h x y r))
  rw [add_assoc,← add_assoc (R (0#k) _),add_comm (R (0#k) _),z]
  simp

/-- The same collision also prevents A2B with these local views. -/
theorem a2b_order (h : ∀ x y r, L x (B y r) ^^^ R y (A x r) = x + y)
    (x y : BitVec k) (r : T) (hne : x+y ≠ x ^^^ y) : A x (B y r) ≠ B y (A x r) := by
  intro he
  have l := h x 0 (B y r)
  have q := h 0 y (A x r)
  have z := h 0 0 (B y (A x r))
  rw [hb,he] at l
  rw [ha] at q
  rw [ha,hb] at z
  simp at l q z
  apply hne
  refine (h x y r).symm.trans (Eq.trans ?_ (congrArg₂ (· ^^^ ·) l q))
  rw [z,BitVec.xor_assoc,← BitVec.xor_assoc (R (0#k) _),BitVec.xor_self,BitVec.zero_xor]

omit ha hb in
/-- Extending the two senders literally to wider words rules out both
identities for every pair of local decoders. -/
theorem wider (hk : 4 ≤ k) (p q : BitVec k → BitVec k → BitVec k) :
    let a := fun x r : BitVec k => r - ((x &&& r) <<< 1)
    let b := fun y r : BitVec k => (r ^^^ (y &&& 1) ^^^ ((y <<< 2) &&& (r <<< 1))) + (y &&& 2)
    (¬ ∀ x y r, p x (b y r) + q y (a x r) = x ^^^ y) ∧
    (¬ ∀ x y r, p x (b y r) ^^^ q y (a x r) = x + y) := by
  intro a b
  have ha : ∀ r, a 0 r = r := by simp [a]
  have hb : ∀ r, b 0 r = r := by simp [b]
  have hpow : 16 ≤ 2^k := (show 16 = 2^4 by decide) ▸ Nat.pow_le_pow_right (by decide) hk
  have h : a 4 (b 4 0) = b 4 (a 4 0) := by
    have e : (4#k &&& 1#k) = 0#k ∧ (4#k &&& 2#k) = 0#k := by
      constructor <;> apply BitVec.eq_of_toNat_eq <;>
        simp only [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4 < 2^k by omega),
          Nat.mod_eq_of_lt (show 1 < 2^k by omega),Nat.mod_eq_of_lt (show 2 < 2^k by omega),
          Nat.zero_mod] <;> rfl
    simp [a,b,e.1,e.2]
  have hn : (4 : BitVec k) + 4 ≠ 4 ^^^ 4 := by
    intro e
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4 < 2^k by omega),
      Nat.mod_eq_of_lt (show 8 < 2^k by omega)] at this
  exact ⟨fun e => b2a_order a b p q ha hb e 4 4 0 hn h,
    fun e => a2b_order a b p q ha hb e 4 4 0 hn h⟩

end Masking.PINIMixed.Pipeline.Table.Three
