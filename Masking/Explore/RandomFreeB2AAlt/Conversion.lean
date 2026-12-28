/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2AAlt.Reach

/-!
# Deterministic conversion at every width

Bit `i` of the first input selects the next borrow. The two alternatives are the
second input bit and the old borrow. On the branch that keeps the borrow, bit `i`
of the first output already equals that borrow. Mask both data bits with bit `i+1`
of the first input before the selection.
-/

@[expose] public section

namespace Masking
namespace RandomFreeB2AAlt

variable {k : ℕ}

private def flip (j : ℕ) (a : BitVec k) := a ^^^ BitVec.twoPow k j

private theorem flip_low (a : BitVec k) {i j : ℕ} (h : i < j) :
    (flip j a).getLsbD i = a.getLsbD i := by
  simp only [flip, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, h.ne', decide_false,
    Bool.and_false, Bool.xor_false]

private theorem flip_both (s a : BitVec k) (j : ℕ) :
    flip j a ^^^ s = flip j (a ^^^ s) := by
  unfold flip
  ac_rfl

private theorem flip_borrow (a b : BitVec k) {i j : ℕ} (hi : i ≤ j) :
    borrow (flip j a ^^^ flip j b) (flip j b) i = borrow (a ^^^ b) b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [borrow_xor_self_succ, borrow_xor_self_succ, flip_low a hi, flip_low b hi, ih (by omega)]

private theorem flip_output (a b : BitVec k) {i j : ℕ} (hi : i < j) (hj : j < k) :
    bit goubinPhi i (flip j a) (flip j b) = bit goubinPhi i a b := by
  unfold bit
  rw [getLsbD_goubinPhi _ _ i (hi.trans hj), getLsbD_goubinPhi _ _ i (hi.trans hj),
    flip_low a hi, flip_borrow a b hi.le]

-- The permutation changes only the pad bit. Its control is invariant under this change.
private theorem masked_pair {i j : ℕ} (hi : i < j) (hj : j < k)
    (f : BitFn k) (hf : ∀ a b, f (flip j a) (flip j b) = f a b) :
    Independent (fun a b => (left i a b, gate xor f (left j) a b)) := by
  let mask (s a : BitVec k) := if f a (a ^^^ s) then flip j a else a
  have inv (s : BitVec k) : Function.Involutive (mask s) := by
    intro a
    by_cases h : f a (a ^^^ s) = true
    · simp only [mask, h, ↓reduceIte, flip_both, hf]
      simp [flip, BitVec.xor_assoc]
    · simp [mask, h]
  let raw := fun a : BitVec k => (a.getLsbD i, a.getLsbD j)
  have same (s : BitVec k) : SameDist
      (fun a => (left i a (a ^^^ s), gate xor f (left j) a (a ^^^ s))) raw := by
    have he : (fun a => (left i a (a ^^^ s), gate xor f (left j) a (a ^^^ s))) =
        raw ∘ Equiv.ofBijective _ (inv s).bijective := by
      funext a
      change (a.getLsbD i, f a (a ^^^ s) ^^ a.getLsbD j) = raw (mask s a)
      cases h : f a (a ^^^ s)
      · simp [mask, raw, h]
      · simp only [mask, h, ↓reduceIte, raw, flip_low a hi]
        simp [flip, hj]
    rw [he]
    exact sameDist_comp_equiv _ _
  exact fun s t => (same s).trans (same t).symm

/-- Data for the branch that takes bit `i` of the second share. -/
def takeData (i : ℕ) : BitFn k := gate xor (right i) (left (i+1))

/-- Data for the branch that keeps the old borrow. -/
def keepData (i : ℕ) : BitFn k := gate xor (bit goubinPhi i) (left (i+1))

/-- The gated value for selector one. -/
def takeArm (i : ℕ) : BitFn k := gate and (left i) (takeData i)

/-- The gated value for selector zero. -/
def keepArm (i : ℕ) : BitFn k := gate (fun x y => !x && y) (left i) (keepData i)

/-- The selector and the first masked data bit have a fixed joint distribution. -/
theorem take_independent {i : ℕ} (hi : i+1 < k) :
    Independent (k := k) (fun a b => (left i a b, takeData i a b)) :=
  masked_pair (Nat.lt_succ_self i) hi (right i) (fun _ b => flip_low b (Nat.lt_succ_self i))

/-- The selector and the second masked data bit have a fixed joint distribution. -/
theorem keep_independent {i : ℕ} (hi : i+1 < k) :
    Independent (k := k) (fun a b => (left i a b, keepData i a b)) :=
  masked_pair (Nat.lt_succ_self i) hi (bit goubinPhi i)
    (fun a b => flip_output a b (Nat.lt_succ_self i) hi)

/-- A selection on the old input bit produces the next output bit. -/
theorem bit_succ {i : ℕ} (hi : i+1 < k) :
    bit (k := k) goubinPhi (i+1) = gate xor (takeArm i) (keepArm i) := by
  funext a b
  simp only [bit, takeArm, keepArm, takeData, keepData, gate, left, right]
  rw [getLsbD_goubinPhi _ _ _ hi, getLsbD_goubinPhi _ _ i (by omega), borrow_xor_self_succ]
  cases a.getLsbD i <;> simp [Bool.xor_comm]

/-- The first arithmetic share is reachable bit by bit without fresh randomness. -/
theorem bit_reachable {i : ℕ} (hi : i < k) : Reachable (bit (k := k) goubinPhi i) := by
  induction i with
  | zero =>
    rw [bit_zero hi]
    exact .leftBit 0 hi
  | succ i ih =>
    have h : i < k := by omega
    have sel := Reachable.leftBit i h
    have pad := Reachable.leftBit (i+1) hi
    have t := take_independent hi
    have u := keep_independent hi
    have rt : Reachable (takeData i) := .combine xor (.rightBit i h) pad (t.map Prod.snd)
    have ru : Reachable (keepData i) := .combine xor (ih h) pad (u.map Prod.snd)
    have ht : Reachable (takeArm i) := .combine and sel rt (t.map (fun z => z.1 && z.2))
    have hu : Reachable (keepArm i) :=
      .combine (fun x y => !x && y) sel ru (u.map (fun z => !z.1 && z.2))
    have hout : Independent (bit (k := k) goubinPhi (i+1)) :=
      (phi_valid k).2.1.map (·.getLsbD (i+1))
    rw [bit_succ hi] at hout ⊢
    exact .combine xor ht hu hout

/-- A first-order conversion exists for every width with the second share unchanged. -/
theorem conversion (k : ℕ) : Conversion (k := k) goubinPhi (fun _ b => b) :=
  ⟨phi_valid k, fun i hi => ⟨bit_reachable hi, .rightBit i hi⟩⟩

end RandomFreeB2AAlt
end Masking
