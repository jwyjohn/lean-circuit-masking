/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Linear

/-!
# Conditional subtraction at full residue width

Take two canonical inputs with `2^k < 2*q ≤ 2*2^k`.
When they have opposite high bits, their sum minus the modulus
fits in a signed word. Two high inputs always need subtraction.
For two low inputs the high sum bit selects the signed range.
-/

@[expose] public section

namespace Masking.PINIModQ.Rail

variable {k q : ℕ} {p : Code k}

/-- Select between the two payloads using the high bits of the inputs,
sum and difference. -/
def route (q : ℕ) (x : Input k) (a b : BitVec k) :=
  let z := if (diff q x).msb then a else b
  let u := if (total x).msb then z else a
  if (x 0 1).msb then (if (x 0 0).msb then b else z) else (if (x 0 0).msb then z else u)

/-- The full-width residue word before masking. -/
def reduced (q : ℕ) (x : Input k) := route q x (total x) (diff q x)

private theorem diff_nat (x : Input k) (hq : 0 < q) (hk : q ≤ 2^k)
    (hx : ResidueShares q (x 0)) :
    let s := (x 0 0).toNat + (x 0 1).toNat
    (diff q x).toNat = if s < q then s + 2^k - q else s - q := by
  intro s
  have h : s < 2*q := by have := hx 0; have := hx 1; unfold s; omega
  have e : diff q x = BitVec.ofNat k (s + 2^k - q) := by
    have z : BitVec.ofNat k (s + 2^k - q) + BitVec.ofNat k q = BitVec.ofNat k s := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
      apply BitVec.eq_of_toNat_eq
      simp
    have v : total x = BitVec.ofNat k s := by
      apply BitVec.eq_of_toNat_eq
      rw [total, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact sub_eq_iff_eq_add.mpr (v.trans z.symm)
  rw [e,BitVec.toNat_ofNat]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [show s + 2^k - q = s-q + 2^k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

/-- For `2^k < 2*q`, `q ≤ 2^k` and both inputs below `q`, the five
choices give the canonical sum. -/
theorem reduced_nat (x : Input k) (hq : 2^k < 2*q) (hk : q ≤ 2^k)
    (hx : ResidueShares q (x 0)) :
    (reduced q x).toNat = ((x 0 0).toNat + (x 0 1).toNat)%q := by
  have d := diff_nat x (by omega : 0 < q) hk hx
  let s := (x 0 0).toNat + (x 0 1).toNat
  have a := hx 0
  have b := hx 1
  have lt : s < 2*q := by unfold s; omega
  have v : (total x).toNat = s % 2^k := BitVec.toNat_add ..
  have bit (w : BitVec k) : w.msb = true ↔ 2*w.toNat ≥ 2^k :=
    BitVec.msb_eq_true_iff_two_mul_ge
  change _ = s%q
  change (diff q x).toNat = if s < q then _ else _ at d
  have small : s < 2^k → (total x).toNat = s := fun h => v.trans (Nat.mod_eq_of_lt h)
  unfold reduced route
  dsimp only
  by_cases h : s < q
  · rw [ite_eq_left h] at d
    rw [Nat.mod_eq_of_lt h]
    have hs := small (h.trans_le hk)
    simp only [bit]
    split_ifs <;> unfold s at * <;> omega
  rw [ite_eq_right h] at d
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : s-q < q)]
  simp only [bit]
  split_ifs <;> unfold s at * <;> omega

/-- All controls use the same mask. -/
structure Controls (p : Code k) (q : ℕ) where
  /-- Full sum. -/
  s : Pin p (flag total)
  /-- Biased sum. -/
  d : Pin p (flag (diff q))
  /-- Mask. -/
  m : Pin p (flag (fun _ => 0))
  /-- First input. -/
  a : Pin p (flag (fun x => x 0 0))
  /-- Second input. -/
  b : Pin p (flag (fun x => x 0 1))

/-- Keep the five controls across any extension. -/
def Controls.keep {n : ℕ} {f : Value k} (c : Controls p q) (e : Step p n f) :
    Controls e.next q := ⟨e.keep c.s,e.keep c.d,e.keep c.m,e.keep c.a,e.keep c.b⟩

/-- Compute either the low data bits or the replicated high bit. -/
def routeM {A B : Data k} (c : Controls p q) (a : Pin p (hide A)) (b : Pin p (hide B)) :
    Step p 75 (hide (fun x t => route q x (A x t) (B x t))) := by
  let z := choose c.d c.m a b
  let u := choose (z.keep c.s) (z.keep c.m) z.out (z.keep a)
  let h := z.thenDo u
  let v := choose (h.keep c.a) (h.keep c.m) (h.keep b) (u.keep z.out)
  let w := choose (v.keep (h.keep c.a)) (v.keep (h.keep c.m))
    (v.keep (u.keep z.out)) (v.keep u.out)
  let l := (h.thenDo v).thenDo w
  let last := choose (l.keep c.b) (l.keep c.m) (w.keep v.out) w.out
  exact l.thenDo last

end Masking.PINIModQ.Rail
