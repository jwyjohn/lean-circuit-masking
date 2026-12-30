/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.FullChoice

/-!
# Masked reconstruction of the high output bit

The low part of the mask protects the broadcast high bit during the
selection. At the end the difference between the low and high mask
bits transfers the selected bit back to the top position.
-/

@[expose] public section

namespace Masking.PINIModQ.Rail
open BCZ

variable {k q : ℕ} {p : Code k} {D : Input k → BitVec k}

/-- A full masked word is input independent. -/
theorem flag_free (D : Input k → BitVec k) : Free (flag D) := by
  intro x y _
  have uniform (a : Input k) : IsUniform (flag D a) := by
    apply isUniform_of_bijective
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [Words]⟩
    intro r s h
    funext i
    rw [Subsingleton.elim i 0]
    simpa [flag,mask] using h
  exact (uniform x).sameDist (uniform y)

/-- The common mask has an input-independent distribution. -/
theorem mask_free : Free (mask (k := k)) := by
  have e : flag (k := k) (fun _ => 0) = mask := by funext x r; simp [flag]
  rw [← e]
  exact flag_free _

/-- XOR with the broadcast high bit clears the top position. -/
def adjust (v : BitVec k) := v ^^^ signMask v

/-- Broadcast the masked high bit and give it the original word mask. -/
theorem broadcast (D : Input k → BitVec k) (x : Input k) (r : Words 1 k) :
    signMask (flag D x r) ^^^ adjust (mask x r) =
      flag (fun y => signMask (D y)) x r := by
  simp only [flag,adjust,signMask_linear _ _]
  rw [BitVec.xor_comm (signMask (mask x r)), BitVec.xor_assoc,
    BitVec.xor_comm (mask x r), ← BitVec.xor_assoc (signMask (mask x r)), BitVec.xor_self]
  simp [BitVec.xor_comm]

/-- Take the top bit of the word alone. -/
def headBit (v : BitVec k) := v &&& BitVec.twoPow k (k-1)

/-- The bottom bit carries the selected high bit under the bottom mask.
The adjustment puts it back under the high mask. -/
theorem restore (hk : 2 ≤ k) (m a : BitVec k) :
    (cut (m ^^^ signMask a) <<< (k-1)) ^^^ (adjust m <<< (k-1)) = headBit (m ^^^ a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases e : i = k-1
  · subst i
    have z : k-1 ≠ 0 := by omega
    have top (w : BitVec k) : w[k-1] = w.msb := by rw [BitVec.msb_eq_getLsbD_last]; simp [hi]
    cases ha : a.msb <;> cases hm : m.msb <;>
      simp [cut,adjust,headBit,signMask_eq,hi,Ne.symm z,ha,hm,top m,top a]
  simp [headBit,show i < k-1 by omega,Ne.symm e]

/-- The two parts occupy disjoint positions. -/
theorem join_parts (v : BitVec k) : cut v ^^^ headBit v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases e : i = k-1 <;> simp [cut,headBit,hi,e,show 0 < k by omega]

/-- Moving the broadcast through the choices keeps just one selected bit. -/
theorem route_sign (q : ℕ) (x : Input k) :
    route q x (signMask (total x)) (signMask (diff q x)) = signMask (reduced q x) := by
  unfold reduced route
  dsimp only
  split_ifs <;> rfl

/-- A shift from the low bit to the high bit. -/
def liftBit {v : Value k} (w : Pin p v) : Step p 1 (fun x r => v x r <<< (k-1)) :=
  gate p ⟨.shl (k-1),![w.w]⟩ (by intro x r; rw [← w.val x r]; rfl)
    (post w (· <<< (k-1)))

/-- Use the common mask to put the sign of a candidate on a masked wire. -/
def signed (u : Pin p (flag D)) (v : Pin p (fun x r => adjust (mask x r))) :
    Step p 3 (flag (fun x => signMask (D x))) := by
  let s := spread u
  let a := bxor s.out (s.keep v) (by simp only [broadcast]; exact flag_free _)
  let b := s.thenDo a
  exact ⟨b.next,b.out.change (broadcast D),b.keep,b.size⟩

/-- Keep a masked value and the common mask difference in the same program. -/
def rejoin (hk : 2 ≤ k) (a : Pin p (hide (fun x _ => D x)))
    (b : Pin p (hide (fun x _ => signMask (D x))))
    (u : Pin p (fun x r => adjust (mask x r))) : Step p 4 (flag D) := by
  let x := liftBit b
  let y := liftBit (x.keep u)
  have e (z : Input k) (r : Words 1 k) :=
    restore hk (mask z r) (D z)
  let t := bxor (y.keep x.out) y.out (by
    simp only [hide,e]
    exact (flag_free D).comp headBit)
  let s := (x.thenDo y).thenDo t
  let w : Pin s.next (fun z r => headBit (flag D z r)) := t.out.change e
  let v := bxor (s.keep a) w (by
    simp only [hide,flag,join_parts]
    exact flag_free D)
  let h := s.thenDo v
  exact ⟨h.next,h.out.change (fun z r => join_parts (flag D z r)),h.keep,h.size⟩

end Masking.PINIModQ.Rail
