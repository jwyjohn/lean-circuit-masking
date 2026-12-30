/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.FixedCore
public import Masking.Explore.PINIConv.DirectLimit
public import Masking.Explore.PINILimits.PrefixTape

/-!
# A crossing prefix cannot be an XOR of separated wires

Vary the first input by p. Vary the first and last inputs of the
right block by q and its negative. Every wire that depends on only
one of p and q has zero mixed XOR difference.
-/

@[expose] public section

namespace Masking.PINIConv.Grid

open Word BCZ Coron CGV Rec PINILimits

variable {n a b k N r base : ℕ} {R W : Type}

/-- Inputs for a split after a shares. -/
def data (n a : ℕ) (p q : BitVec k) (i : Fin (n+1)) :=
  if i.val = 0 then p else if i.val = a then q else if i.val = n then -q else 0

/-- A function ignores one of the two arguments. -/
def Separate (f : BitVec k → BitVec k → BitVec k) :=
  (∀ p q, f p q = f p 0) ∨ (∀ p q, f p q = f 0 q)

private theorem sum (ha : 0 < a) (han : a < n) (p q : BitVec k) :
    PrefixTape.total (data n a p q) ⟨a,by omega⟩ = p+q := by
  let j : Fin (n+1) := ⟨a,by omega⟩
  have h (i : Fin (n+1)) :
      (if i.val ≤ j.val then data n a p q i else 0) =
        (if i = 0 then p else 0) + (if i = j then q else 0) := by
    simp only [data,Fin.ext_iff,j,Fin.val_zero]
    split_ifs <;> first | omega | simp
  unfold PrefixTape.total
  change (∑ i, if i.val ≤ j.val then data n a p q i else 0) = _
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

/-- No XOR of the wires can produce the prefix through the first right share. -/
theorem excludes {G : Gadget (Fin 1) (Fin 1) (n+1) (n+1) (BitVec k) R W}
    (ha : 0 < a) (han : a < n) (hk : 2 ≤ k) (tape : BitVec k → R)
    (sep : ∀ w, Separate fun p q => G.wire w (fun _ => data n a p q) (tape q)) :
    ¬ PrefixTape.StoresPrefixes G := by
  rintro ⟨w,_,_,h⟩
  let j : Fin (n+1) := ⟨a,by omega⟩
  let v (p q : BitVec k) (i : Fin (n+1)) :=
    G.wire (w i j) (fun _ => data n a p q) (tape q)
  have f (p q) : xorSum (v p q) = p+q := (h _ _ j).trans (sum ha han p q)
  have eq : (fun i => v 1 1 i ^^^ v 1 0 i) = (fun i => v 0 1 i ^^^ v 0 0 i) := by
    funext i
    rcases sep (w i j) with h|h
    · unfold v
      dsimp only at h
      rw [h 1 1,h 0 1,BitVec.xor_self,BitVec.xor_self]
    unfold v
    dsimp only at h
    rw [h 1 1,h 1 0]
  have u := congrArg xorSum eq
  rw [xorSum_xor,xorSum_xor,f,f,f,f] at u
  simp only [add_zero,zero_add] at u
  exact word_two_ne_zero hk (by
    have t := congrArg (fun x => x ^^^ (1 : BitVec k)) u
    simpa [BitVec.xor_assoc] using t)

/-- The right inputs always sum to zero. -/
def right (b : ℕ) (q : BitVec k) (i : Fin b) :=
  if i.val = 0 then q else if i.val+1 = b then -q else 0

/-- The right child can return the same zero vector on this whole family. -/
theorem zero {op : Direct.Core k} (sound : op.Sound) (hb : 2 ≤ b) (q : BitVec k) :
    ∃ r, ((op.circuit b).toGadget (wordInterp k)).output (fun _ => right b q) r 0 = 0 := by
  have sum : (addEncoding b (BitVec k)).decode (right b q) = 0 := by
    let i : Fin b := ⟨0,by omega⟩
    let j : Fin b := ⟨b-1,by omega⟩
    have h (l : Fin b) : right b q l =
        (if l = i then q else 0) + (if l = j then -q else 0) := by
      simp only [right,Fin.ext_iff,i,j]
      split_ifs <;> first | omega | simp
    change (∑ l, right b q l) = _
    simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,add_neg_cancel]
  have u := Direct.Core.uniform sound b (fun _ => right b q)
  rw [sum] at u
  by_contra! h
  have e := u 0
  rw [(count_eq_zero_iff _ _).mpr h,zero_mul] at e
  have v := (Nat.mul_eq_zero.mp e.symm).resolve_right Fintype.card_pos.ne'
  have z : xorSum (0 : Words b k) = 0 := by
    have t := xorSum_xor (0 : Words b k) 0
    simpa [show (0 : Words b k) = (fun _ => 0) from rfl] using t
  exact (count_eq_zero_iff _ _).mp v ⟨0,z⟩ rfl

/-- Put the selected child tape in its reserved interval. -/
def fill (r start : ℕ) (ρ : Words b k) (i : Fin r) :=
  if h : start ≤ i.val ∧ i.val < start+b then ρ ⟨i.val-start,by omega⟩ else 0

/-- Read the reserved interval. -/
theorem masks_fill (u : Word.State k (1*n+r)) (hr : u.nextRand+b ≤ r)
    (x : Fin 1 → Words n k) (ρ : Words b k) :
    masks b (randId 1 n 0) u (inputs x (fill r u.nextRand ρ)) = ρ := by
  funext i
  let j : Fin r := ⟨u.nextRand+i.val,by omega⟩
  have e : randId 1 n 0 + u.nextRand + i.val = randId 1 n j := by
    simp [randId,j,Nat.add_assoc]
  rw [masks,e,valAt_rand]
  simp [fill,j,i.isLt]

/-- Inputs from any other tape interval agree, independently of the data shares. -/
theorem tail {s t : Word.State k (1*n+r)} (x y : Fin 1 → Words n k) (ρ σ : Words b k)
    (j : ℕ) (h : t.nextRand ≤ j ∨ j+b ≤ s.nextRand ∨ ρ = σ) :
    Fixed.Tail (randId 1 n 0) (inputs x (fill r j ρ)) (inputs y (fill r j σ)) s t := by
  intro i lo hi
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl p =>
    change randId 1 n 0 + s.nextRand ≤ p.val at lo
    change 1*n+s.nextRand ≤ p.val at lo
    exact (not_lt_of_ge ((Nat.le_add_right _ _).trans lo) p.isLt).elim
  | inr p =>
    change randId 1 n 0 + s.nextRand ≤ 1*n+p.val at lo
    change 1*n+p.val < randId 1 n 0 + t.nextRand at hi
    change 1*n+s.nextRand ≤ 1*n+p.val at lo
    change 1*n+p.val < 1*n+t.nextRand at hi
    have lower := Nat.le_of_add_le_add_left lo
    have upper := Nat.lt_of_add_lt_add_left hi
    by_cases e : ρ = σ
    · simp [inputs,stdSrc,e]
    have z : ¬(j ≤ p.val ∧ p.val < j+b) := by
      rcases h with h|h|h
      · omega
      · omega
      exact (e h).elim
    simp [inputs,stdSrc,fill,z]

end Masking.PINIConv.Grid
