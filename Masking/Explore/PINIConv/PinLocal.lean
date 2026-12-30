/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PinStage

/-!
# Height increments of local stages and products
-/

@[expose] public section

namespace Masking.PINIConv.Heights

open PINIMixed PINIMixed.Pipeline

variable {n k m g q d : ℕ}

private theorem local_path (val : Data n k (Fin m) → Fin n → BitVec k)
    (row : ∀ {C : Context k} (p : Block C) (z : ℕ) (x : C.Run → Data n k (Fin m))
      (S : Rel C) (j : Fin n), z+d ≤ C.limit → Safe C S →
      (∀ i, Pin p (fun u => x u i j) z S) →
      Step p g q (fun b => Pin b (fun u => val (x u) j) (z+d) S))
    (i : Fin m) (a : ℕ)
    (check : ∀ {C : Context k} (p : Block C) v x s j hd hs ins {z u : ℕ},
      (∀ l, ht (ins l) ≤ z) → z+a ≤ u →
      let y := row p v x s j hd hs ins
      Track y u ∧ ht (ins i)+a ≤ ht y.result ∧ ht y.result ≤ z+a) :
    Path (localStage g q d val row) i 0 a a := by
  intro C p v x t s hd ins rand safe z u hx _ hu
  obtain ⟨h,b⟩ := tab (f := fun j w => val (x w) j) (s := s) p g q (v+d)
    (fun b l j => row b v x (s j) j hd ((safe j).weaken fun _ _ h => h.1)
      (fun i => l (ins i j)))
    (fun j w => ht (ins i j)+a ≤ w ∧ w ≤ z+a)
    (u := u) (fun b l hl j => by
      obtain ⟨r,f,g⟩ := check b v x (s j) j hd ((safe j).weaken fun _ _ h => h.1)
        (fun i => l (ins i j)) (fun i => (hl _).le.trans (hx i j)) hu
      exact ⟨r,(Nat.add_le_add_right (hl _).ge a).trans f,g⟩)
  exact ⟨⟨h.old,h.bound⟩,fun j => (b j).1,fun _ j => (b j).2⟩

/-- No word gate is needed for a register delay. -/
theorem delay_path (n k : ℕ) (i : Fin m) (d : ℕ) :
    Path (Box.delay n k i d).stage i 0 0 0 := by
  unfold Box.delay
  apply local_path
  intro C p v x s j hd hs ins z u hx hu
  obtain ⟨h,e⟩ := delay (ins i) d hd ((hx i).trans hu)
  exact ⟨h,e.ge,e.le.trans (hx i)⟩

/-- A simultaneous shift contributes one layer. -/
theorem shift_path (n k : ℕ) (i : Fin m) (d : ℕ) :
    Path (Box.shift n k i d).stage i 0 1 1 := by
  unfold Box.shift
  apply local_path
  intro C p v x s j hd hs ins z u hx hu
  have up := Nat.add_le_add_right (hx i) 1
  exact ⟨shl_ok _ _ _ (up.trans hu),(shl_ht ..).ge,(shl_ht ..).le.trans up⟩

/-- The second operand has a path through the XOR. -/
theorem xor_path (n k : ℕ) : Path (Box.xor n k).stage 1 0 1 1 := by
  unfold Box.xor
  apply local_path
  intro C p v x s j hd hs ins z u hx hu
  have up := Nat.add_le_add_right (max_le (hx 0) (hx 1)) 1
  have e := binary_ht .xor hs (ins 0) (ins 1)
  exact ⟨⟨(binary_ok .xor hs _ _ (up.trans hu)).old,(binary_ok .xor hs _ _ (up.trans hu)).bound⟩,
    (Nat.add_le_add_right (le_max_right ..) 1).trans_eq e.symm,e.le.trans up⟩

/-- The empty prefix loop returns both operands unchanged. -/
theorem select_path (n k : ℕ) :
    Path (Box.select n k (0 : Fin 2) 1).stage 1 1 0 0 := by
  intro C p v x t s hd ins rand safe z u hx _ _
  exact ⟨⟨fun _ => rfl,id⟩,fun _ => le_rfl,fun j o => hx (![0,1] j) o⟩

/-- A full product adds between n and n plus two layers. -/
theorem product_path (n k : ℕ) :
    Path (Box.product n k).stage 1 0 n (n+2) := by
  intro C p v x t s hd ins rand safe z u hx hr hu
  let A : Product.Args n C v := ⟨x,t,s,hd,safe⟩
  obtain ⟨h,b⟩ := tab (f := fun i w => xorSum (Product.entry (x w) (t w) i))
    (s := fun i => A.rel (.out i)) p (5+9*(n-1)) (3+4*(n-1)) (v+2)
    (fun _ l i => Product.row A i (fun a j => l (ins a j)) (fun j => l (rand j)))
    (fun i w => ht (ins 1 i)+n ≤ w ∧ w ≤ z+n+2) (u := u) (fun _ l hl i => by
      obtain ⟨g,f,w⟩ := row_path A i (fun a j => l (ins a j)) (fun j => l (rand j))
        (fun a j => (hl _).le.trans (hx a j)) (fun j => (hl _).trans (hr j)) (show z+n+2 ≤ u by omega)
      exact ⟨g,(Nat.add_le_add_right (hl _).ge _).trans f,w⟩)
  exact ⟨⟨h.old,h.bound⟩,fun i => (b i).1,fun _ i => (b i).2.trans (by omega)⟩

end Masking.PINIConv.Heights
