/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.PinLocal

/-!
# Unit depth through one interval merge
-/

@[expose] public section

namespace Masking.PINIConv.Heights

open PINIMixed PINIMixed.Pipeline

variable {n k m l r : ℕ}

private theorem rows {C : Context k} {f : Fin n → C.Run → BitVec k} {s : Fin n → Rel C}
    {u a b z : ℕ} (p : Block C) (g q d : ℕ)
    (row : ∀ v, Lift p v → ∀ i, Step v g q (fun r => Pin r (f i) d (s i)))
    (input : Fin n → ℕ)
    (h : ∀ v (l : Lift p v), Same l → ∀ i, Track (row v l i) u ∧
      input i+a ≤ ht (row v l i).result ∧ ht (row v l i).result ≤ z+b) :
    let t := tabulate p g q d row
    let y := t.give (G := fun r => Fin 1 → ∀ i, Pin r (f i) d (s i)) (fun _ => t.result)
    Track y u ∧ (∀ i, input i+a ≤ ht (y.result 0 i)) ∧ ∀ j i, ht (y.result j i) ≤ z+b := by
  obtain ⟨h,b⟩ := tab p g q d row (fun i w => input i+a ≤ w ∧ w ≤ z+b) h
  exact ⟨⟨h.old,h.bound⟩,fun i => (b i).1,fun _ i => (b i).2⟩

/-- An off-diagonal row starts with the first cross term. -/
theorem off_stage_succ (m k : ℕ) :
    Path (Product.offStage (m+2) k (by omega)) 0 0 (m+3) (m+3) := by
  intro C p v x t s hd ins rand safe z u hx hr hu
  let A : Product.Args (m+2) C v := ⟨x,t,s,hd,safe⟩
  refine rows (a := m+3) (b := m+3) (z := z) (u := u) (f := fun i w => Product.off (x w) (t w) i)
    (s := fun i => A.rel (.out i)) p (1+9*(m+1)) (1+4*(m+1)) (v+2)
    (fun _ l i => Product.offRow A i (fun a j => l (ins a j)) (fun j => l (rand j)))
    (fun i => ht (ins 0 i)) ?_
  intro b l hl i
  obtain ⟨g,f,w⟩ := off_path A i (fun a j => l (ins a j)) (fun j => l (rand j))
    (fun a j => (hl _).le.trans (hx a j)) (fun j => (hl _).trans (hr j)) hu
  exact ⟨g,(Nat.add_le_add_right (hl _).ge (m+3)).trans f,w⟩

/-- The initial product has the same upper and lower increments. -/
theorem off_stage (hn : 2 ≤ n) :
    Path (Product.offStage n k hn) 0 0 (n+1) (n+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact off_stage_succ m k

/-- A padding zero uses one XOR with two copies of the same share. -/
theorem expand_path (n k l : ℕ) : Path (Merge.expand n k l) 0 0 0 1 := by
  intro C p v x t s hd ins rand safe z u hx _ hu
  let row := fun (b : Block C) (keep : Lift p b) (j : Fin n) =>
    let y := keep (ins 0 j)
    let hs : Safe C (s j) := (safe j).weaken fun _ _ h => h.1
    let a := binary .xor hs y y
    a.give (G := fun r => Pin r (fun _ => 0) v (s j))
      (a.result.cast (fun _ => BitVec.xor_self) (max_self _))
  obtain ⟨h,b⟩ := tab (f := fun _ _ => 0) (s := s) p 1 0 v row
    (fun j w => w = ht (ins 0 j)+1) (u := u) (fun b keep hk j => by
      let y := keep (ins 0 j)
      have hs : Safe C (s j) := (safe j).weaken fun _ _ h => h.1
      have up := (hk (ins 0 j)).le.trans (hx 0 j)
      have h := binary_ok .xor hs y y ((Nat.add_le_add_right (max_le up up) 1).trans hu)
      exact ⟨⟨h.old,h.bound⟩,(binary_ht .xor hs y y).trans
        (congrArg (· + 1) ((max_self _).trans (hk _)))⟩)
  refine ⟨⟨h.old,h.bound⟩,?_,?_⟩
  · intro j
    simp only [Merge.expand,Step.give]
    by_cases e : (0 : Fin 2) = 0 ↔ j.val < l
    · erw [dite_eq_left e]
      exact (h.old (ins 0 j)).ge
    erw [dite_eq_right e]
    exact (Nat.le_succ _).trans_eq (b j).symm
  intro i j
  simp only [Merge.expand,Step.give]
  by_cases e : i = 0 ↔ j.val < l
  · erw [dite_eq_left e]
    exact ((h.old _).le.trans (hx 0 j)).trans (Nat.le_succ z)
  erw [dite_eq_right e]
  exact (b j).le.trans (Nat.add_le_add_right (hx 0 j) 1)

/-- The path through the shifted operand of a prefix product. -/
theorem shifted (n k : ℕ) (j : Fin 2) (i : ℕ) :
    Path (Prefix.shifted n k j i).stage j 0 (n+1) (n+3) := by
  have t := Path.pair (L := Box.delay n k (0 : Fin 2) 0) (R := Box.shift n k j (2^i))
    (delay_path n k (0 : Fin 2) 0) (shift_path n k j (2^i))
  exact (t.seq (product_path n k)).weaken (by omega) (by omega)

/-- One generate update crosses a shift, a product and an XOR. -/
theorem gen (n k i : ℕ) : Path (Prefix.generate n k i).stage 1 0 (n+2) (n+4) := by
  simp only [Prefix.generate,Box.change,Box.seq]
  exact ((Path.pair (L := Box.delay n k (1 : Fin 2) 2) (R := Prefix.shifted n k 1 i)
    (delay_path n k (1 : Fin 2) 2) (shifted n k 1 i)).seq (xor_path n k)).weaken (by omega) (by omega)

/-- The generate branch controls the bounds on one complete update. -/
theorem update (n k i : ℕ) : Path (Prefix.update n k i).stage 1 1 (n+2) (n+4) := by
  simp only [Prefix.update,Box.change]
  exact (Path.pair (L := Prefix.shifted n k 0 i) (R := Prefix.generate n k i)
    (shifted n k 0 i) (gen n k i)).weaken le_rfl (by omega)

/-- Iterate the same pair of increments for all full rounds. -/
theorem loop (n k m : ℕ) :
    Path (Prefix.loop n k m).stage 1 1 (m*(n+2)) (m*(n+4)) := by
  induction m with
  | zero => simpa only [Nat.zero_mul] using
      (show Path (Prefix.loop n k 0).stage 1 1 0 0 from select_path n k)
  | succ m ih =>
    simp only [Prefix.loop,Box.change,Box.seq] at ih ⊢
    exact (ih.seq (update n k m)).weaken (by rw [Nat.succ_mul]) (by rw [Nat.succ_mul])

private theorem suffix {a b g q d s : ℕ} {w : Data n k (Fin 2) → Fin 1 → BitVec k}
    (t : Box n k 2 1 w g q s d) (path : Path t.stage 1 0 a b)
    (l u : ℕ) (hl : l ≤ a+1) (hu : max 0 b+1 ≤ u) :
    Path (((Box.delay n k (0 : Fin 2) d).pair t).seq (Box.xor n k)).stage 1 0 l u := by
  have h := Path.pair (L := Box.delay n k (0 : Fin 2) d) (R := t)
    (delay_path n k (0 : Fin 2) d) path
  exact (h.seq (xor_path n k)).weaken hl hu

/-- Include the final shift and XOR. -/
theorem finish (n k m : ℕ) :
    Path (Prefix.finish n k m).stage 1 0 ((m+1)*(n+2)+2) ((m+1)*(n+4)+2) := by
  simp only [Prefix.finish,Box.change]
  let t := ((Prefix.loop n k m).seq (Prefix.generate n k m)).seq (Box.shift n k (0 : Fin 1) 1)
  have path : Path t.stage 1 0 (m*(n+2)+(n+2)+1) (m*(n+4)+(n+4)+1) := by
    simp only [t,Box.seq]
    exact ((loop n k m).seq (gen n k m)).seq (shift_path n k (0 : Fin 1) 1)
  exact suffix t path _ _ (by rw [Nat.succ_mul]) (by rw [Nat.succ_mul]; omega)

/-- Lower increment of a complete interval merge. -/
def low (n k : ℕ) := n+1+ksRounds k*(n+2)+2

/-- Upper increment of a complete interval merge. -/
def high (n k : ℕ) := n+2+ksRounds k*(n+4)+2

/-- Every merged share retains a long path from the same input position. -/
theorem merge (k : ℕ) (hn : 2 ≤ l+r) :
    Path (Merge.add k l r hn).stage 0 0 (low (l+r) k) (high (l+r) k) := by
  simp only [Merge.add,Box.change,Box.seq]
  have b : Path (Merge.generate k l r hn).stage 0 0 (0+(l+r+1)) (1+(l+r+1)) :=
    (expand_path (l+r) k l).seq (off_stage hn)
  have i := Path.pair (L := Box.delay (l+r) k (0 : Fin 1) 2) (R := Merge.generate k l r hn)
    (delay_path _ k (0 : Fin 1) 2) b
  exact (i.seq (finish (l+r) k (ksRounds k-1))).weaken
    (by rw [Nat.sub_add_cancel (one_le_ksRounds k),low]; omega)
    (by rw [Nat.sub_add_cancel (one_le_ksRounds k),high]; omega)

end Masking.PINIConv.Heights
