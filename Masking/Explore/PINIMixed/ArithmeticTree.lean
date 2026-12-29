/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RobustPrefix

/-!
# A balanced tree for arithmetic shares

A leaf keeps its own share and produces zero at every other index by
self-XOR. Split each list into halves. All leaves occur at the last two
levels. Each short branch uses one addition latency of delay registers.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline.Tree

open Prefix
variable {n k m : ℕ}

/-- Embed one arithmetic share without changing its index. -/
def single (k : ℕ) (i : Fin m) (j : Fin n) (x : Data n k (Fin m)) (l : Fin n) :=
  if l = j then x i j else 0

/-- Build the other zero shares in their own domains. -/
def leaf (k : ℕ) (i : Fin m) (j : Fin n) :
    Box n k m 1 (fun x _ => x i j) (n-1) 0 0 0 where
  stage := {
    toModel := localModel (n-1) 0 0 (single k i j)
    sim := fun P _ _ => ⟨P,le_rfl,fun _ h => Finset.mem_union_right _ h,
      fun _ _ _ => ⟨Equiv.refl _,fun _ => ⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩⟩
    build := by
      intro C p d x _ s _ ins _ safe
      cases n with
      | zero => exact j.elim0
      | succ n =>
        let e := Equiv.swap (0 : Fin (n+1)) j
        have h0 : e 0 = j := Equiv.swap_apply_left _ _
        let f := fun l : Fin n => e l.succ
        let t := tabulate (f := fun l u => single k i j (x u) (f l)) (s := fun l => s (f l))
          p 1 0 d fun b keep l => by
            have ne : f l ≠ j := fun h => Fin.succ_ne_zero l (e.injective (h.trans h0.symm))
            let w := keep (ins i (f l))
            have hs : Safe C (s (f l)) := (safe (f l)).weaken fun _ _ h => h.1
            let z := binary .xor hs w w
            exact z.give (z.result.cast (by intro u; simp [single,ne,Bin.eval]) (max_self _))
        have portOf : ∀ l, Pin t.next (fun u => single k i j (x u) (e l)) d (s (e l)) := by
          intro l
          cases l using Fin.cases with
          | zero =>
            rw [h0]
            exact (t.keep (ins i j)).cast (fun _ => by simp [single]) rfl
          | succ l => exact t.result l
        refine (t.cost (a := n+1-1) (b := 0) (Nat.mul_one _) (Nat.mul_zero _)).give
          (fun _ l => ?_)
        have w := portOf (e.symm l)
        rw [e.apply_symm_apply] at w
        exact w.use fun _ _ h => h.1 }
  correct x _ _ := ISW.xorSum_single j (x i j)
  gates := rfl
  regs := rfl
  words := rfl
  depth := rfl

/-- Cost of the leaves, binary nodes and delays for one resource. -/
def count (a b c l h : ℕ) := l*a + (l-1)*b + (2^h-l)*c

/-- Combining two nonempty child trees adds exactly one binary node. -/
theorem count_join (a b c l r h : ℕ) (hl : 0 < l) (hr : 0 < r)
    (bl : l ≤ 2^h) (br : r ≤ 2^h) :
    count a b c l h + count a b c r h + b = count a b c (l+r) (h+1) := by
  have e : 2^(h+1) - (l+r) = (2^h-l) + (2^h-r) := by rw [pow_succ]; omega
  have f : l+r-1 = (l-1)+(r-1)+1 := by omega
  unfold count
  rw [e,f]
  ring

/-- The decoded sum, exact counts and common arrival depth of one subtree. -/
abbrev SumBox (k : ℕ) (i : Fin m) (ls : List (Fin n)) (h : ℕ) :=
  Box n k m 1 (fun x _ => (ls.map (x i)).sum)
    (count (n-1) (addGates n k) (n*addDepth k) ls.length h)
    (count 0 (addRegs n k) (n*addDepth k) ls.length h)
    ((ls.length-1)*addWords n k) (h*addDepth k)

/-- A single leaf either starts at the last level or needs a delay line. -/
def one (k : ℕ) (i : Fin m) (ls : List (Fin n)) (h : ℕ)
    (hl : ls.length = 1) (hh : h ≤ 1) : SumBox k i ls h := by
  cases ls with
  | nil => simp at hl
  | cons j js =>
    have he : js = [] := by simpa using hl
    subst js
    cases h with
    | zero =>
      exact (leaf k i j).change (by simp) (by simp [count]) (by simp [count])
        (by simp) (by simp)
    | succ h =>
      obtain rfl : h = 0 := by omega
      exact ((leaf k i j).seq (Box.delay n k (0 : Fin 1) (addDepth k))).change
        (by simp) (by simp [count]) (by simp [count]) (by simp) (by simp)

/-- Compose two equal-depth subtrees and the prefix adder. -/
def join (k : ℕ) (i : Fin m) (ls rs : List (Fin n)) (h : ℕ)
    (hl : 0 < ls.length) (hr : 0 < rs.length) (bl : ls.length ≤ 2^h) (br : rs.length ≤ 2^h)
    (L : SumBox k i ls h) (R : SumBox k i rs h) : SumBox k i (ls ++ rs) (h+1) := by
  refine ((L.pair R).seq (adder n k)).change ?_ ?_ ?_ ?_ ?_
  · intro x _
    rw [List.map_append,List.sum_append]
    rfl
  · rw [List.length_append]; exact count_join _ _ _ _ _ _ hl hr bl br
  · rw [List.length_append]; exact count_join _ _ _ _ _ _ hl hr bl br
  · rw [List.length_append,show ls.length+rs.length-1 = ls.length-1+(rs.length-1)+1 by omega]
    ring
  · ring

/-- Recursively split a nonempty interval of leaves in half. -/
def build (k : ℕ) (i : Fin m) (h : ℕ) (ls : List (Fin n))
    (lo : 2^h ≤ 2*ls.length) (hi : ls.length ≤ 2^h) : SumBox k i ls h := by
  induction h generalizing ls with
  | zero => exact one k i ls 0 (by norm_num at lo hi; omega) (by decide)
  | succ h ih =>
    rw [pow_succ] at lo hi
    by_cases h1 : ls.length = 1
    · apply one k i ls _ h1
      have hp : h = 0 := by
        by_contra he
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ h by omega)
        omega
      omega
    have pos := Nat.two_pow_pos h
    let l := ls.take (ls.length/2)
    let r := ls.drop (ls.length/2)
    have el : l.length = ls.length/2 := by simp [l, Nat.div_le_self]
    have er : r.length = ls.length - ls.length/2 := by simp [r]
    have small : 2^h ≤ 2*l.length := by
      cases h with
      | zero => norm_num at lo ⊢; omega
      | succ h => rw [pow_succ] at lo ⊢; omega
    have bl : l.length ≤ 2^h := by omega
    have br : r.length ≤ 2^h := by omega
    have eq : l ++ r = ls := List.take_append_drop _ _
    exact eq ▸ join k i l r h (by omega) (by omega) bl br (ih l small bl) (ih r (by omega) br)

/-- The whole tree, including the empty sharing. -/
@[irreducible] def convert (n k : ℕ) (i : Fin m) :
    Box n k m 1 (fun x _ => ∑ j, x i j)
      (count (n-1) (addGates n k) (n*addDepth k) n (Nat.clog 2 n))
      (count 0 (addRegs n k) (n*addDepth k) n (Nat.clog 2 n))
      ((n-1)*addWords n k) (Nat.clog 2 n * addDepth k) := by
  by_cases hn : n = 0
  · subst n
    exact (Box.delay 0 k i 0).change (by intro x j; simp [dec])
      (by simp [count]) (by simp [count]) (by simp) (by simp)
  have b : 2 ^ Nat.clog 2 n ≤ 2*n := by
    by_cases h1 : n = 1
    · simp [h1]
    have h := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
    rw [Nat.pred_eq_sub_one] at h
    have pos := Nat.clog_pos (b := 2) (by decide) (show 1 < n by omega)
    calc
      _ = 2 ^ (Nat.clog 2 n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel pos]
      _ ≤ _ := by omega
  let ls := List.ofFn (id : Fin n → Fin n)
  have e : ls.length = n := List.length_ofFn
  let t := build k i (Nat.clog 2 n) ls (by rw [e]; exact b)
    (by rw [e]; exact Nat.le_pow_clog (by decide) _)
  exact t.change (by intro x j; simp [ls,List.map_ofFn,List.sum_ofFn])
    (by rw [e]) (by rw [e]) (by rw [e]) rfl

end Masking.PINIMixed.Pipeline.Tree
