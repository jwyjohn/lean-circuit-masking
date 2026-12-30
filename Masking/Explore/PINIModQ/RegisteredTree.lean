/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredAdd
public import Masking.Explore.PINIModQ.TreeMerge
public import Masking.Explore.PINIMixed.TreeConversion

/-!
# Balanced registered sums of arithmetic residues

The compiler tracks the decoded word on all inputs. Each subtree
also proves the residue invariant under the range hypotheses.
Both children operate at the full share count.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline BCZ

namespace RegTree

variable {n k q h : ℕ}

/-- A subtree specifies the unconditional decoded word and its modular value. -/
structure Node (k q : ℕ) (ls : List (Fin n)) (h : ℕ) where
  /-- Decoded word for any input tuple. -/
  val : Words n k → BitVec k
  /-- The local range condition only uses the selected inputs. -/
  value : ∀ x, Represents q (ls.map x) (val x)
  /-- Compiled program with exact counts for the specified height and leaf set. -/
  box : Box n k 1 1 (fun x _ => val (x 0))
    (Tree.count (n-1) (RegSum.size n k) (n*RegSum.depth k) ls.length h)
    (Tree.count 0 (RegSum.registers n k) (n*RegSum.depth k) ls.length h)
    ((ls.length-1)*RegSum.words n k) (h*RegSum.depth k)

/-- A short leaf delays its sharing through one modular addition latency. -/
def leaf (k q : ℕ) (j : Fin n) (h : ℕ) (hh : h ≤ 1) : Node k q [j] h := by
  refine ⟨fun x => x j, fun x _ _ hx => ?_, ?_⟩
  · have hj := hx (x j) (by simp)
    simp [Nat.mod_eq_of_lt hj]
  let a := (Tree.leaf k (0 : Fin 1) j).seq (Box.delay n k (0 : Fin 1) (h*RegSum.depth k))
  have eq : 2^h-1 = h := by rcases show h = 0 ∨ h = 1 by omega with rfl | rfl <;> rfl
  exact a.change (fun _ _ => rfl) (by simp [Tree.count,eq]; ring)
    (by simp [Tree.count,eq]; ring) (by simp) (by simp)

/-- Join lists at a common stage with one registered modular addition.
The root construction uses disjoint positions. -/
def join {ls rs : List (Fin n)} (L : Node k q ls h) (R : Node k q rs h)
    (hl : 0 < ls.length) (hr : 0 < rs.length) (bl : ls.length ≤ 2^h)
    (br : rs.length ≤ 2^h) : Node k q (ls ++ rs) (h+1) := by
  have hn : n ≠ 0 := by
    intro e
    exact (ls[0]).isLt.not_ge (by omega)
  refine ⟨fun x => RegSum.combine n k q (L.val x) (R.val x), fun x => ?_,
    ((L.box.pair R.box).seq (RegSum.add n k q)).change (fun _ _ => rfl) ?_ ?_ ?_ ?_⟩
  · rw [List.map_append,RegSum.combine,ite_eq_right hn]
    exact (L.value x).append (R.value x)
  · rw [List.length_append]; exact Tree.count_join _ _ _ _ _ _ hl hr bl br
  · rw [List.length_append]; exact Tree.count_join _ _ _ _ _ _ hl hr bl br
  · rw [List.length_append,show ls.length+rs.length-1 = ls.length-1+(rs.length-1)+1 by omega]
    ring
  · ring

/-- Split the leaf list into halves at each internal node. -/
def build (k q h : ℕ) (ls : List (Fin n)) (lo : 2^h ≤ 2*ls.length)
    (hi : ls.length ≤ 2^h) : Node k q ls h := by
  induction h generalizing ls with
  | zero =>
    cases ls with
    | nil => simp at lo
    | cons j js =>
      obtain rfl : js = [] := by simpa using hi
      exact leaf k q j 0 (by decide)
  | succ h ih =>
    rw [pow_succ] at lo hi
    have hp := Nat.two_pow_pos h
    by_cases one : ls.length = 1
    · have he : h = 0 := by have := Nat.lt_two_pow_self (n := h); omega
      cases ls with
      | nil => simp at one
      | cons j js =>
        obtain rfl : js = [] := by simpa using one
        exact leaf k q j _ (by omega)
    let a := ls.take (ls.length/2)
    let b := ls.drop (ls.length/2)
    have ha : a.length = ls.length/2 := by simp [a,Nat.div_le_self]
    have hb : b.length = ls.length-ls.length/2 := by simp [b]
    have hal : 2^h ≤ 2*a.length := by
      cases h with
      | zero => norm_num at lo ⊢; omega
      | succ i => rw [pow_succ] at lo ⊢; omega
    have eq : a ++ b = ls := List.take_append_drop ..
    exact eq ▸ join (ih a hal (by omega)) (ih b (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)

/-- The root includes the empty input with no gates. -/
@[irreducible] def root (n k q : ℕ) : Node k q (List.finRange n) (Nat.clog 2 n) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ => 0, fun _ _ _ _ => by simp,
      (Box.delay 0 k (0 : Fin 1) 0).change (by simp [dec]) (by simp [Tree.count])
        (by simp [Tree.count]) (by simp) (by simp)⟩
  apply build
  · rw [List.length_finRange]
    by_cases h : n = 1
    · simp [h]
    have e := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
    have hd := Nat.clog_pos (b := 2) (by decide) (show 1 < n by omega)
    calc
      _ = 2^(Nat.pred (Nat.clog 2 n))*2 := by
        rw [← pow_succ,Nat.pred_eq_sub_one,Nat.sub_add_cancel hd]
      _ ≤ _ := by omega
  · rw [List.length_finRange]; exact Nat.le_pow_clog (by decide) _

end RegTree

/-- A single registered arithmetic to Boolean conversion modulo a public modulus. -/
abbrev robustA2BQ (n k q : ℕ) : RegisteredConversion n k :=
  (RegTree.root n k q).box.stage.circuit

end Masking.PINIModQ
