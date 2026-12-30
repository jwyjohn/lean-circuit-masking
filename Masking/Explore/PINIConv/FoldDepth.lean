/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.FoldStrong

/-!
# Exact depth of the balanced final refresh
-/

@[expose] public section

namespace Masking.PINIConv

open UnitDepth

namespace FoldTree

open Depth (Rows Env)
open PINIMixed.Pipeline.Product (pairs slot)

variable {m k : ℕ}

/-- Restrict through a balanced refresh row. -/
instance (i : Fin (m+1)) : Back (row (k := k) i) := by unfold row; infer_instance

private theorem peak {α : Type} (xs : List α) (f : α → ℕ) (d : ℕ) (h : xs ≠ []) :
    xs.foldr (fun i z => max (max (f i) d+1) z) 0 =
      max (xs.foldr (fun i z => max (f i) z) 0) d + 1 := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.foldr_cons,List.foldr_cons]
    by_cases hx : xs = []
    · simp [hx]
    rw [ih hx]
    omega

private theorem share_map (m : ℕ) :
    (List.finRange (m+1)).map (fun i : Fin (m+1) => shareId (m+1) 0 i) = shareIds (m+1) 0 := by
  apply List.ext_getElem <;> simp [shareIds]

/-- The balanced refresh adds a single XOR after both arguments are ready. -/
theorem cert (hm : 0 < m) (k a : ℕ) :
    Cert (circuit m k) a (max a (Nat.clog 2 m)+1) (max a (Nat.clog 2 m)+1) := by
  apply certify (valid hm k).1
  intro e he h
  let d := Nat.clog 2 m
  let w := fun i : Fin (m+1) => shareId (m+1) 0 i
  have step (i : Fin (m+1)) (hi : i ∈ List.finRange (m+1)) :
      Check e (max a d+1) (row i) (fun u => max (e.v (w i)) d+1 ≤ e.v u ∧
        e.v u ≤ max a d+1) := by
    have hu : e.v (w i) ≤ a := h.le (by rw [← share_map]; exact List.mem_map_of_mem hi)
    have hr : ∀ j ∈ ids i, e.v j = 0 := by
      intro j hj
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hj
      apply e.rand
      · rw [he]
        exact Nat.add_le_add_left (Nat.zero_le _) _
      exact Nat.add_lt_add_left (slot i (col i l) (ne i l)).isLt _
    unfold row
    refine (depth e m hm _ (by simp [ids]) hr (by unfold d; omega)).bind fun b hb => ?_
    change e.v b = d at hb
    exact (UnitDepth.xor e (w i) b (d := max a d+1) (by omega)).post fun _ hz => by omega
  have q := tabulate e _ row _ step
  have l : (List.finRange (m+1)).foldr (fun i z => max (e.v (w i)) z) 0 = a := by
    rw [← Depth.peak_map (f := w),show (List.finRange (m+1)).map w = _ from share_map m,h.eq]
  rw [peak _ (fun i => e.v (w i)) d (by simp [List.finRange]),l,List.length_finRange] at q
  unfold body
  have reserve : Check e (max a d+1) (freshRands (randId 1 (m+1) 0) (pairs (m+1)))
      (fun _ => True) :=
    fun s h => ⟨Back.old e s h,le_rfl,fun _ i j => absurd i (not_le_of_gt j),trivial⟩
  exact reserve.bind fun _ _ => q.bind fun ys r => ret ⟨ys,rfl,r⟩

end FoldTree

/-- Every port occurs in the balanced conversion. -/
theorem balancedPairA2B_valid (n k : ℕ) :
    (balancedPairA2B n k).WellFormed ∧ (balancedPairA2B n k).Complete := by
  match n with
  | 0 | 1 => exact pairRecA2B_valid _ _
  | m+2 =>
    rw [balancedPairA2B]
    exact ⟨seqCircuit_wellFormed _ _ _ (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _
      (FoldTree.valid (Nat.succ_pos m) k).1),
      PINIJoined.seqCircuit_complete _ _ _ (pairRecA2B_valid _ _).2⟩

/-- Security for private arithmetic input shares. -/
theorem balancedPairA2B_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((balancedPairA2B (n+1) k).toGadget (wordInterp k))
      (addEncoding (n+1) (BitVec k)) n :=
  (balancedPairA2B_isPINI _ _ n).isNI.isProbingSecure (addEncoding_isPrivate _ _)

/-- Exact depth as a function of the incoming output peak and the previous gate maximum. -/
theorem balancedPairA2B_depth (n k : ℕ) (hn : 2 ≤ n) :
    let p := pairRecA2B n k
    (balancedPairA2B n k).depth (fun _ => 1) =
      max (p.depth (fun _ => 1)) (max (outPeak p) (Nat.clog 2 (n-1))+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only
  rw [balancedPairA2B]
  exact after _ _ _ (readsRands_build _ _ _ _ _ _) ((le_max_left _ _).trans (Nat.le_succ _))
    (FoldTree.cert (Nat.succ_pos m) _ _)

/-- Balancing never increases unit depth. The condition for strict gain includes unused gates. -/
theorem balancedPairA2B_vs_strong (n k : ℕ) (hn : 2 ≤ n) :
    let p := pairRecA2B n k
    let b := (balancedPairA2B n k).depth (fun _ => 1)
    let s := (strongPairA2B n k).depth (fun _ => 1)
    b ≤ s ∧ (b < s ↔ 3 ≤ n ∧
      max (p.depth (fun _ => 1)) (Nat.clog 2 (n-1)+1) < outPeak p + (n-1)) := by
  dsimp only
  rw [balancedPairA2B_depth n k hn,(pair_comparison n k (by omega)).1]
  have l : Nat.clog 2 (n-1) ≤ n-1-1 := Nat.clog_le_of_le_pow (by
    have := Nat.lt_two_pow_self (n := n-1-1)
    omega)
  generalize (pairRecA2B n k).depth (fun _ => 1) = u
  generalize outPeak (pairRecA2B n k) = v
  omega

end Masking.PINIConv
