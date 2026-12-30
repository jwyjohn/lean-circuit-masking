/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.MaskPrice
import Masking.Explore.PINIConv.FoldStrong
import Masking.Explore.PINIConv.Balanced

/-! Test both directions of the cost comparisons and the scope of the split argument. -/

namespace MaskingTest.Review.P2g

open Masking Masking.PINIConv

private def check (n k : ℕ) : Bool :=
  let c := pairRecB2A n k
  let s := strongPairB2A n k
  let b := piniRecB2A n k
  let j := ksRounds k
  let d := n - 1
  let p := n*d/2
  let w := (d+1)*d/2 - 3
  let g := 14*j*p + (5*j+2)*n + 1
  let a := 20*j*Direct.pairCount d + 7*j*Direct.mass d
  s.size == (if 2 ≤ n then a + g + 2*(d+w) else 0) &&
  s.randCount == 2*j*Direct.pairCount d + 3*j*p + d + w &&
  c.size == 20*j*(Direct.pairCount n+p) + 7*j*(Direct.mass n+n) + 2*n + 3*d + n^2 &&
  c.randCount == 2*j*(Direct.pairCount n+p) + d + p &&
  decide (b.size < c.size) == decide (1 ≤ n) && decide (b.size ≤ c.size) &&
  decide (c.randCount < b.randCount) == decide (5 ≤ n ∨ n = 4 ∧ 4 ≤ k) &&
  decide (b.randCount < c.randCount) == decide (n = 2 ∨ n = 3 ∨ n = 4 ∧ k ≤ 3) &&
  decide (b.size < s.size) == decide (3 ≤ n) && decide (b.size ≤ s.size) &&
  decide (s.randCount < b.randCount) == decide (3 ≤ n) && decide (s.randCount ≤ b.randCount) &&
  (balancedPairA2B n k).size == (strongPairA2B n k).size &&
  (balancedPairA2B n k).randCount == (strongPairA2B n k).randCount

#guard (List.range 7).all fun n => [0,1,2,3,4,5,8].all fun k => check n k

#guard [0,1,2,3,4].all fun n => [0,1,2,4,8].all fun k =>
  let strong := [xorRecA2B n k, recA2B n k, ksCgvA2B n k, cgvA2B n k, strongSparseA2B n k]
  let direct := decide (n ≤ 2 ∨ k = 0)
  let group := if direct then piniRecA2B n k :: sparseRecA2B n k :: strong else strong
  let c := if direct then sparseRecA2B n k else strongSparseA2B n k
  (group.map (·.size)).min? == some (min c.size (cgvA2B n k).size) &&
  (group.map (·.randCount)).min? == some (min c.randCount (cgvA2B n k).randCount)

private def fee (n : ℕ) := (n-2)^2 + 1
private def charge (a b : ℕ) := if a = 3 ∧ b = 1 then 4 else fee (a+b)

example : Rec.treeSum fee 3 + Rec.treeSum fee 1 = 3 ∧
    Rec.treeSum fee 2 + Rec.treeSum fee 2 = 2 ∧
    Rec.treeSum fee 3 + Rec.treeSum fee 1 + charge 3 1 = 7 ∧
    Rec.treeSum fee 2 + Rec.treeSum fee 2 + charge 2 2 = 7 := by decide +kernel

example : Split.Charge charge fee := by
  constructor
  · intro n hn
    rw [charge, ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
  · intro a b ha hb
    rw [charge]
    split
    · obtain ⟨rfl,rfl⟩ := ‹a = 3 ∧ b = 1›
      decide
    omega
  · decide
  · intro i hi
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hi
    simp only [fee, show m+2+1-2 = m+1 by omega, Nat.add_sub_cancel]
    nlinarith

end MaskingTest.Review.P2g
