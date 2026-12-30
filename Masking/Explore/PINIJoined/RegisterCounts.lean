/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.RegisteredPaths
public import Masking.Explore.PINIJoined.GeneralWidths
public import Masking.Explore.PINIMixed.IntervalCosts

/-!
# Common units for the two cost models

The registered tree uses blocks of size n. The unregistered mask
conversion uses a tree of size n minus one. The two pair counts
therefore enter the return and input costs with different weights.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIMixed Pipeline Prefix PINIConv Direct

/-- Short branches of the registered tree. -/
def shortLeaves (n : ℕ) := min n (2^Nat.clog 2 n - n)

/-- Delays of the Boolean inputs and the returned masks in units of one adder. -/
def maskWait (n : ℕ) := n * Nat.clog 2 n + (n-1) * (Nat.clog 2 n + 1)

private theorem root_gates (n k : ℕ) :
    addGates n k = 36*ksRounds k*Product.pairs n + (17*ksRounds k+4)*n := by
  have h := ISW.pairs_count n
  rw [CGV.pairs_length] at h
  rw [addGates, Prefix.gates, Nat.mul_add n, Nat.mul_left_comm n 9, ← h, Product.pairs]
  ring

private theorem tree_counts (n k : ℕ) :
    intervalGates n k = 36*ksRounds k*pairCount n + 17*ksRounds k*mass n +
      (2*ksRounds k+2)*shortLeaves n ∧
    intervalWords n k = 2*ksRounds k*pairCount n := by
  have h := Interval.totals n k
  dsimp only [Interval.lengths, Interval.squares, Interval.waitCost, addDepth] at h
  rw [tree_mass, tree_poly 2 1 0 (fun i => by simp [Rec.pairs])] at h
  unfold shortLeaves
  constructor
  · apply Nat.add_right_cancel (m := ksRounds k * mass n)
    rw [h.1]
    ring
  · apply Nat.add_right_cancel (m := ksRounds k * mass n)
    rw [h.2.2]
    ring

/-- Gate and word counts of the direct adder and the two recursive conversions. -/
theorem registered_accounts (n k : ℕ) :
    let j := ksRounds k
    let q := Product.pairs n
    let c := robustKsAdd n k
    let a := robustRecA2B n k
    let b := robustRecB2A n k
    c.size = 36*j*q + (17*j+4)*n ∧ c.randCount = 2*j*q ∧
    a.size = 36*j*pairCount n + 17*j*mass n + (2*j+2)*shortLeaves n ∧
    a.randCount = 2*j*pairCount n ∧
    b.size = a.size+c.size+n+n^2+4*(n-1)+(2*j+2)*maskWait n ∧
    b.randCount = a.randCount+c.randCount+q+(n-1) := by
  dsimp only
  obtain ⟨g,_,w,_⟩ := robustKsAdd_cost n k
  obtain ⟨ga,_,wa,_⟩ := robustRecA2B_cost n k
  obtain ⟨gb,_,wb,_⟩ := robustRecB2A_cost n k
  rw [g,w,ga,wa,gb,wb]
  refine ⟨root_gates n k,rfl,(tree_counts n k).1,(tree_counts n k).2,?_,?_⟩
  · unfold intervalMaskGates maskWait maskDepth treeDepth addDepth
    ring
  · unfold intervalMaskWords
    ring

/-- Signed gate and word differences for three returns and the mask conversion.
Moving a term across the equality avoids truncated natural subtraction. -/
theorem register_differences (n k : ℕ) (hn : 2 ≤ n) :
    let j := ksRounds k
    let q := Product.pairs n
    let d := n-1
    let f := pairCount n
    let u := 22*j*f + (12*j-2)*mass n + (2*j+2)*shortLeaves n
    let a := robustRecA2B n k
    let b := robustRecB2A n k
    let p := piniRecB2A n k
    a.size+d = (piniRecA2B n k).size+u ∧
    a.size+d = (sparseRecA2B n k).size+leftCount n+u ∧
    a.size+d+2*f = (xorRecA2B n k).size+u ∧
    a.randCount+j*f = (piniRecA2B n k).randCount ∧
    a.randCount+j*f = (sparseRecA2B n k).randCount ∧
    a.randCount+(j+1)*f = (xorRecA2B n k).randCount ∧
    b.size + ((piniRecA2B d k).size + 1 + 2*(d+foldWords d)) =
      p.size + a.size + 22*j*q + (12*j+2)*n + n + n^2 + 4*d + (2*j+2)*maskWait n ∧
    b.randCount + ((piniRecA2B d k).randCount + j*q + foldWords d) =
      p.randCount + a.randCount + q := by
  dsimp only
  obtain ⟨g,w,ga,wa,gb,wb⟩ := registered_accounts n k
  have h := one_le_ksRounds k
  have e : (12*ksRounds k-2)*mass n+2*mass n = 12*ksRounds k*mass n := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  rw [← (piniRecA2B_savings n k).1, ← (piniRecA2B_savings n k).2.2.1,
    (sparseRecA2B_savings n k).2]
  rw [(sparseRecA2B_savings n k).1, piniRecA2B_size_eq, piniRecA2B_randCount_eq,
    piniRecB2A_size_eq n k hn, piniRecB2A_randCount_eq n k hn, Direct.gates_eq,
    gb,wb,g,w,Product.pairs]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ga]
    ring_nf at e ⊢
    omega
  · rw [ga]
    ring_nf at e ⊢
    omega
  · rw [ga]
    ring_nf at e ⊢
    omega
  · rw [wa]; ring
  · rw [wa]; ring
  · rw [wa]; ring
  · ring
  · ring

end Masking.PINIJoined
