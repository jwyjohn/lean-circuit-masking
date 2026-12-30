/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.TreeOrders
public import Masking.Explore.PINIConv.MaskPrice
public import Masking.Explore.PINIConv.PairB2A
public import Masking.Explore.PINIMixed.CarryComparison

/-!
# Width sets for conversion trees

The constant and the rate depend only on the share count. A separate
deduction records omitted gates without truncated subtraction.
-/

@[expose] public section

namespace Masking.PINIJoined
open PINIConv PINIMixed Direct Pipeline.CSA

/-- A constant, a charge per prefix round and a fixed deduction. -/
structure RoundCost where
  /-- Fixed charge. -/
  fixed : ℕ
  /-- Charge per round. -/
  rate : ℕ
  /-- Fixed saving. -/
  saving : ℕ

/-- Exact evaluation without natural subtraction. -/
def RoundCost.Matches (p : RoundCost) (k v : ℕ) : Prop :=
  v + p.saving = p.fixed + ksRounds k * p.rate

/-- A width threshold in either direction, including equal slopes. -/
def RoundCost.cheaper (p q : RoundCost) (k : ℕ) : Prop :=
  let a := p.fixed + q.saving
  let b := q.fixed + p.saving
  if p.rate ≤ q.rate then wins a b (q.rate-p.rate) k
  else ¬ wins b (a+1) (p.rate-q.rate) k

/-- The threshold uses only the two coefficient triples. -/
theorem RoundCost.lt_iff {p q : RoundCost} {k a b : ℕ}
    (ha : p.Matches k a) (hb : q.Matches k b) : a < b ↔ p.cheaper q k := by
  unfold Matches at ha hb
  unfold cheaper
  dsimp only
  split
  next h =>
    rw [wins_iff,Nat.mul_sub]
    have := Nat.mul_le_mul_left (ksRounds k) h
    omega
  next h =>
    rw [wins_iff,Nat.mul_sub]
    have := Nat.mul_le_mul_left (ksRounds k) (le_of_not_ge h)
    omega

/-- The six return trees and three mask trees. -/
inductive TreeKind where
  /-- Direct A2B. -/
  | direct
  /-- Direct A2B with omitted zero operands. -/
  | sparse
  /-- Refreshed sparse A2B. -/
  | strongSparse
  /-- Interval A2B. -/
  | pair
  /-- Refreshed interval A2B. -/
  | strongPair
  /-- Interval A2B with a balanced refresh. -/
  | balanced
  /-- Direct B2A. -/
  | mask
  /-- Erased interval B2A. -/
  | pairMask
  /-- Strong B2A with an interval child. -/
  | strongMask

namespace TreeKind

/-- Circuit indexed by the comparison. -/
def circuit (i : TreeKind) (n k : ℕ) : Rec.Circuit n k :=
  match i with
  | direct => piniRecA2B n k
  | sparse => sparseRecA2B n k
  | strongSparse => strongSparseA2B n k
  | pair => pairRecA2B n k
  | strongPair => strongPairA2B n k
  | balanced => balancedPairA2B n k
  | mask => piniRecB2A n k
  | pairMask => pairRecB2A n k
  | strongMask => strongPairB2A n k

/-- Gate coefficients, independent of width. -/
def gates (i : TreeKind) (n : ℕ) : RoundCost :=
  let d := n-1
  let p := n*d/2
  let f := pairCount n
  let h := mass n
  let b := 2*h+d
  let r := 14*f+5*h
  let z := 2*n+1+2*(d+foldWords d)
  match i with
  | direct => ⟨b,r,0⟩
  | sparse => ⟨b,r,leftCount n⟩
  | strongSparse => ⟨b+n*d,r,leftCount n⟩
  | pair => ⟨0,20*f+7*h,0⟩
  | strongPair | balanced => ⟨n*d,20*f+7*h,0⟩
  | mask => if 2 ≤ n then
      ⟨2*mass d+(d-1)+z,14*(pairCount d+p)+5*(mass d+n),0⟩ else ⟨0,0,0⟩
  | pairMask => ⟨2*n+3*d+n^2,20*(f+p)+7*(h+n),0⟩
  | strongMask => if 2 ≤ n then
      ⟨z,20*pairCount d+7*mass d+14*p+5*n,0⟩ else ⟨0,0,0⟩

/-- Tape coefficients, independent of width. -/
def words (i : TreeKind) (n : ℕ) : RoundCost :=
  let d := n-1
  let p := n*d/2
  let f := pairCount n
  match i with
  | direct | sparse => ⟨0,3*f,0⟩
  | strongSparse => ⟨p,3*f,0⟩
  | pair => ⟨0,2*f,0⟩
  | strongPair | balanced => ⟨p,2*f,0⟩
  | mask => ⟨d+foldWords d,3*(pairCount d+p),0⟩
  | pairMask => ⟨d+p,2*(f+p),0⟩
  | strongMask => ⟨d+foldWords d,2*pairCount d+3*p,0⟩

private theorem sparse_cost (n k : ℕ) :
    (sparseRecA2B n k).size + leftCount n =
      2*mass n+(n-1)+ksRounds k*(14*pairCount n+5*mass n) := by
  rw [(sparseRecA2B_savings n k).1,piniRecA2B_size_eq]
  ring

/-- The actual counts realize both coefficient triples. -/
theorem matches_cost (i : TreeKind) (n k : ℕ) :
    (i.gates n).Matches k (i.circuit n k).size ∧
    (i.words n).Matches k (i.circuit n k).randCount := by
  cases i <;> simp only [circuit,gates,words,RoundCost.Matches,Nat.add_zero]
  · rw [piniRecA2B_size_eq,piniRecA2B_randCount_eq]
    constructor <;> ring
  · refine ⟨sparse_cost n k,?_⟩
    rw [(sparseRecA2B_savings n k).2,piniRecA2B_randCount_eq]
    ring
  · rw [(strongSparseA2B_cost n k).1,(strongSparseA2B_cost n k).2,
      (sparseRecA2B_savings n k).2,piniRecA2B_randCount_eq]
    exact ⟨by have := sparse_cost n k; omega,by ring⟩
  · rw [(pairRecA2B_cost n k).1,(pairRecA2B_cost n k).2]
    constructor <;> ring
  · rw [(strongPairA2B_cost n k).1,(strongPairA2B_cost n k).2]
    constructor <;> ring
  · rw [(balancedPairA2B_cost n k).1,(balancedPairA2B_cost n k).2,
      (strongPairA2B_cost n k).1,(strongPairA2B_cost n k).2]
    constructor <;> ring
  · by_cases h : 2 ≤ n
    · rw [ite_eq_left h,piniRecB2A_size_eq n k h,piniRecB2A_randCount_eq n k h,
        piniRecA2B_size_eq,piniRecA2B_randCount_eq,Direct.gates_eq]
      constructor <;> ring
    rw [piniRecB2A_size,piniRecB2AGates,piniRecB2A_randCount,piniRecB2ARand]
    simp [h,show n-1 = 0 by omega,show pairCount 0 = 0 by decide,foldWords]
  · rw [(pairRecB2A_cost n k).1,(pairRecB2A_cost n k).2]
    constructor <;> ring
  · obtain ⟨a,b⟩ := strongPairB2A_cost n k
    rw [a,b,(pairRecA2B_cost _ _).2]
    constructor
    · split
      · rw [(pairRecA2B_cost _ _).1,Direct.gates_eq]
        ring
      simp
    ring

end TreeKind

/-- Exact width sets for both resources and every ordered pair of trees. -/
theorem tree_widths (i j : TreeKind) (n k : ℕ) :
    ((i.circuit n k).size < (j.circuit n k).size ↔ (i.gates n).cheaper (j.gates n) k) ∧
    ((i.circuit n k).randCount < (j.circuit n k).randCount ↔
      (i.words n).cheaper (j.words n) k) :=
  ⟨RoundCost.lt_iff (i.matches_cost n k).1 (j.matches_cost n k).1,
    RoundCost.lt_iff (i.matches_cost n k).2 (j.matches_cost n k).2⟩

end Masking.PINIJoined
