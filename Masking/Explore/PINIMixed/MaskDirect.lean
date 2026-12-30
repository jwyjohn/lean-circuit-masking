/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.IntervalDirect

/-!
# Strict comparisons for the registered conversions

The extra mask leaf costs random words at small share counts. From
five shares on, the cheaper registered products always offset it.
-/

@[expose] public section

namespace Masking.PINIMixed
open PINIConv PINIConv.Direct Pipeline Interval
open Pipeline.Product (pairs)

/-- Extra combinational gates. The direct conversion bypasses every
operation below two shares. -/
def directMaskExtra (n k : ℕ) :=
  let j := ksRounds k
  if n < 2 then 7*j*n + 3*n else
    6*j*(pairCount n + pairs n) + 2*(j-1)*(mass n+n) +
    14*j*(pairCount n - pairCount (n-1)) + (5*j+2)*(mass n - mass (n-1)) +
    3*n + 2*min (pairs n) 3

private theorem extra_pos (n k : ℕ) : 3*n ≤ directMaskExtra n k := by
  unfold directMaskExtra
  dsimp only
  split <;> omega

private theorem smallB (n k : ℕ) (hn : n < 2) :
    (piniRecB2A n k).size = 0 ∧ (piniRecB2A n k).randCount = 0 ∧
    (robustRecB2A n k).size = (robustRecB2A n k).regCount + (7*ksRounds k*n+3*n) ∧
    (robustRecB2A n k).randCount = 0 := by
  obtain ⟨g,r,w⟩ := countsB n k
  rw [piniRecB2A_size,piniRecB2A_randCount,piniRecB2AGates,piniRecB2ARand,g,r,w]
  interval_cases n <;> norm_num [show pairCount 0 = 0 by decide,show pairCount 1 = 0 by decide,
    show mass 0 = 0 by decide, show mass 1 = 0 by decide,pairs]
  ring

/-- Exact gate difference and a word balance valid also when the
registered implementation spends more random words. -/
theorem robustRecB2A_direct_overhead (n k : ℕ) :
    let c := robustRecB2A n k
    let b := piniRecB2A n k
    let p := pairs n
    c.size = b.size + c.regCount + directMaskExtra n k ∧
    c.randCount + 3*ksRounds k*(pairCount (n-1)+p) =
      b.randCount + 2*ksRounds k*(pairCount n+p) + min p 3 := by
  dsimp only
  by_cases hn : n < 2
  · obtain ⟨x,y,g,w⟩ := smallB n k hn
    rw [x,y,g,w,directMaskExtra,ite_eq_left hn]
    interval_cases n <;> simp [pairs,show pairCount 0 = 0 by decide,
      show pairCount 1 = 0 by decide]
  obtain ⟨g,r,w⟩ := countsB n k
  obtain ⟨a,b⟩ := directB n k (by omega)
  obtain ⟨hf,_,hm⟩ := prev n
  have e : n^2 = 2*pairs n + n := (Rec.pairs n).symm
  have hm' : (ksRounds k-1)*(mass n+n) + (mass n+n) = ksRounds k*(mass n+n) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (one_le_ksRounds k)]
  have fx := Nat.mul_le_mul_left (14*ksRounds k) hf
  have mx := Nat.mul_le_mul_left (5*ksRounds k+2) hm
  rw [g,r,w,a,b,directMaskExtra,ite_eq_right hn,e,Nat.mul_sub (14*ksRounds k),
    Nat.mul_sub (5*ksRounds k+2)]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *
  omega

private theorem gap (n : ℕ) (hn : 5 ≤ n) :
    2*(pairCount n + pairs n)+4 ≤ 3*(pairCount (n-1)+pairs n) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [Nat.add_sub_cancel]
  by_cases hd : d = 4
  · subst d
    decide
  have h₁ := pair_step d
  have h₂ : pairs d ≤ pairCount d := root_le d (by omega)
  have h₃ : 2*pairs d + d = d^2 := Rec.pairs d
  have h₄ : 2*pairs (d+1) + (d+1) = (d+1)^2 := Rec.pairs (d+1)
  have h₅ : 5*d ≤ d^2 := by rw [pow_two]; exact Nat.mul_le_mul_right d (by omega)
  rw [show (d+1)^2 = d^2+2*d+1 by ring] at h₄
  omega

private theorem rounds (k : ℕ) : ksRounds k = 1 ↔ k ≤ 3 := by
  constructor
  · intro h
    have := le_two_pow_ksRounds k
    rw [h] at this
    omega
  intro h
  interval_cases k <;> decide

private theorem wordsB (n k : ℕ) :
    let c := robustRecB2A n k
    let b := piniRecB2A n k
    (c.randCount < b.randCount ↔ 5 ≤ n ∨ n = 4 ∧ 4 ≤ k) ∧
    (b.randCount < c.randCount ↔ n = 2 ∨ n = 3 ∨ n = 4 ∧ k ≤ 3) := by
  dsimp only
  have h := (robustRecB2A_direct_overhead n k).2
  have j := one_le_ksRounds k
  by_cases hn : 5 ≤ n
  · have t := Nat.mul_le_mul_left (ksRounds k) (gap n hn)
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm (ksRounds k) 3,
      ← Nat.mul_assoc,← Nat.mul_assoc 3] at t
    omega
  have := rounds k
  interval_cases n <;> norm_num [pairs,show pairCount 0 = 0 by decide,
    show pairCount 1 = 0 by decide,show pairCount 2 = 1 by decide,
    show pairCount 3 = 4 by decide,show pairCount 4 = 8 by decide] at h ⊢ <;> omega

/-- Exact strict comparisons in both directions, including the change
of the word comparison at four shares and width four. -/
theorem robustRecB2A_vs_direct (n k : ℕ) :
    let c := robustRecB2A n k
    let b := piniRecB2A n k
    (b.size < c.size ↔ 1 ≤ n) ∧ (c.size < b.size ↔ False) ∧
    (c.randCount < b.randCount ↔ 5 ≤ n ∨ n = 4 ∧ 4 ≤ k) ∧
    (b.randCount < c.randCount ↔ n = 2 ∨ n = 3 ∨ n = 4 ∧ k ≤ 3) := by
  refine ⟨?_,?_,wordsB n k⟩
  · by_cases h : n = 0
    · subst n
      rw [(countsB 0 k).1]
      simp [pairs,delaysB,short,show mass 0 = 0 by decide,show pairCount 0 = 0 by decide]
    have := (robustRecB2A_direct_overhead n k).1
    have := extra_pos n k
    omega
  have := (robustRecB2A_direct_overhead n k).1
  apply iff_false_intro
  omega

/-- None of the four A2B comparisons can reverse. -/
theorem robustRecA2B_vs_direct_reverse (n k : ℕ) :
    let c := robustRecA2B n k
    let a := piniRecA2B n k
    let s := sparseRecA2B n k
    (c.size < a.size ↔ False) ∧ (c.size < s.size ↔ False) ∧
    (a.randCount < c.randCount ↔ False) ∧ (s.randCount < c.randCount ↔ False) := by
  have h := robustRecA2B_direct_overhead n k
  dsimp only at h ⊢
  simp only [iff_false]
  omega

end Masking.PINIMixed
