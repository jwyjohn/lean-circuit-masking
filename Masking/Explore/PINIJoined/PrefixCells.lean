/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIJoined.CompactComparison
public import Masking.Explore.PINIMixed.Sums

/-!
# Prefix addition in Boolean networks

Both adders have complete circuit layouts. The network theorems give
the same costs and security order for a single circuit.
-/

@[expose] public section

namespace Masking.PINIJoined

open PINIMixed

variable {r : ℕ}

/-- Gate count of the compact adder, including the share-wise branch. -/
def compactGates (n k : ℕ) : ℕ :=
  if k ≤ 1 ∨ n ≤ 1 then n else 7 * n ^ 2 + (ksRounds k - 1) * (7 * n ^ 2 - 2 * n)

/-- Gate count using the prefix adder with the full product in each round. -/
def ksPiniGates (n k : ℕ) : ℕ :=
  if k ≤ 1 ∨ n ≤ 1 then n else 7 * n ^ 2 + 2 + (ksRounds k - 1) * (9 * n ^ 2 - 3 * n)

/-- Both direct prefix adders allocate the same number of words. -/
def prefixAddWords (n k : ℕ) : ℕ :=
  if k ≤ 1 ∨ n ≤ 1 then 0 else 3 * ksRounds k * (n * (n - 1) / 2)

/-- The compact costs agree with the circuit at all parameters. -/
theorem compact_cost (n k : ℕ) :
    (compactAdd n k).size = compactGates n k ∧
    (compactAdd n k).randCount = prefixAddWords n k := by
  unfold compactGates prefixAddWords
  split
  next h => exact compactAdd_cost_small n k h
  exact compactAdd_cost n k (by omega) (by omega)

/-- The prefix costs agree with the circuit at all parameters. -/
theorem ksPini_cost (n k : ℕ) :
    (ksPiniAdd n k).size = ksPiniGates n k ∧
    (ksPiniAdd n k).randCount = prefixAddWords n k := by
  unfold ksPiniGates prefixAddWords
  split
  next h => exact ksPiniAdd_cost_small n k h
  exact ksPiniAdd_cost n k (by omega) (by omega)

/-- The compact circuit gives a verified Boolean addition cell at each order. -/
theorem compactAdd_cell (n k t : ℕ) : (directCell (compactAdd n k)).Verified t :=
  directCell_verified (compactAdd_wellFormed n k) (compactAdd_complete n k)
    (compactAdd_implements n k) (compactAdd_isPINI n k t)

/-- The full prefix circuit gives a verified Boolean addition cell at each order. -/
theorem ksPiniAdd_cell (n k t : ℕ) : (directCell (ksPiniAdd n k)).Verified t :=
  directCell_verified (ksPiniAdd_wellFormed n k) (ksPiniAdd_complete n k)
    (ksPiniAdd_implements n k) (ksPiniAdd_isPINI n k t)

/-- Exact costs and security of ARX rounds with compact addition. -/
theorem compactRounds (n k a b : ℕ) (key : ℕ → Fin r) (m t : ℕ) :
    let S := directRounds (compactAdd n k) a b key m
    S.net.Performs S.out t (m * (compactGates n k + 8 * n)) (m * prefixAddWords n k)
      (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) := by
  rw [← (compact_cost n k).1, ← (compact_cost n k).2]
  exact directRounds_performs _ a b key m (compactAdd_cell n k t)

/-- Exact costs and security of ARX rounds with the full prefix adder. -/
theorem ksPiniRounds (n k a b : ℕ) (key : ℕ → Fin r) (m t : ℕ) :
    let S := directRounds (ksPiniAdd n k) a b key m
    S.net.Performs S.out t (m * (ksPiniGates n k + 8 * n)) (m * prefixAddWords n k)
      (fun s i => if i = 0 then (arxState a b key s m).1 else (arxState a b key s m).2) := by
  rw [← (ksPini_cost n k).1, ← (ksPini_cost n k).2]
  exact directRounds_performs _ a b key m (ksPiniAdd_cell n k t)

/-- A sum of `m + 1` inputs uses exactly `m` compact additions. -/
theorem compactSum (n k m t : ℕ) :
    let S := directSum (compactAdd n k) m
    S.net.Performs S.out t (m * compactGates n k) (m * prefixAddWords n k)
      (fun s _ => ∑ i, s i) := by
  rw [← (compact_cost n k).1, ← (compact_cost n k).2]
  exact directSum_performs (compactAdd_cell n k t) m

/-- A sum of `m + 1` inputs uses exactly `m` full prefix additions. -/
theorem ksPiniSum (n k m t : ℕ) :
    let S := directSum (ksPiniAdd n k) m
    S.net.Performs S.out t (m * ksPiniGates n k) (m * prefixAddWords n k)
      (fun s _ => ∑ i, s i) := by
  rw [← (ksPini_cost n k).1, ← (ksPini_cost n k).2]
  exact directSum_performs (ksPiniAdd_cell n k t) m

end Masking.PINIJoined
