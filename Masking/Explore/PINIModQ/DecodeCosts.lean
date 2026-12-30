/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Decode
public import Masking.Explore.PINIModQ.TreeBounds

/-!
# Costs of rounding a residue

For a rotation, count the modular adder and the comparison even when
the public input of the adder is supplied for free. The direct test
uses fewer gates than this cost and than two separate comparisons.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIConv PINIJoined

/-- Combining the high bits saves a refresh and a constant. The cost
of two standalone comparisons alone exceeds the combined gate count. -/
theorem intervalQ_vs_two (n k q : ℕ) :
    let a := geConst n k (lo q)
    let b := geConst n k (hi q)
    let c := intervalQ n k q
    a.size + b.size = c.size + n*(n-1) + 1 ∧
    a.randCount + b.randCount = c.randCount + n*(n-1)/2 := by
  dsimp only
  obtain ⟨ga,wa⟩ := geConst_cost n k (lo q)
  obtain ⟨gb,wb⟩ := geConst_cost n k (hi q)
  obtain ⟨gc,wc⟩ := intervalQ_cost n k q
  have : n ≤ n^2 := Nat.le_self_pow (by decide) _
  rw [ga,gb,gc,wa,wb,wc,Nat.mul_sub n n 1,Nat.mul_one,← pow_two]
  unfold bitRand
  rw [Nat.mul_sub n n 1,Nat.mul_one,← pow_two]
  constructor <;> omega

/-- Compare with rotation by q minus the upper endpoint followed by
the threshold in `decodeBit_rotate`. Public input preparation is free. -/
theorem intervalQ_vs_rotation (n k q : ℕ) :
    let a := addQ n k q
    let b := geConst n k (lo q + (q-hi q))
    let c := intervalQ n k q
    c.size < a.size + b.size ∧
    c.randCount ≤ a.randCount + b.randCount ∧
    (c.randCount < a.randCount + b.randCount ↔ 2 ≤ n) := by
  dsimp only
  obtain ⟨gb,wb⟩ := geConst_cost n k (lo q + (q-hi q))
  obtain ⟨gc,wc⟩ := intervalQ_cost n k q
  rw [gb,wb,gc,wc,addQ,seqCircuit_size,seqCircuit_randCount,(reduceQ_cost n k q).1,
    (reduceQ_cost n k q).2]
  unfold reduceGates bitRand reduceRand selectRand
  have h : 0 < n*(n-1)/2 ↔ 2 ≤ n := by
    constructor
    · intro h
      by_contra! hn
      rw [show n-1 = 0 by omega, Nat.mul_zero] at h
      omega
    · intro h
      have := Nat.mul_le_mul h (show 1 ≤ n-1 by omega)
      omega
  have sq : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have := iswGates_add n
  refine ⟨by omega, by omega, ?_⟩
  by_cases hn : n ≤ 1
  · rw [(compactAdd_cost_small n k (Or.inr hn)).2]
    omega
  omega

/-- Add the interval test to the balanced conversion. Empty sharings cost zero. -/
theorem decodeQ_cost (n k q : ℕ) :
    (decodeQ n k q).size =
      recA2BQGates n k + (if n = 0 then 0 else 2*prefixGates n k + n^2 + n + 3) ∧
    (decodeQ n k q).randCount =
      recA2BQRand n k + (6*ksRounds k-1)*(n*(n-1)/2) := by
  obtain ⟨a,b⟩ := recA2BQ_cost n k q
  by_cases hn : n = 0
  · rw [decodeQ,ite_eq_left hn,ite_eq_left hn,a,b]
    simp [hn]
  obtain ⟨g,w⟩ := intervalQ_cost n k q
  rw [decodeQ,ite_eq_right hn,ite_eq_right hn,seqCircuit_size,seqCircuit_randCount,a,b,g,w,
    bitRand,prefixRand,ksAddRand_eq _ _ (one_le_ksRounds k),← Nat.mul_assoc,← Nat.succ_mul]
  have := one_le_ksRounds k
  rw [show (2*(3*ksRounds k-1)).succ = 6*ksRounds k-1 by omega]
  exact ⟨rfl,rfl⟩

/-- Bounds for the complete program, including zero shares and zero width. -/
theorem decodeQ_le (n k q : ℕ) :
    (decodeQ n k q).size ≤ 57*n^2*(Nat.clog 2 k+1) ∧
    (decodeQ n k q).randCount ≤ 11*n^2*(Nat.clog 2 k+1) := by
  obtain ⟨g,w⟩ := decodeQ_cost n k q
  obtain ⟨a,b⟩ := recA2BQ_cost n k q
  rw [g,w,← a,← b]
  constructor
  · refine (Nat.add_le_add (recA2BQ_size_le n k q)
      (show _ ≤ 19*n^2*(Nat.clog 2 k+1) from ?_)).trans_eq (by ring)
    split
    · exact Nat.zero_le _
    have sq : n ≤ n^2 := Nat.le_self_pow (by decide) _
    refine le_trans ?_ (Nat.mul_le_mul_left _ (ksRounds_le_clog_succ k))
    unfold prefixGates
    rw [Nat.mul_add 2 _ ((ksRounds k-1)*_), Nat.mul_left_comm 2 (ksRounds k-1)]
    have r := rounds_bound (a := 13*n^2+3*n+3) (b := 2*(7*n^2-2*n)) (c := 19*n^2)
      k (by omega) (by omega)
    omega
  · refine (Nat.add_le_add (recA2BQ_randCount_le n k q)
      (show _ ≤ 3*n^2*(Nat.clog 2 k+1) from ?_)).trans_eq (by ring)
    have sq : n*(n-1) ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ 6*ksRounds k*(n*(n-1)/2) := Nat.mul_le_mul_right _ (by omega)
      _ = 6*(n*(n-1)/2)*ksRounds k := Nat.mul_right_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul (by omega) (ksRounds_le_clog_succ k)

end Masking.PINIModQ
