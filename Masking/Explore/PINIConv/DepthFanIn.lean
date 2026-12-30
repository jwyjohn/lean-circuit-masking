/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.StrongCsa

/-!
# Fan-in bounds for word-program depth

The support of a wire is the set of input share positions that can affect
the wire. A word operation has fan-in at most two. The support cardinality
therefore grows by at most a factor of two at each unit-depth gate.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

private theorem pow_add_max (a b : ℕ) :
    2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h]
    exact (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) h) _).trans_eq
      (by rw [pow_succ]; omega)
  · have h' : b ≤ a := by omega
    rw [max_eq_left h']
    exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) h') _).trans_eq
      (by rw [pow_succ]; omega)

/-! The next theorem is the induction invariant used by the public bounds. -/
private theorem support_card_le_depth_aux {k n g : ℕ}
    (p : Program (wordSignature k) n g) (w : Wire n g) :
    (p.wireSupport w).card ≤ 2 ^ p.wireDepths w := by
  induction p with
  | empty =>
    cases w with
    | input => simp
    | gate j => exact Fin.elim0 j
  | @gate g p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      rw [Program.wireSupport_gate_castSucc, Program.wireDepths_gate_castSucc]
      exact ih w
    | last =>
      rw [Program.wireSupport_gate_last]
      rw [Program.wireDepths_gateWire, Program.depths_gate_last]
      rcases line with ⟨op,args⟩
      cases op with
      | const value => simp [Line.inputSupport, Line.depth]
      | not | neg | shl | shr =>
        have hcard := Finset.card_biUnion_le
          (s := (Finset.univ : Finset (Fin 1)))
          (t := fun i => p.wireSupport (args i))
        have harg (i : Fin 1) :
            (p.wireSupport (args i)).card ≤ 2 ^ p.wireDepths (args i) := ih _
        simp only [Line.depth, Fin.foldl_succ, Fin.foldl_zero]
        exact hcard.trans (by
          have h := harg (0 : Fin 1)
          exact h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      | xor | and | or | add | sub =>
        have hcard := Finset.card_biUnion_le
          (s := (Finset.univ : Finset (Fin 2)))
          (t := fun i => p.wireSupport (args i))
        have harg (i : Fin 2) :
            (p.wireSupport (args i)).card ≤ 2 ^ p.wireDepths (args i) := ih _
        have hsum : (∑ i : Fin 2, (p.wireSupport (args i)).card) ≤
            ∑ i : Fin 2, 2 ^ p.wireDepths (args i) :=
          Finset.sum_le_sum fun i _ => harg i
        exact hcard.trans (hsum.trans (by
          have h := pow_add_max (p.wireDepths (args 0)) (p.wireDepths (args 1))
          simpa [Line.depth, Fin.foldl_succ, Fin.foldl_zero, Nat.succ_eq_add_one,
            Nat.max_comm, Nat.max_left_comm, Nat.max_assoc] using h))

/-- The input support of a wire has cardinality at most two to its unit depth. -/
theorem wireSupport_card_le_pow_depth {k n g : ℕ}
    (p : Program (wordSignature k) n g) (w : Wire n g) :
    (p.wireSupport w).card ≤ 2 ^ p.wireDepths w :=
  support_card_le_depth_aux p w

/-- The binary logarithm of a nonempty or empty support is bounded by its depth. -/
theorem clog_wireSupport_card_le_depth {k n g : ℕ}
    (p : Program (wordSignature k) n g) (w : Wire n g) :
    Nat.clog 2 (p.wireSupport w).card ≤ p.wireDepths w := by
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (wireSupport_card_le_pow_depth p w)

private theorem wireDepths_le_unitDepth {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (w : Wire n g) :
    p.wireDepths w ≤ weightedDepth p (fun _ => 1) := by
  cases w with
  | input => exact Nat.zero_le _
  | gate j =>
    exact Finset.le_sup (f := gateDepths p (fun _ => 1)) (Finset.mem_univ j)

/-- Every designated output of a word circuit obeys the fan-in depth bound. -/
theorem circuit_output_clog_support_le_depth {ι κ : Type*} {nI nO k : ℕ}
    [Fintype κ] (c : MaskedCircuit (wordSignature k) ι κ nI nO)
    (o : κ) (j : Fin nO) (w : Wire c.inputCount c.size)
    (_h : c.out o j = some w) :
    Nat.clog 2 (c.program.wireSupport w).card ≤ c.depth (fun _ => 1) := by
  exact (clog_wireSupport_card_le_depth c.program w).trans
    (by exact wireDepths_le_unitDepth c.program w)

/-- A word circuit with an output support of size at least `m` has this depth. -/
theorem depth_ge_clog_of_output_support {ι κ : Type*} {nI nO k m : ℕ}
    [Fintype κ] (c : MaskedCircuit (wordSignature k) ι κ nI nO)
    (o : κ) (j : Fin nO) (w : Wire c.inputCount c.size)
    (hout : c.out o j = some w) (hm : m ≤ (c.program.wireSupport w).card) :
    Nat.clog 2 m ≤ c.depth (fun _ => 1) := by
  exact (Nat.clog_mono_right 2 hm).trans
    (circuit_output_clog_support_le_depth c o j w hout)

end Masking.PINIConv
