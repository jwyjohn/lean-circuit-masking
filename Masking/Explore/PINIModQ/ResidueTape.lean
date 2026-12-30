/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.B2A

/-!
# Boolean to arithmetic conversion with independent uniform residues

The extraction wires keep their word values. Each wire of the modular
circuit is encoded as a word. Both operations preserve the simulation.
This gadget uses the tape of the actual modular circuit.
-/

@[expose] public section

namespace Masking.PINIModQ

open BCZ

/-- Each output contains the low `k` bits of its residue representative.
For `0 < q ≤ 2 ^ k` this is the full representative. -/
theorem residueB2A_output (n k q : ℕ) (x : Fin 1 → Words n k)
    (ρ : ResidueTape n k q) (i : Fin 1) (j : Fin n) :
    (residueB2A n k q).output x ρ i j =
      residueWord k (toResidue ((secB2AWord n k q).output (fun _ l => .inl (x 0 l)) ρ i j)) :=
  rfl

/-- Conversion with uniform residue ports is exact for each tape and every word input. -/
theorem residueB2A_converts (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) (hw : q ≤ 2 ^ k) :
    Converts q (residueB2A n k q) := by
  intro x ρ
  constructor
  · intro j
    rw [residueB2A_output, residueWord_toNat hw]
    exact ZMod.val_lt _
  · simp only [residueB2A_output, residueWord_toNat hw, ZMod.natCast_zmod_val]
    exact secB2AWord_correct n k q hk (x 0) ρ

/-- For canonical Boolean secrets the word decoder recovers that secret exactly. -/
theorem residueB2A_correct (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) (hw : q ≤ 2 ^ k)
    (x : Fin 1 → Words n k) (ρ : ResidueTape n k q) (i : Fin 1)
    (hx : (xorSum (x 0)).toNat < q) :
    ResidueShares q ((residueB2A n k q).output x ρ i) ∧
      (residueEncoding n k q).decode ((residueB2A n k q).output x ρ i) = xorSum (x 0) :=
  ⟨((residueB2A_converts n k q hk hw).toNat x ρ i).1,
    (residueB2A_converts n k q hk hw).decode x ρ i hx⟩

/-- Embedding each input share and applying a fixed map to each wire preserves SNI. -/
theorem residueB2A_isSNI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsSNI (residueB2A n k q) (n - 1) := by
  intro P O h
  obtain ⟨S, hs, sim⟩ := secB2AWord_isSNI n k q hk P O h
  refine ⟨S, hs, fun x y hxy => ?_⟩
  exact (sim (fun i j => .inl (x i j)) (fun i j => .inl (y i j))
    (fun i j hj => congrArg Sum.inl (hxy i j hj))).comp
      (fun obs w => Sum.elim id (residueWord k) (obs w))

/-- PINI at each order with a uniform residue tape. -/
theorem residueB2A_isPINI (n k q t : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsPINI (residueB2A n k q) t := (residueB2A_isSNI n k q hk).isPINI_each_order t

/-- Probing security for uniform Boolean inputs at every secret. -/
theorem residueB2A_isProbingSecure (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsProbingSecure (residueB2A (n + 1) k q) (xorEncoding (n + 1) k) n :=
  (residueB2A_isSNI (n + 1) k q hk).isProbingSecure (xorEncoding_isPrivate n k)

/-- Every fixed input gives the exact uniform distribution on its canonical sharings. -/
theorem residueB2A_uniform (n k q : ℕ) [NeZero q] (hn : 0 < n)
    (hk : 1 ≤ k) (hw : q ≤ 2 ^ k) (x : Fin 1 → Words n k) :
    CanonicalOutput (residueB2A n k q) x ((xorSum (x 0)).toNat : ZMod q) :=
  (residueB2A_converts n k q hk hw).uniform hn hw (residueB2A_isSNI n k q hk) x

/-- At each admissible word modulus the two tape models give the same output law. -/
theorem b2aQ_sameDist_residueB2A (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) (hd : q ∣ 2 ^ k)
    (x : Fin 1 → Words (n + 1) k) :
    SameDist (fun ρ => ((b2aQ (n + 1) k q).toGadget (wordInterp k)).output x ρ 0)
      (fun r => (residueB2A (n + 1) k q).output x r 0) := by
  have hw := Nat.le_of_dvd (by positivity) hd
  have := canonical_nonempty n hw ((xorSum (x 0)).toNat : ZMod q)
  exact (b2aQ_uniform _ _ _ (by omega) hd x).trans
    (residueB2A_uniform _ _ _ (by omega) hk hw x).symm

/-- Exact sampler criterion for the random ports of the modular circuit. -/
theorem residueTape_iff (n k q w : ℕ) [NeZero q] :
    (∃ f : Words w k → ResidueTape n k q, IsUniform f) ↔
      q ^ (k * (n * (n - 1))) ∣ 2 ^ (k * w) :=
  residue_sampler_iff k w q _

end Masking.PINIModQ
