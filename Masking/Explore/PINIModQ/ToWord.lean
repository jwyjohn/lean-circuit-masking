/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.B2A
public import Masking.Explore.PINIModQ.TreeBounds
public import Masking.Explore.PINIConv.RecB2ACost

/-!
# A quadratic conversion from arithmetic residues to word addition

The two balanced programs use disjoint sections of the same word tape.
The Boolean sharing between them stays internal to the circuit.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv

/-- Change an additive sharing modulo `q` to an additive sharing modulo `2^k`. -/
def toWord (n k q : ℕ) : Rec.Circuit n k :=
  seqCircuit (recB2A n k) (recA2BQ n k q) (recA2BQ_wellFormed n k q)

/-- The combined program has valid outputs and complete input ports. -/
theorem toWord_valid (n k q : ℕ) :
    (toWord n k q).WellFormed ∧ (toWord n k q).Complete :=
  ⟨seqCircuit_wellFormed _ _ _ (recB2A_wellFormed n k),
    PINIJoined.seqCircuit_complete _ _ _ (recA2BQ_complete n k q)⟩

/-- For `0 < q`, `2*q ≤ 2^k` and every share below `q`, each tape gives
the canonical remainder as the sum in the word ring. -/
theorem toWord_toNat (n k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (x : Fin 1 → Words n k) (r : Words (toWord n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (∑ j, ((toWord n k q).toGadget (wordInterp k)).output x r i j).toNat =
      (∑ j, (x 0 j).toNat) % q := by
  unfold toWord at r ⊢
  rw [seq_output]
  let z := seqRand (recB2A n k) (recA2BQ n k q) r
  let y := ((recA2BQ n k q).toGadget (wordInterp k)).output x z.1
  exact (congrArg BitVec.toNat (recB2A_implements n k y z.2 i)).trans
    (recA2BQ_toNat n k q hq hk x z.1 i hx)

/-- Strong non-interference for all word inputs and all public moduli. -/
theorem toWord_isSNI (n k q : ℕ) :
    IsSNI ((toWord n k q).toGadget (wordInterp k)) (n-1) :=
  seqCircuit_isSNI_of_comp _ (readsRands_of_complete (recB2A_complete n k))
    ((recB2A_isSNI n k).comp (recA2BQ_isSNI n k q))

/-- The combined circuit has PINI at every order. -/
theorem toWord_isPINI (n k q t : ℕ) :
    IsPINI ((toWord n k q).toGadget (wordInterp k)) t :=
  (toWord_isSNI n k q).isPINI_each_order t

/-- Uniform canonical inputs give probing privacy whenever every residue fits. -/
theorem toWord_isProbingSecure (n k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    IsResidueProbingSecure q (toWord (n+1) k q) n :=
  probing_of_isNI hk (toWord_isSNI (n+1) k q).isNI

/-- Exact gate and word counts add across the internal Boolean interface. -/
theorem toWord_cost (n k q : ℕ) :
    (toWord n k q).size = recA2BQGates n k + recB2AGates n k ∧
    (toWord n k q).randCount = recA2BQRand n k + recB2ARand n k := by
  rw [toWord,seqCircuit_size,seqCircuit_randCount,(recA2BQ_cost n k q).1,
    (recA2BQ_cost n k q).2,recB2A_size,recB2A_randCount]
  exact ⟨rfl,rfl⟩

/-- Both costs are at most quadratic in the share count and logarithmic in the width. -/
theorem toWord_le (n k q : ℕ) :
    (toWord n k q).size ≤ 65*n^2*(Nat.clog 2 k+1) ∧
    (toWord n k q).randCount ≤ 14*n^2*(Nat.clog 2 k+1) := by
  rw [toWord,seqCircuit_size,seqCircuit_randCount]
  exact ⟨(Nat.add_le_add (recA2BQ_size_le n k q) (recB2A_size_le n k)).trans_eq (by ring),
    (Nat.add_le_add (recA2BQ_randCount_le n k q) (recB2A_randCount_le n k)).trans_eq (by ring)⟩

end Masking.PINIModQ
