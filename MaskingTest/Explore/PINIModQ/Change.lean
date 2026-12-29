/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Change
import Masking.Explore.PINIModQ.RecA2B
import Masking.Tools.FastCheck.Circuit

/-! Two arithmetic source moduli and a compiled change to full word addition. -/

namespace Masking.PINIModQ
open PINIConv

example : RegisteredChange (residueEncoding 2 2 3) (ResidueShares 3) 3 1 :=
  (exists_robustPINI_change_iff 0 2 3 3 1 (by decide) (by decide) (by decide)
    (by decide) (by decide)).mpr (by decide)

example : WordChange (residueEncoding 3 3 3) (ResidueShares 3) 6 2 :=
  (exists_pini_change_iff 1 3 3 6 2 (by decide) (by decide) (by decide)
    (by decide) (by decide)).mpr (by decide)

example : ¬ WordChange (residueEncoding 3 3 6) (ResidueShares 6) 5 1 := by
  rw [exists_pini_change_iff 1 3 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

private def checkWord (n : ℕ) (x : Fin n → Fin 3) (s : ℕ) : Bool :=
  let c := seqCircuit (recB2A n 3) (recA2BQ n 3 3) (recA2BQ_wellFormed n 3 3)
  let z := FastCheck.execute c (wordInterp 3) (fun _ i => BitVec.ofNat 3 (x i).val)
    (fun i => BitVec.ofNat 3 ((i.val+1)*s))
  (∑ i, z.read (c.out 0 i)).toNat == (∑ i, (x i).val)%3 &&
    c.size == recA2BQGates n 3 + recB2AGates n 3 &&
    c.randCount == recA2BQRand n 3 + recB2ARand n 3

#guard (List.range 5).all fun n => [0,5].all fun s => decide (∀ x, checkWord n x s)

end Masking.PINIModQ
