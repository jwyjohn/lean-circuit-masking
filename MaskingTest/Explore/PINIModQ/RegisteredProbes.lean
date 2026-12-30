/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredTree
import Masking.Explore.PINIModQ.IntervalTree
import Masking.Explore.PINIModQ.OneWord
import Masking.Tools.FastCheck.Circuit

/-!
# Exhaustive one-probe checks on two shares

Cache the executions for every input and tape. Compare the multisets
of extended observations as in the two clauses of `isRobustPINI_one_iff`.
The second clause fixes the index of the output probe.
-/

namespace MaskingTest.Explore.PINIModQ.RegisteredProbes
open Masking Masking.PINIModQ Cslib.Circuits

private def checkAt {m k : ℕ}
    (c : RegisterCircuit (regSignature (wordSignature k)) (Fin m) (Fin 1) 2 2) : Bool :=
  let inputs := (Finset.univ : Finset (Fin m → Fin 2 → BitVec k)).val
  let tapes := (Finset.univ : Finset (Fin c.randCount → BitVec k)).val
  let rows := inputs.map fun x => (x, tapes.map fun r =>
    FastCheck.execute c.toMaskedCircuit (regInterp (wordInterp k)) x r)
  let fits (P : Finset (Option (Wire c.inputCount c.size))) (j : Fin 2) :=
    let obs := rows.map fun a => ((fun i => a.1 i j), a.2.map fun z => fun w : P => z.read w.val)
    let ok := obs.map fun a =>
      (obs.map fun b => decide (a.1 = b.1 → a.2 = b.2)).count false == 0
    ok.count false == 0
  let G := c.toGadget (regInterp (wordInterp k))
  decide (∀ w, fits (c.glitchExt w) 0 || fits (c.glitchExt w) 1) &&
    decide (∀ j, fits ((G.outWiresAt {j}).biUnion c.glitchExt) j)

private def check {m : ℕ}
    (c : RegisterCircuit (regSignature (wordSignature 1)) (Fin m) (Fin 1) 2 2) : Bool :=
  checkAt c

#guard check (robustAddQ 2 1 1)
#guard check (robustA2BQ 2 1 1)
#guard check (robustRecA2BQ 2 1 1)
#guard checkAt (oneRandRobustA2BQ 2 3)

end MaskingTest.Explore.PINIModQ.RegisteredProbes
