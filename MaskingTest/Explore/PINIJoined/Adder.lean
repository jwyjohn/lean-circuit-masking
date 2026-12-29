/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.CarryAdd

/-!
# Compiled checks of the addition circuits

The second construction refreshes the first argument of each multiplication.
The checks use the actual gate programs and their independent random words.
-/

namespace Masking.PINIJoined

private def refreshedCarry {N k : ℕ} (base : ℕ) (as ws : List WireId) :
    ℕ → List WireId → BuildM (wordSignature k) N (List WireId)
  | 0, us => pure us
  | m + 1, us => do
    let us ← fullRefreshM base us
    let vs ← iswMulM base us as
    let vs ← xorSharesM vs ws
    let us ← shlSharesM vs
    refreshedCarry base as ws m us

private def perProductBody (n k : ℕ) :
    BuildM (wordSignature k) (2 * n + 2 * secAddRand n k) (List (List WireId)) := do
  let base := randId 2 n 0
  let z ← Word.const 0
  let x := shareIds n 0
  let y := shareIds n 1
  let a ← fullRefreshM base x
  let w ← iswMulM base a y
  let p ← xorSharesM x y
  let u ← refreshedCarry base p w (k - 1) (List.replicate n z)
  let v ← xorSharesM p u
  pure [v]

private def perProduct (n k : ℕ) :=
  MaskedCircuit.build 2 n n 1 (2 * secAddRand n k) (perProductBody n k)

private def checkAdd {n k : ℕ} (c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n)
    (t : ℕ) : Bool :=
  fastIsPINI c t && decide (Implements (c.toGadget (wordInterp k))
    (xorEncoding n k) (xorEncoding n k) fun s _ => s 0 + s 1)

#guard checkAdd (secAddRipple 2 1) 1
#guard checkAdd (secAddRipple 3 1) 2
#guard checkAdd (secAddRipple 2 0) 1
#guard checkAdd (refreshedAdd 2 1) 1
#guard checkAdd (refreshedAdd 2 2) 1
#guard checkAdd (refreshedAdd 3 1) 1
#guard checkAdd (piniAdd 3 1) 2
#guard checkAdd (piniAdd 1 3) 1
#guard checkAdd (carryAdd 2 2) 1
#guard checkAdd (carryAdd 2 1) 1
#guard checkAdd (carryAdd 1 3) 1
#guard ((carryAdd 2 2).size, (carryAdd 2 2).randCount) == (16,2)

#guard MaskedCircuit.buildOk 2 2 2 1 (2 * secAddRand 2 1) (perProductBody 2 1)
#guard MaskedCircuit.buildOk 2 2 2 1 (2 * secAddRand 2 2) (perProductBody 2 2)
#guard checkAdd (perProduct 2 1) 1
#guard checkAdd (perProduct 2 2) 1
#guard ((refreshedAdd 2 2).size, (refreshedAdd 2 2).randCount) == (27,3)
#guard ((perProduct 2 2).size, (perProduct 2 2).randCount) == (29,4)

private def checkCosts (n k : ℕ) : Bool :=
  let c := piniAdd n k
  let b := coronB2A n k
  let a := cgvA2B n k
  let d := n * (n - 1)
  let small := k ≤ 1 ∨ n ≤ 1
  MaskedCircuit.buildOk 2 n n 1 (carryRand n k) (carryBody n k) &&
    (carryAdd n k).size == (if small then n else d + n + 3 * n ^ 2 * (k - 1)) &&
    (carryAdd n k).randCount == (if small then 0 else k * (d / 2)) &&
    c.size == (if small then n else d + 3 * n ^ 2 * k + 1) &&
    c.randCount == (if small then 0 else (k + 1) * (d / 2)) &&
    decide (c.size < 2 * b.size + n + a.size) &&
    decide (c.randCount ≤ 2 * b.randCount + a.randCount) &&
    decide (c.randCount < 2 * b.randCount + a.randCount ↔ 2 ≤ n) &&
    (perProduct n k).size == (secAdd n k).size + (k - 1 + 1) * d &&
    (perProduct n k).randCount == 2 * (secAdd n k).randCount

#guard (List.range 5).all fun n => (List.range 5).all (checkCosts n)

end Masking.PINIJoined
