/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.Compact
import Masking.Tools.FastCheck.Decide

/-!
# Compiled checks of the linear refresh and the compact adder
-/

namespace Masking.PINIJoined

open PINIConv

private def checkRefresh (n k : ℕ) : Bool :=
  let body : BuildM (wordSignature k) (1 * n + n * (n - 1) / 2) (List (List WireId)) := do
    let ys ← rowRefreshM (randId 1 n 0) (shareIds n 0)
    pure [ys]
  let c := MaskedCircuit.build 1 n n 1 (n * (n - 1) / 2) body
  MaskedCircuit.buildOk 1 n n 1 (n * (n - 1) / 2) body &&
    c.size == n * (n - 1) && fastIsSNI c (n - 1) &&
    decide (Implements (c.toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s))

#guard checkRefresh 2 3
#guard checkRefresh 3 1
#guard checkRefresh 3 2
#guard fastIsPINI (compactAdd 2 2) 1

private def check (n k : ℕ) : Bool :=
  let c := compactAdd n k
  let small := k ≤ 1 ∨ n ≤ 1
  let r := ksRounds k
  MaskedCircuit.buildOk 2 n n 1 (ksAddRand n r) (compactBody n k) &&
    c.size == (if small then n else 7 * n ^ 2 + (r - 1) * (7 * n ^ 2 - 2 * n)) &&
    c.randCount == (ksPiniAdd n k).randCount &&
    decide (c.size < (ksPiniAdd n k).size ↔ 2 ≤ n ∧ 2 ≤ k) &&
    (List.range 8).all fun a =>
      let x := fun (i : Fin 2) (j : Fin n) => BitVec.ofNat k (17 * a + 5 * i.val + 3 * j.val)
      let ρ := fun i : Fin c.randCount => BitVec.ofNat k (7 * i.val + a)
      let row := FastCheck.execute c (wordInterp k) x ρ
      xorSum (fun j => row.read (c.out 0 j)) == xorSum (x 0) + xorSum (x 1)

#guard (List.range 6).all fun n => [0, 1, 2, 3, 4, 5, 8, 9, 10, 16, 32, 64].all (check n)

end Masking.PINIJoined
