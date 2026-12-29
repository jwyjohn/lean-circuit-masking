/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Conversion
import Masking.Tools.FastCheck.Circuit

/-!
# Circuit costs and executions at the two residue widths
-/

namespace Masking.PINIModQ

private def costs (k q : ℕ) : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :=
  [2, 3, 4, 5].map fun n =>
    let a := addQ n k q
    let c := a2bQ n k q
    (n, (a.size, a.randCount), (c.size, c.randCount))

#eval costs 13 3329
#eval costs 24 8380417

#guard costs 13 3329 == [(2, (218, 25), (220, 26)), (3, (503, 75), (1005, 150)),
  (4, (906, 150), (2704, 444)), (5, (1427, 250), (5665, 980))]
#guard costs 24 8380417 == [(2, (266, 31), (268, 32)), (3, (617, 93), (1233, 186)),
  (4, (1114, 186), (3328, 552)), (5, (1757, 310), (6985, 1220))]

private def atBoundary (n k q : ℕ) : Bool :=
  let a := addQ n k q
  let c := a2bQ n k q
  let left := fun (i : Fin n) => BitVec.ofNat k (if i.val = 0 then q - 1 else 0)
  let right := fun (i : Fin n) => BitVec.ofNat k (if i.val = 1 then q - 1 else 0)
  let shares := fun (_ : Fin n) => BitVec.ofNat k (q - 1)
  let ra := FastCheck.execute a (wordInterp k) ![left, right]
    (fun j => BitVec.ofNat k (q * (j.val + 1)))
  let rc := FastCheck.execute c (wordInterp k) (fun _ => shares)
    (fun j => BitVec.ofNat k (q * (j.val + 3)))
  (xorSum fun j => ra.read (a.out 0 j)).toNat == q - 2 &&
    (xorSum fun j => rc.read (c.out 0 j)).toNat == q - n

#guard [2, 3, 4, 5].all fun n => atBoundary n 13 3329 && atBoundary n 24 8380417

end Masking.PINIModQ
