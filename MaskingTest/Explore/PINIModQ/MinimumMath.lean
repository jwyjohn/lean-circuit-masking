/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Lookup

/-! Arithmetic checks for the two-share minimum. -/

namespace Masking.PINIModQ

private def rectangle (k q : ℕ) :=
  let f (a b : ℕ) := BitVec.ofNat k ((a+b)%q)
  f 0 0 ^^^ f 1 1 == f 0 1 ^^^ f 1 0

#guard [1,2,3,4,5].all fun k =>
  (List.range (2^k-1)).all fun i => rectangle k (i+2) == (i == 0)

#guard ∀ x y r : BitVec 3, ∀ q : Fin 9, 2 ≤ q.val →
  let f (a : BitVec 3) := BitVec.ofNat 3 ((a.toNat+y.toNat)%q.val)
  let m := xorSum (fun i : Fin 8 => if x = BitVec.ofFin i then f (BitVec.ofFin i) ^^^ r else 0)
  m ^^^ r = f x

end Masking.PINIModQ
