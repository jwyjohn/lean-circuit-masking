/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.IntervalTree
import Masking.Explore.PINIModQ.Minimum
import Masking.Tools.FastCheck.Decide

/-! Compare the two decoder domains on all small canonical tuples. -/

namespace MaskingTest.Explore.PINIModQ.Domains
open Masking Masking.PINIModQ

private def domains (n k q : ℕ) : Bool :=
  let run (x : Fin n → Fin (min q (2^k))) :=
    (treeValue q (List.ofFn fun i => BitVec.ofNat k (x i).val), (∑ i, (x i).val) % q)
  let natural := decide (∀ x, (run x).1.toNat = (run x).2)
  let word := decide (∀ x, (run x).1 = BitVec.ofNat k (run x).2)
  natural == decide (n ≤ 1 ∨ k = 0 ∨ 2*q ≤ 2^k ∨ q = 2^k) &&
    word == decide (n ≤ 1 ∨ 2*q ≤ 2^k ∨ 2^k ∣ q)

#guard (List.range 5).all fun n => (List.range 4).all fun k =>
  (List.range 17).all fun a => domains n k (a+1)

#guard [1,2,3,4].all fun q =>
  let c := minRandA2BQ 2 q
  c.randCount == (if q ≤ 2 then 0 else 1) && fastIsPINI c 1

end MaskingTest.Explore.PINIModQ.Domains
