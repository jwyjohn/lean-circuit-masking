/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Minimum

namespace Masking.PINIModQ

private def attainable (q : ℕ) : List ℕ :=
  let deltas := (List.range q).flatMap fun a =>
    (List.range q).map fun b => a ^^^ b ^^^ ((a+b)%q)
  deltas.foldl (fun s d => (s ++ s.map (· ^^^ d)).eraseDups) [0]

#guard (List.range 16).all fun i =>
  let q := i+2
  let d := Nat.clog 2 q
  let b := if q%2 = 1 then d else d-1
  let size := (attainable q).length
  size == 2^b && (List.range 5).all fun t => decide (2^t ∣ size^t) || q == 2

#guard (attainable 3).length ^ 2 == 16
#guard (attainable 4).length ^ 2 == 4
#guard (attainable 5).length ^ 2 == 64

/-- The order cannot be used without a cap. The modulus need not divide the tape. -/
theorem order_counterexample :
    let c := minRandA2BQ 2 3
    let G := c.toGadget (wordInterp 2)
    CorrectA2BQ 3 G ∧ IsPINI G 3 ∧
      ¬3 ∣ 2^(2*c.randCount) ∧ ¬2^3 ∣ 2^(2*c.randCount) := by
  obtain ⟨_,_,hc,hs,hr⟩ := minRandA2BQ_spec 2 3 3 (by decide) (by decide)
  refine ⟨hc,hs,?_⟩
  rw [hr]
  decide

end Masking.PINIModQ
