/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Small
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIModQ

private def observe (k q : ℕ) (a b t : BitVec k) : BitVec k × BitVec k :=
  let c := smallA2BQ k q
  let v := FastCheck.execute c (wordInterp k) (fun _ => ![a,b]) (fun _ => t)
  (v.gates[6]!,v.gates[7]!)

private def test (k q : ℕ) : Bool :=
  let u := BitVec.allOnes k
  let p := observe k q u 0 u
  decide (∀ t, observe k q 0 0 t ≠ p ∧ observe k q u u t ≠ p)

#guard test 2 3 && test 3 3 && test 4 11

end Masking.PINIModQ
