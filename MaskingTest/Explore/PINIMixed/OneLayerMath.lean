/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.Latency
import Masking.Explore.PINIMixed.OneLayerPrice

/-! One-stage costs for two shares and the three-share product expansion. -/

namespace MaskingTest.PINIMixed.OneLayerMath
open Masking Masking.PINIMixed

#guard [3,4].all fun k =>
  let c := singleStageA2B k
  c.size == 23*2^k && c.regCount == 1+2^k && latency c == 1

private def check (k : ℕ) (x : Fin 3 → BitVec k) (seed : ℕ) :=
  let r (i j : Fin 3) := BitVec.ofNat k (seed*(i.val+2)+3*j.val+i.val)
  let p (s : Fin 3 → Fin 4) (j : Fin 3) :=
    BitVec.ofNat k (seed+j.val+2*(s 1).val+(s 0).val+3*(s 2).val)
  let b := fun i => x i - ∑ j, r i j
  let t (s : Fin 3 → Fin 4) :=
    let h := ∏ i, Fin.cases 1 (r i) (s i)
    let g := ∏ i, if s i = 0 then b i else (1 : BitVec k)
    let c := h - ∑ j, p s j
    ∑ j, g*(p s j + if j = 0 then c else 0)
  (∑ s, t s) == ∏ i, x i

#guard ∀ x : Fin 3 → BitVec 3, check 3 x (x 2).toNat
#guard ∀ x : Fin 3 → BitVec 1, ∀ s : Fin 8, check 1 x s.val

open Pipeline.OneLayer

private def costs (n k : ℕ) :=
  (gates n k (points n k),points n k*(n+terms n),points n k*words n,csaGates n k)

#eval [costs 2 3,costs 2 4,costs 3 3]
#guard [2,3,4].all fun n => [2,3,4].all fun k =>
  gates n k (points n k) > max (csaGates n k) (csaMaskGates n k)

#guard (oneLayerA2B 1 1).size == gates 1 1 (points 1 1)
#guard (oneLayerB2A 2 0).regCount == 11

#guard ∀ b : BitVec 1,
  let c := oneLayerA2B 1 1
  let y := (c.toGadget (regInterp (wordInterp 1))).output (fun _ _ => b)
    (fun j => BitVec.ofNat 1 j.val) 0
  y 0 = b

example : IsLeast (conversionDepths 2 (addEncoding 3 (BitVec 3)) (xorEncoding 3 3)) 1 :=
  (oneLayer_minima (by decide) (by decide) (by decide)).1

end MaskingTest.PINIMixed.OneLayerMath
