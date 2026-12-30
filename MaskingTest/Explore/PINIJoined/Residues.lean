/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredA2B
import Masking.Explore.PINIModQ.RecA2B
import Masking.Explore.PINIConv.SplitSums
import Masking.Tools.FastCheck.Circuit

namespace Masking.PINIJoined
open PINIModQ PINIConv.Direct

private def sample (x y : Fin 2 → Fin 3) (s : ℕ) : Bool :=
  let a := recA2BQ 2 3 3
  let c := addQ 2 3 3
  let f (u : Fin 2 → Fin 3) (z : ℕ) :=
    let row := FastCheck.execute a (wordInterp 3) (fun _ i => BitVec.ofNat 3 (u i).val)
      (fun j => BitVec.ofNat 3 (j.val+z))
    fun i => row.read (a.out 0 i)
  let row := FastCheck.execute c (wordInterp 3) (fun i => if i = 0 then f x s else f y (s+1))
    (fun j => BitVec.ofNat 3 (s*j.val))
  let b := robustA2BQ 2 3 3
  let d := robustAddQ 2 3 3
  let g (u : Fin 2 → Fin 3) (z : ℕ) :=
    let r := FastCheck.execute b.toMaskedCircuit (regInterp (wordInterp 3))
      (fun _ i => BitVec.ofNat 3 (u i).val) (fun j => BitVec.ofNat 3 (j.val+z))
    fun i => r.read (b.out 0 i)
  let r := FastCheck.execute d.toMaskedCircuit (regInterp (wordInterp 3))
    (fun i => if i = 0 then g x s else g y (s+1)) (fun j => BitVec.ofNat 3 (s*j.val))
  let z := ((∑ i, (x i).val) + ∑ i, (y i).val) % 3
  (xorSum fun i => row.read (c.out 0 i)).toNat == z &&
    (xorSum fun i => r.read (d.out 0 i)).toNat == z

#guard [0,5].all fun s => decide (∀ x y, sample x y s)

#guard [2,3,4,5].all fun n => [2,3,5,8].all fun k =>
  let a := recA2BQ n k 3
  let c := addQ n k 3
  let j := ksRounds k
  let p := n*(n-1)/2
  2*a.size+c.size == 2*((28*j+8)*pairCount n+(10*j+9)*mass n+2*(n-1))+
    (28*j+6)*p+(10*j+9)*n+2 &&
  2*a.randCount+c.randCount == 2*((6*j+2)*pairCount n)+(6*j+1)*p

end Masking.PINIJoined
