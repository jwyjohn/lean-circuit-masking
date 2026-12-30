/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Small
import Masking.Tools.FastCheck.Decide

namespace Masking.PINIModQ

private def chooseSum (k q : ℕ) (a b : BitVec k) :=
  let s := a+b
  let d := s - BitVec.ofNat k q
  let z := if d.msb then s else d
  let u := if s.msb then z else s
  if b.msb then (if a.msb then d else z) else (if a.msb then z else u)

#guard (List.range 6).all fun j =>
  let k := j+1
  (List.range (2^j)).all fun i =>
    let q := 2^j+i+1
    (List.range q).all fun a => (List.range q).all fun b =>
      (chooseSum k q (BitVec.ofNat k a) (BitVec.ofNat k b)).toNat == (a+b)%q

private def run (k q : ℕ) : Bool :=
  let c := smallA2BQ k q
  let check (a b : Fin q) (g : BitVec k) :=
    let row := FastCheck.execute c (wordInterp k)
      (fun _ => ![BitVec.ofNat k a.val, BitVec.ofNat k b.val]) (fun _ => g)
    (xorSum fun i => row.read (c.out 0 i)).toNat == (a.val + b.val)%q
  (c.size == smallGates k q) && (c.randCount == if q ≤ 2 then 0 else 1) &&
    decide (∀ a b g, check a b g)

#guard (List.range 4).all fun k => (List.range (2^k)).all fun j => run k (j+1)
#guard fastIsPINI (smallA2BQ 2 3) 1
#guard fastIsSNI (smallA2BQ 2 3) 1
#guard ((smallA2BQ 12 3329).size, (smallA2BQ 12 3329).randCount) == (302,1)
#guard ((smallA2BQ 23 8380417).size, (smallA2BQ 23 8380417).randCount) == (412,1)
#guard ((smallA2BQ 2 3).size, (minRandA2BQ 2 3).size) == (202,206)
#guard (List.range 12).all fun i =>
  let k := i+2
  smallGates k (2^k-1) < 2^k*(Lookup.cost k + 12) + 2
#guard (List.range 6).all fun i =>
  let k := i+1
  let c := linearA2BQ k (2^i+1)
  let row := FastCheck.execute c (wordInterp k)
    (fun _ => ![BitVec.ofNat k (2^i),0]) (fun _ => 0)
  (xorSum fun j => row.read (c.out 0 j)).toNat != 2^i

example : IsLeast (wordCostsQ 1 12 3329 1) 1 := by
  have h := smallA2BQ_minimum 12 3329 1 (by decide) (by decide) (by decide)
  rw [(smallA2BQ_spec 12 3329 1 (by decide) (by decide)).2.2.2.2.2] at h
  exact h

end Masking.PINIModQ
