/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Linear
import Masking.Tools.FastCheck.Decide

namespace Masking.PINIModQ

private def trial (k q : ℕ) (a b g : BitVec k) :=
  let m := g ^^^ b
  let s := a+b
  let d := s - BitVec.ofNat k q
  let low := ~~~(BitVec.twoPow k (k-1))
  let x := (s ^^^ m) &&& low
  let y := (d ^^^ m) &&& low
  let mux (c v w : BitVec k) := (signMask c &&& v) ^^^ ((~~~signMask c) &&& w)
  mux m (mux (d ^^^ m) y x) (mux (d ^^^ m) x y) ^^^ (m &&& low)

#guard [1,2,3,4].all fun k => (List.range (2^(k-1))).all fun i =>
  (List.range (i+1)).all fun a => (List.range (i+1)).all fun b =>
    decide (∀ g, (trial k (i+1) (BitVec.ofNat k a) (BitVec.ofNat k b) g).toNat = (a+b)%(i+1))

private def checkSum (k q : ℕ) (a b g : BitVec k) : Bool :=
  let c := linearA2BQ k q
  let row := FastCheck.execute c (wordInterp k) (fun _ => ![a,b]) (fun _ => g)
  (xorSum fun j => row.read (c.out 0 j)).toNat == (a.toNat+b.toNat)%q

#guard [1,2,3,4].all fun k => (List.range (2^(k-1))).all fun i =>
  (List.range (i+1)).all fun a => (List.range (i+1)).all fun b =>
    decide (∀ g, checkSum k (i+1) (BitVec.ofNat k a) (BitVec.ofNat k b) g)
#guard fastIsPINI (linearA2BQ 3 3) 1
#guard fastIsSNI (linearA2BQ 3 3) 1
#guard ((linearA2BQ 13 3329).size, (linearA2BQ 13 3329).randCount) == (161,1)
#guard checkSum 13 3329 3328 3328 4627
#guard checkSum 13 3329 1664 1665 1

end Masking.PINIModQ
