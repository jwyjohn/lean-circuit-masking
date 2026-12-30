/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Arithmetic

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

end Masking.PINIModQ
