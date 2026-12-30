/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.RegisteredDecode
import Masking.Explore.PINIModQ.Decode

namespace Masking.PINIJoined
open PINIModQ

private def window (k q : ℕ) := (List.range q).all fun a =>
  (intervalWord q (BitVec.ofNat k a)).toNat == decodeBit q a

private def two (k q : ℕ) := (List.range q).all fun a => (List.range q).all fun b =>
  (intervalWord q (conditionalSub q (BitVec.ofNat k a + BitVec.ofNat k b))).toNat ==
    decodeBit q ((a+b)%q)

#eval (List.range 6).map fun d =>
  let k := d+1
  let qs := (List.range' (2^d+1) (2^d))
  (k,qs.filter (window k),qs.filter (two k))

end Masking.PINIJoined
