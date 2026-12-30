/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIJoined.DecodePaths

namespace Masking.PINIJoined
open PINIModQ PINIMixed PINIMixed.Pipeline Prefix

private def window (k q : ℕ) := (List.range q).all fun a =>
  (intervalWord q (BitVec.ofNat k a)).toNat == decodeBit q a

private def two (k q : ℕ) := (List.range q).all fun a => (List.range q).all fun b =>
  (intervalWord q (conditionalSub q (BitVec.ofNat k a + BitVec.ofNat k b))).toNat ==
    decodeBit q ((a+b)%q)

#eval (List.range 6).map fun d =>
  let k := d+1
  let qs := (List.range' (2^d+1) (2^d))
  (k,qs.filter (window k),qs.filter (two k))

example (n k q m : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k) :
    DecodesSum q ((decodeSum n k q m).toGadget (wordInterp k)) :=
  (decode_sums n k q m hq hk).1

example (n k q m : ℕ) :
    CompiledMany (registeredDecodeSum n k q m)
      ⟨m*(n*8)+(intervalQGates n k + (2*addGates n k + 8*n)),
       intervalQRegs n k + 2*addRegs n k,intervalQWords n k + 2*addWords n k,
       if n = 0 then 0 else Nat.clog 2 n * RegSum.depth k + addDepth k⟩ :=
  (decode_budgets n k q m).2.2.2.2.2

end Masking.PINIJoined
