/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Fourth
import Masking.Explore.PINILimits.OverflowProof

/-! A fourth correction sharing keeps the majority of the middle column. -/

namespace Masking.PINILimits.OverflowTest

private abbrev W := BitVec 4

private def carry (a b c u v w : W) :=
  ((a ^^^ u) &&& b) ^^^ (a &&& v) ^^^ (a &&& u) ^^^
  ((b ^^^ v) &&& c) ^^^ (b &&& w) ^^^ (b &&& v) ^^^
  ((c ^^^ w) &&& a) ^^^ (c &&& u) ^^^ (c &&& w)

private def maj (a b c : W) := (a &&& b) ^^^ (b &&& c) ^^^ (c &&& a)

private def col (i : Nat) (a : W) := (a >>> i) &&& 1

#guard decide (∀ a b c : W,
  let l := col 0 (maj a b c)
  let d := col 1 (maj a b c)
  let h := d ^^^ (col 1 (a ^^^ b ^^^ c) &&& l)
  let t := col 2 (maj a b c) ^^^ (col 2 (a ^^^ b ^^^ c) &&& h) ^^^ (d &&& (d ^^^ h))
  a + b + c = a ^^^ b ^^^ c ^^^ (l <<< 1) ^^^ (h <<< 2) ^^^ (t <<< 3))

#guard decide (∀ a b c u v w : BitVec 1,
  let x := a.zeroExtend 4
  let y := b.zeroExtend 4
  let z := c.zeroExtend 4
  let s := u.zeroExtend 4
  let t := v.zeroExtend 4
  let r := w.zeroExtend 4
  carry x y z s t r = maj x y z ^^^ ((x ^^^ y ^^^ z) &&& (s ^^^ t ^^^ r)))

private def run (d : Bool) (x : Fin 3 → W) (r s : W) : Fin 3 → W :=
  ((cycleFour d).toGadget (wordInterp 4)).output (fun _ => x) ![r,s] 0

-- All 256 physical tapes on a column that carries two.
private def check (d : Bool) : Bool := Id.run do
  let mut pairs : List (W × W) := []
  for r in List.finRange 16 do
    for s in List.finRange 16 do
      let y := run d (fun _ => 3) (BitVec.ofFin r) (BitVec.ofFin s)
      let a := y 0
      let b := y 1
      let c := y 2
      if d then
        if a ^^^ b ^^^ c != 9 then return false
      else
        if a + b + c != 3 then return false
      pairs := (a,b) :: pairs
  let support := pairs.eraseDups
  return support.length == 64 && support.all fun p => pairs.count p == 4

#guard check false
#guard check true

end Masking.PINILimits.OverflowTest
