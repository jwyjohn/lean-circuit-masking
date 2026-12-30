/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINILimits.Search

/-!
Search for an SNI output pair at width three. Keep local intermediate
functions. Require each output to be uniform at the zero input.
-/

namespace MaskingTest.PINISearch.MaskChains

open MaskingTest.A2BSearch

private def p := PCtx.make .a2b 3 1
private def a := p.c.inputs[0]!
private def b := p.c.inputs[1]!
private def r := p.c.inputs[2]!
private def sh (x : Fn) := shlF p.c x 1
private def m := xorF (andF a b) r
private def t := xorF (sh (andF a b)) r

private def ops (x y : Fn) :=
  #[xorF x y, addF p.c x y, subF p.c x y, subF p.c y x, andF x y, orF x y]

private def uniform (x : Fn) : Bool := Id.run do
  let mut mask := 0
  for i in [:8] do
    let mut v := 0
    for j in [:3] do
      if x.planes[j]!.testBit i then v := v + 2^j
    mask := mask ||| (1 <<< v)
  return mask == 255

private abbrev Seen := Std.HashMap Fn Nat

private def chains (start : Fn) (src : Array Fn) (steps : Nat) : Seen := Id.run do
  let mut frontier := #[(start,0)]
  let mut seen : Seen := ∅
  for _ in [:steps] do
    let mut next := #[]
    for (x,id) in frontier do
      for j in [:src.size] do
        let v := ops x src[j]!
        for l in [:v.size] do
          let z := v[l]!
          if !seen.contains z && locality p z != 0 then
            let code := id*100 + 1 + 6*j + l
            seen := seen.insert z code
            next := next.push (z,code)
    frontier := next
  return seen

private def find (src : Array Fn) (l h : Nat) : Option (Nat × Nat) := Id.run do
  let left := chains a src l
  let right := chains b src h
  for (f,i) in left do
    if uniform f && locality p f == 3 then
      if let some j := right[partner p f]? then
        return some (i,j)
  return none

private def u := xorF (sh b) r
private def andOr := xorF (andF (sh a) u) (orF (sh a) r)
private def orAnd := xorF (orF (sh a) u) (andF (sh a) r)
#eval find #[r,t,a,b,sh a,sh b,u] 3 3
#eval find #[r,m,sh r,sh m,a,b,xorF b r] 3 3
#eval find #[r,andOr,a,b,sh a,sh b,u] 3 3
#eval find #[r,orAnd,a,b,sh a,sh b,u] 3 3
#eval find #[r,t,a,b,sh a,sh b,u] 2 3

end MaskingTest.PINISearch.MaskChains
