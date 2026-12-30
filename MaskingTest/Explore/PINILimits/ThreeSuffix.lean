/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINILimits.Search

/-!
At width three use one word r. Start with shifted masks and two
independent chains of at most three gates. Each chain starts at its
own share and uses a shifted mask at each step. Test correctness
on all inputs and tapes before imposing any probe constraints.
-/

namespace MaskingTest.PINISearch.ThreeSuffix

open MaskingTest.A2BSearch

private def p := PCtx.make .a2b 3 1

private def children (x y : Fn) :=
  #[xorF x y, addF p.c x y, subF p.c x y, subF p.c y x, andF x y, orF x y]

private def levels (x s t : Fn) (n : Nat) : Std.HashSet Fn := Id.run do
  let mut seen := (∅ : Std.HashSet Fn).insert x
  for _ in [:n] do
    let prev := seen
    for u in prev do
      for v in #[s,t] do
        for z in children u v do
          seen := seen.insert z
  return seen

private def hit (m : Fn) (l r : Nat) : Bool :=
  let s := shlF p.c p.c.inputs[2]! 1
  let t := shlF p.c m 1
  let xs := levels p.c.inputs[0]! s t l
  (levels p.c.inputs[1]! s t r).toList.any fun y => xs.contains (partner p y)

private def results : List Bool :=
  let a := p.c.inputs[0]!
  let b := p.c.inputs[1]!
  let r := p.c.inputs[2]!
  let v := xorF b r
  let plain := xorF (andF a b) r
  let left := xorF (andF a v) (orF a r)
  let both := xorF (orF a v) (andF a r)
  [hit plain 3 3, hit plain 2 3, hit plain 3 2, hit left 3 3, hit both 3 3]

#guard results == [true, false, false, false, false]

end MaskingTest.PINISearch.ThreeSuffix
