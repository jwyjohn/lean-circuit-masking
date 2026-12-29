/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Parallel

/-!
# Three-bit checks for the last two gates

The first check tests the two rows for all eight first inputs. The second
uses arrays to select the last operation and its partner. It tests the
eleven constant tapes with their inputs and both cases for the mask ports.
Both computations must reject every candidate.
-/

namespace Masking.PINILimits.ShapeTest
open TwoBits Parallel

/-- Three-bit test values. -/
abbrev W := BitVec 3

/-- Two rows with an arbitrary common value in each column. -/
abbrev fit (d : Bool) (o : Bin) (x v x' v' a a' : W) :=
  ∀ b, ∃ y, join d (run o x y) v = join (!d) a b ∧
    join d (run o x' y) v' = join (!d) a' b

/-- Count solutions with the first output fixed at one in one row. -/
def single : Nat := Id.run do
  let mut hits := 0
  for d in [false,true] do
    for o in List.finRange 6 do
      for a in List.finRange 8 do
        let z := BitVec.ofNat 3 a.val
        if decide (∃ x x' v', fit d o x 1 x' v' z (z ^^^ 1)) then
          hits := hits + 1
  return hits

/-- Gate with both sides represented and at least one mask. -/
def cases3 (a b x y : W) (i : Nat) (o : Bin) :=
  run o (if i = 1 then a else x) (if i = 2 then b else y)

/-- Read both outputs on a tape with identical words. -/
def trials (d : Bool) (p q : Bin) (i : Nat) (o : Bin) (u v : Nat) (l : Bin) (a b r : W) :=
  let x := run p a r
  let y := run q b r
  let w := cases3 a b x y i o
  let wires := #[r,x,y,w,a,b,0,7]
  let f := if u < 8 then run l wires[u]! w else cases3 a b x y (u-8) l
  join d f wires[v]! == join (!d) a b

/-- Count candidates that pass all the necessary conditions. -/
def both : Nat := Id.run do
  let mut hits := 0
  for d in [false,true] do
    for p in List.finRange 6 do
      for q in List.finRange 6 do
        for i in [0:3] do
          for o in List.finRange 6 do
            for u in [0:11] do
              for v in [0:4] do
                for l in List.finRange 6 do
                  let t := trials d p q i o u v l
                  if t 1 1 1 && t 0 1 0 && t 1 0 1 && t 1 2 3 && t 5 2 0 &&
                      t 3 2 5 && t 2 6 1 && t 5 5 6 && t 0 3 3 && t 7 1 2 && t 1 1 0 &&
                      decide (Shared p q (Fin.ofNat 3 i) o ∨ Split
                        (Parallel.check d p q (Fin.ofNat 3 i) o (Fin.ofNat 11 u) (Fin.ofNat 4 v) l)) then
                    hits := hits + 1
  return hits

#guard single == 0
#guard both == 0

end Masking.PINILimits.ShapeTest
