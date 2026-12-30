/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.ThreeBits

/-!
# Direct checks of binary continuations

Use one word at width three. After both XOR masks, generate distinct
new wires for three steps with XOR, addition and subtraction. Try the
fourth gate directly for the B2A decoder. Test selected fixed partners
by reversing the last operation.
-/

namespace Masking.PINILimits.MaskSearch

private def points : List (Nat × Nat × Nat) :=
  ((List.range 8).map fun r => (1,0,r)) ++
  ((List.range 8).map fun r => (0,1,r)) ++
  [(0,0,1),(1,1,0),(1,1,1),(2,3,1),(1,3,2),(3,2,1),(2,1,3),(3,1,2),(1,2,3),
   (0,2,3),(2,0,3),(3,3,2),(2,2,1),(1,2,0),(2,1,0),(3,0,0),(0,3,0)]

private def value (f : Nat → Nat → Nat → Nat) : Nat :=
  points.foldr (fun (a,b,r) n => (f a b r % 8) + 16 * n) 0

private def mask := value fun _ _ _ => 7
private def sub (x y : Nat) := (x + (mask / 7 * 8) - y) &&& mask
private def add (x y : Nat) := (x + y) &&& mask
private def safe (x : Nat) := (x + mask) &&& 0x8888888888888888 != 0x8888888888888888
private def allGates (l : List Nat) : List Nat :=
  ((l.flatMap fun x => l.flatMap fun y => [x ^^^ y, add x y, sub x y]).filter
    fun z => safe z && !l.contains z).eraseDups

private def a := value fun x _ _ => x
private def b := value fun _ y _ => y
private def r := value fun _ _ z => z
private def start := [a,b,r,a ^^^ r,b ^^^ r]

private def hit (t : Nat) (l : List Nat) : Option (List Nat) := Id.run do
  for x in allGates l do
    for y in allGates (x :: l) do
      let p := y :: x :: l
      let inv := p.flatMap fun z => [t ^^^ z, add t z, sub t z, sub z t]
      let next := allGates p
      for q in next do
        if inv.contains q then return some [x,y,q]
  return none

#guard (allGates start).length == 31
#guard (hit (sub (a ^^^ b) r) start).isNone
#guard (hit (sub (a ^^^ b) (b ^^^ r)) start).isNone
#guard (hit (add a b ^^^ r) start).isNone

private def search (l : List Nat) (d : Nat) : Option (List Nat) := Id.run do
  for x in allGates l do
    for y in allGates (x :: l) do
      let p := y :: x :: l
      let next := allGates p
      for z in next do
        let s := z :: p
        let targets := s.map (sub d)
        if (next ++ (s.flatMap fun w => [w ^^^ z, add w z, sub w z, sub z w])).any
          (fun t => targets.contains t && safe t) then
          return some [x,y,z]
  return none

#guard (search start (a ^^^ b)).isNone

end Masking.PINILimits.MaskSearch
