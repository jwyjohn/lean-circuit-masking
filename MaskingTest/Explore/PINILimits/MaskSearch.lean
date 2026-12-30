/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.ThreeBits

namespace Masking.PINILimits.MaskSearch

private def points : List (Nat × Nat × Nat) :=
  [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1),
    (2,3,1),(1,3,2),(3,2,1),(2,1,3),(3,1,2),(1,2,3),(0,2,3),(2,0,3)] ++
      (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
        (List.range 4).map fun r => (a,b,r)

private def value (f : Nat → Nat → Nat → Nat) : Nat :=
  points.foldr (fun (a,b,r) n => (f a b r % 8) + 16 * n) 0

private def mask := value fun _ _ _ => 7
private def sub (x y : Nat) := (x + (mask / 7 * 8) - y) &&& mask
private def add (x y : Nat) := (x + y) &&& mask
private def safe (x : Nat) := x &&& 0x111 != 0x11 &&
  (x &&& 0x100 != 0 || Id.run do
    let ys := (List.range 16).map fun i =>
      ((List.range 4).map fun j => x >>> (60+16*i+4*j) &&& 7).mergeSort
    return (List.range 16).all (fun i => ys[i]! == ys[i%4]!) ||
      (List.range 16).all (fun i => ys[i]! == ys[i/4*4]!))
private def allGates (l : List Nat) : List Nat :=
  ((l.flatMap fun x => l.flatMap fun y => [x ^^^ y, add x y, sub x y]).filter
    fun z => z &&& 0x111 != 0x11 && !l.contains z).eraseDups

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
        if inv.contains q && safe x && safe y && safe q then return some [x,y,q]
  return none

#eval (allGates start).length
#eval hit (sub (a ^^^ b) r) start
#eval hit (sub (a ^^^ b) (b ^^^ r)) start
#eval hit (add a b ^^^ r) start
end Masking.PINILimits.MaskSearch
