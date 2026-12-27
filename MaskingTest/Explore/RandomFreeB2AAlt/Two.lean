/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.RandomFreeB2AAlt.Reach
import Std.Data.HashSet

/-!
# Exhaustive search at width two

Each nibble fixes the secret. Its four positions enumerate the first share.
The closure uses individual tables. Gate minimisation uses sets of available tables.
-/

namespace MaskingTest.RandomFreeB2AAlt.Two

open Masking Masking.RandomFreeB2AAlt

private abbrev Table := UInt16

private def table (f : BitFn 2) : Table := Id.run do
  let mut v : Table := 0
  for s in [:4] do
    for i in [:4] do
      let a := BitVec.ofNat 2 i
      if f a (a ^^^ BitVec.ofNat 2 s) then
        v := v ||| (1 <<< UInt16.ofNat (4*s+i))
  return v

private def inputs := [table (left 0), table (left 1), table (right 0), table (right 1)]

private def secure (v : Table) : Bool :=
  let m : Table := 0x5555
  let n : Table := 0x3333
  let pairs := (v &&& m) + ((v >>> (1 : Table)) &&& m)
  let weights := (pairs &&& n) + ((pairs >>> (2 : Table)) &&& n)
  weights == (weights &&& (15 : Table)) * (0x1111 : Table)

private def gates (x y : Table) : List Table :=
  [0, 0xffff, x, ~~~x, y, ~~~y, x ^^^ y, ~~~(x ^^^ y),
   x &&& y, ~~~(x &&& y), x ||| y, ~~~(x ||| y),
   x &&& ~~~y, ~~~x ||| y, ~~~x &&& y, x ||| ~~~y]

private def bitGates (x y : Table) : List Table :=
  [0, 0xffff, ~~~x, ~~~y, x ^^^ y, x &&& y]

private def allSecure : List Table :=
  ((List.range 65536).map UInt16.ofNat).filter secure

-- Each new table meets every earlier table and itself. The gate list includes both orders.
private def closure (target : Nat) : Std.HashSet Table := Id.run do
  let mut seen := Std.HashSet.ofList inputs
  let mut queue := inputs.toArray
  for i in [:65536] do
    if i == queue.size || seen.size == target then break
    let x := queue[i]!
    for j in [:i+1] do
      for z in gates x queue[j]! do
        if secure z && !seen.contains z then
          seen := seen.insert z
          queue := queue.push z
  return seen

private def coverage : Nat × Nat × Bool :=
  let pool := closure allSecure.length
  (allSecure.length, pool.size, allSecure.all pool.contains)

-- The two bit counts and their intersection count determine the word histogram.
private def wordSecure (lo hi : Table) : Bool :=
  secure lo && secure hi && secure (lo &&& hi)

-- For each first word the other word is unique. Addition determines the two missing bits.
private def hasPair (wires : List Table) : Bool := Id.run do
  let s₀ := table (bit (· ^^^ ·) 0)
  let s₁ := table (bit (· ^^^ ·) 1)
  for lo in wires do
    let lo' := lo ^^^ s₀
    if !wires.contains lo' then continue
    for hi in wires do
      let hi' := hi ^^^ s₁ ^^^ (lo &&& lo')
      if wires.contains hi' && wordSecure lo hi && wordSecure lo' hi' then return true
  return false

private abbrev States := Std.HashSet (List Table)

private def extend (ops : Table → Table → List Table) (states : States) : States := Id.run do
  let mut next : States := ∅
  for wires in states do
    for x in wires do
      for y in wires do
        if y > x then continue
        for z in ops x y do
          if secure z && !wires.contains z then
            next := next.insert ((z :: wires).mergeSort)
  return next

private def levels (ops : Table → Table → List Table) (limit : Nat) :
    Array (Nat × Nat × Nat) := Id.run do
  let mut states : States := {inputs.mergeSort}
  let mut sizes := #[]
  let target := table twoUpper
  for i in [:limit+1] do
    let mut solutions := 0
    let mut fixed := 0
    for ws in states do
      if hasPair ws then solutions := solutions + 1
      if ws.contains target then fixed := fixed + 1
    sizes := sizes.push (states.size, solutions, fixed)
    if i < limit then states := extend ops states
  return sizes

private def fiveGates : Bool :=
  let x := table (left 0)
  let p := table (left 1)
  let t := table (right 0) ^^^ p
  let u := x &&& t
  let neg := ~~~x
  let v := neg &&& p
  let z := u ^^^ v
  [t,u,neg,v,z].all secure && z == table twoUpper

#guard (gates 0xaaaa 0xcccc).eraseDups.length == 16
#guard inputs.all secure
#guard table twoUpper == table (bit goubinPhi 1)
#guard hasPair (table twoUpper :: inputs)
#guard coverage == (1810, 1810, true)
#guard levels gates 3 == #[(1, 0, 0), (46, 0, 0), (1195, 0, 0), (24300, 0, 0)]
#guard fiveGates
#guard levels bitGates 4 == #[(1, 0, 0), (14, 0, 0), (147, 0, 0), (1380, 0, 0), (12033, 0, 0)]

end MaskingTest.RandomFreeB2AAlt.Two
