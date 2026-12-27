/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.RandomFreeB2AAlt.Reach
import Std.Data.HashSet

/-!
# Search for a masked selection

At stage `i`, the selector is bit `i` of the first input. Each data wire is an
available bit or the result of one secure binary gate on available bits.
Each arm must compute the target on its own branch and vanish elsewhere.
-/

namespace MaskingTest.RandomFreeB2AAlt.Selection

open Masking Masking.RandomFreeB2AAlt

private def table {k : Nat} (f : BitFn k) : Nat := Id.run do
  let n := 2^k
  let mut v := 0
  for s in [:n] do
    for i in [:n] do
      let a := BitVec.ofNat k i
      if f a (a ^^^ BitVec.ofNat k s) then v := v ||| (1 <<< (n*s+i))
  return v

private def secure (k v : Nat) : Bool := Id.run do
  let n := 2^k
  let mut base := 0
  for s in [:n] do
    let mut w := 0
    for i in [:n] do
      if v.testBit (n*s+i) then w := w+1
    if s == 0 then base := w
    if w != base then return false
  return true

-- Complementation supplies the other eight truth tables.
private def candidates (k : Nat) (available : List Nat) : Std.HashSet Nat := Id.run do
  let ones := (1 <<< (2^(2*k))) - 1
  let mut pool : Std.HashSet Nat := ∅
  for x in available do
    for y in available do
      for z in [0, x, y, x ^^^ y, x &&& y, x ||| y, x &&& (ones ^^^ y), (ones ^^^ x) &&& y] do
        if !pool.contains z && secure k z then
          pool := (pool.insert z).insert (ones ^^^ z)
  return pool

-- Return the number of matches and the number already available.
private def matchCounts (k mask target : Nat) (available : List Nat) (pool : Std.HashSet Nat) :
    Nat × Nat := Id.run do
  let arm := mask &&& target
  if !secure k arm then return (0, 0)
  let mut total := 0
  let mut direct := 0
  for v in pool do
    if mask &&& v == arm then
      total := total + 1
      if available.contains v then direct := direct + 1
  return (total, direct)

private def stage (k i : Nat) : Nat × (Nat × Nat) × (Nat × Nat) := Id.run do
  let l := fun j => table (k := k) (left j)
  let r := fun j => table (k := k) (right j)
  let out := fun j => table (k := k) (bit goubinPhi j)
  let available := (List.range k).map l ++ (List.range k).map r ++ (List.range (i+1)).map out
  let pool := candidates k available
  let ones := (1 <<< (2^(2*k))) - 1
  let target := out (i+1)
  unless secure k target do panic! "output distribution"
  let u := r i ^^^ l (i+1)
  let v := (if i == 0 then 0 else out i) ^^^ l (i+1)
  let x := l i
  let nx := ones ^^^ x
  unless pool.contains u && pool.contains v && secure k (x &&& u) && secure k (nx &&& v) &&
      ((x &&& u) ^^^ (nx &&& v)) == target do panic! "selection"
  return (pool.size, matchCounts k x target available pool, matchCounts k nx target available pool)

private def search (k : Nat) := (List.range (k-1)).map (stage k)

#guard search 3 == [(134, (1, 0), (4, 1)), (168, (1, 0), (1, 0))]
#guard search 4 == [(258, (1, 0), (4, 1)), (312, (1, 0), (1, 0)), (384, (1, 0), (1, 0))]
#guard search 5 == [(422, (1, 0), (4, 1)), (496, (1, 0), (1, 0)),
    (588, (1, 0), (1, 0)), (690, (1, 0), (1, 0))]

end MaskingTest.RandomFreeB2AAlt.Selection
