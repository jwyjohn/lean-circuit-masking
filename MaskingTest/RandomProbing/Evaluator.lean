/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# An evaluator for failure coefficients

This file has functions for the checks by evaluation. It has no theorem.

The decision procedure of the library examines each set of wires for each pair of secrets.
It is too slow for more than approximately ten wires.
This evaluator is faster because it uses two facts:

* a superset of a failure set is a failure set, thus the evaluator makes only the sets that are
  not failure sets, and it extends each one with one more wire at a time;
* the observation on `P ∪ {w}` refines the observation on `P`, thus one pass over the samples
  is sufficient for each set.

The evaluator is not verified. The file `MaskingTest.RandomProbing.Checks` compares it with the
decision procedure of the library on small gadgets, and with one published list of coefficients.
-/

namespace MaskingTest.RandomProbing

open Masking Cslib.Circuits

/-- The table of all wire values of a gadget.
A row is one sample: one tuple of input shares and one tuple of random values. -/
structure Table where
  /-- The number of wires. -/
  wires : Nat
  /-- An upper bound for the wire values: each value is smaller than `base`. -/
  base : Nat
  /-- The number of input sharings. -/
  inputs : Nat
  /-- The number of shares of each input. -/
  shares : Nat
  /-- The number of tuples of input shares. -/
  tuples : Nat
  /-- For each row: the number of the tuple of input shares. -/
  tupleOf : Array Nat
  /-- For each wire and for each row: the value of the wire. -/
  value : Array (Array Nat)
  /-- The wire numbers of the shares of the first output. -/
  outs : Array Nat

/-- Digit `i` of `v` in the base `b`. -/
def digit (b v i : Nat) : Nat := v / b ^ i % b

/-- Make the table of a gadget. The function `ofNat` enumerates the values, and `toNat` is its
inverse. The list `ws` gives the wires. -/
def Table.make {V W : Type} [DecidableEq W] {m n o r : Nat}
    (G : Gadget (Fin m) (Fin 1) n o V (Fin r → V) W) (base : Nat) (ofNat : Nat → V)
    (toNat : V → Nat) (ws : Array W) : Table :=
  let tuples := base ^ (m * n)
  let rands := base ^ r
  let rows := tuples * rands
  { wires := ws.size
    base, inputs := m, shares := n, tuples
    tupleOf := (Array.range rows).map (· / rands)
    value := ws.map fun w => (Array.range rows).map fun q =>
      toNat (G.wire w (fun i j => ofNat (digit base (q / rands) (n * i.val + j.val)))
        (fun l => ofNat (digit base (q % rands) l.val)))
    outs := ((List.finRange o).map fun j => ws.toList.idxOf (G.out 0 j)).toArray }

/-- The wires of a program in the sequence of their identifiers. The constant wire `none` is not
in the list. -/
def allWires (inputCount size : Nat) : Array (Option (Wire inputCount size)) :=
  ((List.finRange inputCount).map fun i => some (.input i)).toArray ++
    ((List.finRange size).map fun i => some (.gate i)).toArray

/-- The table of a word-level circuit. -/
def wordTable {k m n o : Nat} (c : MaskedCircuit (wordSignature k) (Fin m) (Fin 1) n o) : Table :=
  Table.make (c.toGadget (wordInterp k)) (2 ^ k) (BitVec.ofNat k) BitVec.toNat
    (allWires c.inputCount c.size)

/-- The table of a bit-level circuit. -/
def bitTable {m n o : Nat} (c : MaskedCircuit boolSignature (Fin m) (Fin 1) n o) : Table :=
  Table.make (c.toGadget boolInterp) 2 (· == 1) Bool.toNat (allWires c.inputCount c.size)

/-- The number of the rows of each case. -/
def countCases (cases : Nat) (caseOf : Array Nat) : Array Nat :=
  caseOf.foldl (fun acc a => acc.set! a (acc[a]! + 1)) (Array.replicate cases 0)

/-- A condition on the distributions of the observations. The rows have a case (for example the
secret). The condition holds if one of the groupings is correct: for each two cases in one
group, the observation has the same distribution.

The cases can have different numbers of rows. A case without rows gives no constraint. This is
the convention of `Masking.SameDist`. -/
structure Condition where
  /-- The number of cases. -/
  cases : Nat
  /-- The case of each row. -/
  caseOf : Array Nat
  /-- The groupings. Each one gives the group of each case. -/
  groupings : List (Array Nat)
  /-- The number of the rows of each case. -/
  sizes : Array Nat := countCases cases caseOf

/-- The condition of probing security: the case is the tuple of the secrets, and all cases are in
one group. The function `dec` decodes the shares of one input. -/
def secretCondition (T : Table) (dec : List Nat → Nat) : Condition :=
  let secret (u : Nat) : Nat := (List.range T.inputs).foldl (fun acc i =>
    acc * T.base + dec ((List.range T.shares).map fun j => digit T.base u (T.shares * i + j))) 0
  let table := (Array.range T.tuples).map secret
  { cases := T.base ^ T.inputs
    caseOf := T.tupleOf.map (table[·]!)
    groupings := [Array.replicate (T.base ^ T.inputs) 0] }

/-- The sublists with `t` elements. -/
def choose : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: l, t + 1 => (choose l t).map (a :: ·) ++ choose l (t + 1)

/-- All lists of length `m` with elements in `l`. -/
def lists {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 => l.flatMap fun a => (lists l m).map (a :: ·)

/-- The condition of simulation from at most `t` shares of each input: the case is the tuple of
the input shares. There is one grouping for each selection of exactly `min t T.shares` shares of
each input. Smaller selections are not necessary: a simulation from some shares is also a
simulation from more shares (`Masking.Simulatable.mono`). -/
def shareCondition (T : Table) (t : Nat) : Condition :=
  { cases := T.tuples
    caseOf := T.tupleOf
    groupings := (lists (choose (List.range T.shares) (min t T.shares)) T.inputs).map fun sel =>
      (Array.range T.tuples).map fun u =>
        (sel.zipIdx.flatMap fun p => p.1.map fun j => digit T.base u (T.shares * p.2 + j)).foldl
          (fun acc d => acc * T.base + d) 0 }

/-- The classes of the rows for one set of wires: two rows are in one class if all wires of the
set have the same values. -/
structure Classes where
  /-- The number of classes. -/
  count : Nat
  /-- The class of each row. -/
  classOf : Array Nat

/-- Add one wire to a set. -/
def Classes.refine (T : Table) (c : Classes) (w : Nat) : Classes := Id.run do
  let vals := T.value[w]!
  let mut ids := Array.replicate (c.count * T.base) 0
  let mut next := 0
  let mut out := Array.emptyWithCapacity c.classOf.size
  for r in [0:c.classOf.size] do
    let key := c.classOf[r]! * T.base + vals[r]!
    let id := ids[key]!
    if id = 0 then
      next := next + 1
      ids := ids.set! key next
      out := out.push (next - 1)
    else
      out := out.push (id - 1)
  return { count := next, classOf := out }

/-- Examine the condition for one set of wires. The function compares probabilities: it multiplies
the count of one case by the number of the rows of the other case, as `Masking.SameDist`. -/
def Condition.holds (C : Condition) (c : Classes) : Bool := Id.run do
  let mut counts := Array.replicate (C.cases * c.count) 0
  for r in [0:c.classOf.size] do
    let i := C.caseOf[r]! * c.count + c.classOf[r]!
    counts := counts.set! i (counts[i]! + 1)
  let table := counts
  return C.groupings.any fun g => Id.run do
    -- The first case with a row is the reference for its group.
    let mut first : Array (Option Nat) := Array.replicate (g.foldl max 0 + 1) none
    for a in [0:C.cases] do
      let sa := C.sizes[a]!
      if sa != 0 then
        match first[g[a]!]! with
        | none => first := first.set! g[a]! (some a)
        | some b =>
          let sb := C.sizes[b]!
          for v in [0:c.count] do
            if table[a * c.count + v]! * sb != table[b * c.count + v]! * sa then
              return false
    return true

/-- The number of the sets that are not failure sets, for each size `0, …, bound`.

The function counts the positions that it selects from the list `leaking`. If a wire is in this
list more than one time, each occurrence is a separate leaking copy of the wire. The wires of
`fixed` are always in the observation. They do not count for the size. -/
partial def secureCounts (T : Table) (C : Condition) (leaking fixed : List Nat) (bound : Nat) :
    Array Nat :=
  let start := fixed.foldl (Classes.refine T) { count := 1, classOf := T.tupleOf.map fun _ => 0 }
  if C.holds start then
    go start leaking 0 (Array.replicate (bound + 1) 0)
  else
    Array.replicate (bound + 1) 0
where
  /-- Count the set with the classes `c` and all its extensions with wires of `cands`. -/
  go (c : Classes) (cands : List Nat) (size : Nat) (acc : Array Nat) : Array Nat :=
    let acc := acc.set! size (acc[size]! + 1)
    if size = bound then acc
    else
      let good := (cands.map fun w => (w, c.refine T w)).filter fun p => C.holds p.2
      visit good size acc
  /-- Visit each good extension. The later good extensions are the next candidates. -/
  visit (good : List (Nat × Classes)) (size : Nat) (acc : Array Nat) : Array Nat :=
    match good with
    | [] => acc
    | p :: rest => visit rest size (go p.2 (rest.map (·.1)) (size + 1) acc)

/-- The failure coefficients `c 0, …, c bound`. -/
def coeffs (T : Table) (C : Condition) (leaking fixed : List Nat) (bound : Nat) : List Nat :=
  (secureCounts T C leaking fixed bound).toList.zipIdx.map fun p =>
    Nat.fast_choose leaking.length p.2 - p.1

/-- The failure sets of the size `size` as lists of wire numbers. -/
def failureSets (T : Table) (C : Condition) (leaking : List Nat) (size : Nat) : List (List Nat) :=
  let start : Classes := { count := 1, classOf := T.tupleOf.map fun _ => 0 }
  (choose leaking size).filter fun P => !C.holds (P.foldl (Classes.refine T) start)

/-- All sets of wires of `leaking` that are not failure sets. Each set is an increasing list. -/
partial def safeSets (T : Table) (C : Condition) (leaking : List Nat) : List (List Nat) :=
  go { count := 1, classOf := T.tupleOf.map fun _ => 0 } [] leaking
where
  /-- The set `P` with the classes `c`, and all its extensions with wires of `cands`. -/
  go (c : Classes) (P cands : List Nat) : List (List Nat) :=
    P :: visit P ((cands.map fun w => (w, c.refine T w)).filter fun p => C.holds p.2)
  /-- Visit each good extension of `P`. -/
  visit (P : List Nat) (good : List (Nat × Classes)) : List (List Nat) :=
    match good with
    | [] => []
    | p :: rest => go p.2 (P ++ [p.1]) (rest.map (·.1)) ++ visit P rest

/-- The sets of the list that are not a proper subset of a set of the list. -/
def maximalSets (l : List (List Nat)) : List (List Nat) :=
  l.filter fun P => !l.any fun Q => P.length < Q.length && P.all Q.contains

/-- The minimal failure sets, from the list `safe` of all sets that are not failure sets. A
minimal failure set `Q` is not in the list, but `Q` without one element is in the list, for each
element. -/
def minimalFailureSets (T : Table) (safe : List (List Nat)) : List (List Nat) :=
  let ext := safe.flatMap fun P =>
    ((List.range T.wires).filter fun w => P.all (· < w)).map fun w => P ++ [w]
  ext.filter fun Q => !safe.contains Q && Q.all fun w => safe.contains (Q.filter (· != w))

/-- All wires of a table. -/
def Table.all (T : Table) : List Nat := List.range T.wires

/-- The wires that are not output wires. This is the convention of Belaïd et al. (2020).

The function removes each wire number that is an output. In `goubinB2A` and `goubinA2B`, the
input share with the number 1 is also an output share. Thus the function also removes this input
wire. It does not add a separate copy of the input. -/
def Table.internal (T : Table) : List Nat := T.all.filter fun w => !T.outs.contains w

/-- The XOR of a list of numbers. -/
def decXor (l : List Nat) : Nat := l.foldl (· ^^^ ·) 0

/-- The sum of a list of numbers modulo `2 ^ k`. -/
def decAdd (k : Nat) (l : List Nat) : Nat := l.sum % 2 ^ k

end MaskingTest.RandomProbing
