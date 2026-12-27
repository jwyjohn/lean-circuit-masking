/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Robust.Circuit

/-!
# A fast evaluation of the robust notions for the order one

The decision procedures of the library are too slow for a circuit with approximately 30 wires.
This file evaluates the circuit one time for each input and for each random value. It keeps the
values of all wires as the bits of one natural number. Then it compares distributions.

The checks use the conditions of `Masking.isRobustNI_one_iff` and of the related statements.
These conditions are equivalent to the notions for the order one. The code of this file has no
proof. A result of this file is an evaluation, not a theorem.
-/

namespace MaskingTest.Robust

open Masking Cslib.Circuits

/-- The values of all wires for all inputs, and the observed wires of each probe. -/
structure Table where
  /-- The number of input sharings. -/
  m : Nat
  /-- The number of shares. -/
  n : Nat
  /-- The mask of the observed wires, for the probe on each wire. -/
  ext : Array Nat
  /-- The mask of the observed wires, for the output shares with each index. -/
  out : Array Nat
  /-- The values of all wires: first index the input shares, second index the random bits. -/
  vals : Array (Array Nat)

/-- The table of a circuit on bits for an extension map. Bit `n * i + j` of the first index is
share `j` of input `i`. -/
def tableOf {σ : Signature.{0}} {m n o : Nat} (c : MaskedCircuit σ (Fin m) (Fin o) n n)
    (I : Interpretation σ Bool)
    (ext : Option (Wire c.inputCount c.size) → Finset (Option (Wire c.inputCount c.size))) :
    Table :=
  let count := c.inputCount + c.size
  let mask (s : Finset (Option (Wire c.inputCount c.size))) : Nat :=
    (List.range count).foldl
      (fun acc a => if resolve c.inputCount c.size a ∈ s then acc ||| (1 <<< a) else acc) 0
  let extArr := ((List.range count).map fun a => mask (ext (resolve _ _ a))).toArray
  let idOf (w : Option (Wire c.inputCount c.size)) : Nat := (w.map Wire.toId).getD count
  let outArr := ((List.finRange n).map fun j =>
    (List.finRange o).foldl (fun acc k => acc ||| extArr.getD (idOf (c.out k j)) 0) 0).toArray
  let value (x r : Nat) : Nat :=
    let v := c.inputVec (fun i j => x.testBit (n * i.val + j.val)) (fun q => r.testBit q.val)
    let g := (c.program.evalVector I v).toArray
    let low := (List.finRange c.inputCount).foldl
      (fun acc a => if v a then acc ||| (1 <<< a.val) else acc) 0
    (List.range c.size).foldl
      (fun acc j => if g.getD j false then acc ||| (1 <<< (c.inputCount + j)) else acc) low
  { m, n, ext := extArr, out := outArr
    vals := ((List.range (2 ^ (m * n))).map fun x =>
      ((List.range (2 ^ c.randCount)).map fun r => value x r).toArray).toArray }

namespace Table

/-- The distribution of the observed values for one input: a sorted list. -/
def dist (t : Table) (obs x : Nat) : List Nat :=
  ((t.vals.getD x #[]).toList.map (· &&& obs)).mergeSort

/-- The observation depends only on the input shares in the mask `s`. The check compares each
input with the input that has zeros at all other positions. -/
def simulatable (t : Table) (obs s : Nat) : Bool :=
  (List.range t.vals.size).all fun x => t.dist obs x == t.dist obs (x &&& s)

/-- The mask of the shares with the index `j` of all inputs. -/
def indexMask (t : Table) (j : Nat) : Nat :=
  (List.range t.m).foldl (fun acc i => acc ||| (1 <<< (t.n * i + j))) 0

/-- All masks with at most one share of each input. -/
def oneShareMasks (t : Table) : List Nat :=
  (List.range t.m).foldl (fun acc i =>
    acc ++ acc.flatMap fun s => (List.range t.n).map fun j => s ||| (1 <<< (t.n * i + j))) [0]

/-- The secrets of an input for Boolean masking. -/
def secret (t : Table) (x : Nat) : List Bool :=
  (List.range t.m).map fun i =>
    (List.range t.n).foldl (fun acc j => acc ^^ x.testBit (t.n * i + j)) false

/-- Robust probing security for the order one, for Boolean masking. -/
def probing (t : Table) : Bool :=
  let xs := List.range t.vals.size
  let classes := (xs.map t.secret).eraseDups.map fun s => xs.filter fun x => t.secret x == s
  t.ext.toList.eraseDups.all fun obs =>
    ((classes.map fun c => (c.flatMap (t.dist obs)).mergeSort).eraseDups).length ≤ 1

/-- Robust non-interference for the order one. -/
def ni (t : Table) : Bool :=
  t.ext.toList.eraseDups.all fun obs => t.oneShareMasks.any (t.simulatable obs)

/-- Robust strong non-interference for the order one, for a circuit with one output sharing. -/
def sni (t : Table) : Bool := t.ni && t.out.all fun obs => t.simulatable obs 0

/-- Robust probe-isolating non-interference for the order one. -/
def pini (t : Table) : Bool :=
  (t.ext.toList.eraseDups.all fun obs =>
    (List.range t.n).any fun j => t.simulatable obs (t.indexMask j)) &&
  (List.range t.n).all fun j => t.simulatable (t.out.getD j 0) (t.indexMask j)

/-- The four notions: probing security, NI, SNI, PINI. -/
def notions (t : Table) : Bool × Bool × Bool × Bool := (t.probing, t.ni, t.sni, t.pini)

/-- The identifiers of the wires that each probe observes. -/
def extIds (t : Table) : List (List Nat) :=
  t.ext.toList.map fun s => (List.range t.ext.size).filter fun a => s.testBit a

end Table

end MaskingTest.Robust
