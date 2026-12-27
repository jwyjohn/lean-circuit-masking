/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks with one probe for circuits with two shares

These functions are for a circuit with two shares and 2-bit words. The checks range over all inputs
and masks. They can stop when the result is determined. They do not use the `Decidable` instances of
`IsNI` and `IsSNI`, because these instances compare each pair of inputs. The function `local1` compares each input with one
representative: the input with the value zero at each share outside the set `S`. This is the same
condition, because the equality of distributions is transitive.
-/

namespace MaskingTest.CGV14

open Masking Cslib.Circuits

/-- The input shares with the number `c`, for two shares and 2-bit words.
The shares outside the list `S` are zero. -/
def shares {m : Nat} (S : List (Nat × Nat)) (c : Nat) : Fin m → Fin 2 → BitVec 2 := fun i j =>
  if (i.val, j.val) ∈ S then BitVec.ofNat 2 (c / 4 ^ (2 * i.val + j.val)) else 0

/-- All the share positions of `m` inputs with two shares. -/
def positions (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => [(i, 0), (i, 1)]

/-- The number of occurrences of each value of the wire `w`, for all the random values. -/
def counts {m : Nat} (c : MaskedCircuit (wordSignature 2) (Fin m) (Fin 1) 2 2)
    (w : Option (Wire c.inputCount c.size)) (x : Fin m → Fin 2 → BitVec 2) : List Nat :=
  let vs := (List.range (4 ^ c.randCount)).map fun r =>
    ((gadget 2 c).wire w x fun q => BitVec.ofNat 2 (r / 4 ^ q.val)).toNat
  (List.range 4).map vs.count

/-- The distribution of the wire value of `w` depends on the shares in `S` only. -/
def local1 {m : Nat} (c : MaskedCircuit (wordSignature 2) (Fin m) (Fin 1) 2 2)
    (w : Option (Wire c.inputCount c.size)) (S : List (Nat × Nat)) : Bool :=
  (List.range (4 ^ (2 * m))).all fun x =>
    counts c w (shares (positions m) x) == counts c w (shares S x)

/-- The sets with at most one share of each of `m` inputs. -/
def small : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | m + 1 => (small m).flatMap fun S => [S, (m, 0) :: S, (m, 1) :: S]

/-- The input wires and the gates of a circuit. -/
def wires {m : Nat} (c : MaskedCircuit (wordSignature 2) (Fin m) (Fin 1) 2 2) :
    List (Option (Wire c.inputCount c.size)) :=
  (List.finRange c.inputCount).map (fun i => some (.input i)) ++
    (List.finRange c.size).map fun j => some (.gate j)

/-- For each wire, the distribution of the wire value depends on at most one share of each input. This
is 1-NI. -/
def ni1 {m : Nat} (c : MaskedCircuit (wordSignature 2) (Fin m) (Fin 1) 2 2) : Bool :=
  (wires c).all fun w => (small m).any (local1 c w)

/-- For each output share, the distribution of the wire value does not depend on the inputs. Together
with `ni1`, this is 1-SNI. -/
def outputs1 {m : Nat} (c : MaskedCircuit (wordSignature 2) (Fin m) (Fin 1) 2 2) : Bool :=
  (List.finRange 2).all fun j => local1 c (c.out 0 j) []

end MaskingTest.CGV14
