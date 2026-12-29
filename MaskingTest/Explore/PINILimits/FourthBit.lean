/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Parity

/-!
# A fourth column after the two carry layers

Restrict the three arithmetic words to two low bits. Each lower correction
is any triple sharing its required bit by XOR. The three last cells can use
arbitrary truth tables of two adjacent local views. Each view has the low
and middle arithmetic bits and both correction bits. The Boolean bits
are functions of this same view. Solve all the resulting equations over
the field with two elements by elimination.
-/

namespace Masking.PINILimits

namespace FourthBit

private def bit (x i : Nat) := (x >>> i) &&& 1

private def split (b r i : Nat) : Nat :=
  if i < 2 then bit r i else b ^^^ bit r 0 ^^^ bit r 1

private def equation (x y z r s : Nat) : Nat := Id.run do
  let secret := x + y + z
  let a := bit secret 1 ^^^ bit x 1 ^^^ bit y 1 ^^^ bit z 1
  let b := bit secret 2
  let view := fun i => #[x,y,z][i]! + 4 * split a r i + 8 * split b s i
  let mut row := bit secret 3
  for i in [:3] do
    let j := 1 + 256*i + 16 * view i + view ((i+1)%3)
    row := row ||| (1 <<< j)
  return row

private def eliminate : Nat × Nat × Nat × Nat := Id.run do
  let mut pivots := Array.replicate 769 0
  let mut proofs := Array.replicate 769 0
  let mut witness := 0
  let mut rank := 0
  let mut rows := 0
  let mut conflicts := 0
  for x in [:4] do
    for y in [:4] do
      for z in [:4] do
        for r in [:4] do
          for s in [:4] do
            let mut v := equation x y z r s
            let mut w := 1 <<< rows
            rows := rows + 1
            for _ in [:769] do
              if v ≤ 1 then break
              let i := v.log2
              if pivots[i]! == 0 then
                pivots := pivots.set! i v
                proofs := proofs.set! i w
                rank := rank + 1
                v := 0
                break
              v := v ^^^ pivots[i]!
              w := w ^^^ proofs[i]!
            if v == 1 then
              conflicts := conflicts + 1
              if witness == 0 then witness := w
  return (rows, rank, conflicts, witness)

#eval eliminate

end FourthBit

end Masking.PINILimits
