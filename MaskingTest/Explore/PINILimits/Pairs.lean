/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Tight

/-! Check a correction sharing and small marginal constraints at width three. -/

namespace Masking.PINILimits.PairTest

private abbrev B := BitVec 3

private def masks (r : B) : Fin 4 → B :=
  let x := if r.getLsbD 0 then (2 : B) else 0
  let y := if r.getLsbD 1 then (4 : B) else 0
  let z := r.getLsbD 2
  ![x ^^^ y, if z then 6 else 0, x ^^^ (if z then 2 else 0), y ^^^ (if z then 4 else 0)]

#guard decide (∀ r, xorSum (masks r) = 0)
#guard decide (∀ i : Fin 4, ∀ e : B, par e = false → ∃ s : B, ∀ r : B,
  masks (r ^^^ s) 0 = masks r 0 ^^^ e ∧ (i ≠ 0 → masks (r ^^^ s) i = masks r i))

private def apart (op : B → B → B) (a b : B) : Bool :=
  [0,2,4,6].all fun v => v == 0 || v == a || v == b || v == op a b

#guard !(List.finRange 8).any fun a => (List.finRange 8).any fun b =>
  (List.finRange 8).any fun c =>
    let x := BitVec.ofFin a
    let y := BitVec.ofFin b
    let z := BitVec.ofFin c
    apart (· + ·) x y && apart (· + ·) x z && apart (· + ·) y z

#guard decide (∀ a b c d : B, ¬ (apart (· ^^^ ·) a b ∧ apart (· ^^^ ·) a c ∧
  apart (· ^^^ ·) a d ∧ apart (· ^^^ ·) b c ∧ apart (· ^^^ ·) b d ∧ apart (· ^^^ ·) c d))

-- Twelve tapes. Translate each output so the sum of its values is zero.
-- Then the number of odd values of a pair sum cannot be zero or eight.
#guard decide (∀ e o : Fin 4, e.val + o.val = 3 →
  (∑ v : B, (if par v then o.val else e.val) • v) = 0 → o.val = 1 ∨ o.val = 3)

-- The cube estimate gives equality for eight tapes at width three.
-- At larger tested widths it already excludes one word.
#guard (2 ^ (3-1)) ^ 3 == 8 ^ 2
#guard (List.range 29).all fun j =>
  let k := j + 4
  (2 ^ k) ^ 2 < (2 ^ (k-1)) ^ 3

end Masking.PINILimits.PairTest
