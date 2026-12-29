/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIModQ.Tree
import Masking.Tools.FastCheck.Circuit

/-! # Circuit sizes and boundary cases for the balanced conversion -/

namespace MaskingTest.Review.P5b

open Masking Masking.PINIModQ

private def measured (k q : ℕ) :=
  (List.range' 2 7).map fun n =>
    let a := a2bQ n k q
    let b := recA2BQ n k q
    (a.size, a.randCount, b.size, b.randCount)

#guard measured 13 3329 == [
  (220, 26, 220, 26), (1005, 150, 729, 104), (2704, 444, 1358, 208),
  (5665, 980, 2396, 390), (10236, 1830, 3554, 598), (16765, 3066, 4952, 858),
  (25600, 4760, 6470, 1144)]

#guard measured 24 8380417 == [
  (268, 32, 268, 32), (1233, 186, 891, 128), (3328, 552, 1662, 256),
  (6985, 1220, 2936, 480), (12636, 2280, 4358, 736), (20713, 3822, 6076, 1056),
  (31648, 5936, 7942, 1408)]

private def lastValue (n k q a : ℕ) :=
  let c := recA2BQ n k q
  let row := FastCheck.execute c (wordInterp k)
    (fun _ j => if j.val + 1 = n then BitVec.ofNat k a else 0)
    (fun j => BitVec.ofNat k (j.val + 1))
  (xorSum fun j => row.read (c.out 0 j)).toNat

#guard (List.range' 2 6).all fun n =>
  lastValue n 3 5 0 == lastValue n 3 5 3 &&
  lastValue n 3 6 1 == lastValue n 3 6 3 &&
  lastValue n 3 7 2 == lastValue n 3 7 3 &&
  lastValue n 3 9 1 == lastValue n 3 9 0 &&
  lastValue n 3 8 7 == 7 && lastValue n 3 16 7 == 7

#guard lastValue 1 3 3 4 == 4
#guard lastValue 2 3 3 6 == 3

end MaskingTest.Review.P5b
