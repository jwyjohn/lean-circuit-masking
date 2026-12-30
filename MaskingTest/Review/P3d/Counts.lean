/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIMixed.RobustRecB2A

/-!
# The two measured tables for the registered conversions

Each guard reads the three counts from the emitted programs. The last
column uses the depth formulas. The examples use proved cost identities
to check the derived rows without constructing the sixteen-share programs.
-/

namespace MaskingTest.Review.P3d
open Masking Masking.PINIMixed

private def row (n k : ℕ) :=
  let a := robustRecA2B n k
  let b := robustRecB2A n k
  ((a.size, a.regCount, a.randCount, treeDepth n k),
   (b.size, b.regCount, b.randCount, maskDepth n k))

#guard row 2 32 == ((350,180,10,12), (766,415,22,25))
#guard row 3 32 == ((1157,582,40,24), (2128,1127,75,37))
#guard row 4 32 == ((2120,1040,80,24), (3792,1939,149,37))
#guard row 8 32 == ((9960,4720,440,36), (16436,8015,755,49))
#guard row 2 64 == ((420,216,12,14), (914,495,26,29))
#guard row 3 64 == ((1388,698,48,28), (2542,1345,89,43))
#guard row 4 64 == ((2544,1248,96,28), (4534,2317,177,43))
#guard row 8 64 == ((11952,5664,528,42), (19676,9591,899,57))

private def resources {n k : ℕ} (c : RegisteredConversion n k) :=
  (c.size, c.regCount, c.randCount, c.depth regCost)

private theorem derived (k : ℕ) :
    let j := ksRounds k
    let g := 18*j*480 - j*64
    let r := 8*j*480 + 2*j*64
    let w := j*480 - j*64
    let t := treeDepth 16 k
    let m := maskDepth 16 k
    (resources (robustRecA2B 16 k), resources (robustRecB2A 16 k)) =
      ((g,r,w,t), (31 + (16*t + g + Pipeline.Prefix.addGates 16 k) + 271 + 15*(1+m),
       16*t + r + Pipeline.Prefix.addRegs 16 k + 16 + 15*m,
       15 + (w + Pipeline.Prefix.addWords 16 k + 120), m)) := by
  obtain ⟨a,b,c,d⟩ := robustRecA2B_cost 16 k
  obtain ⟨e,f,g,h⟩ := robustRecB2A_cost 16 k
  obtain ⟨x,y,z,_⟩ := robustRecA2B_pow 4 k
  change (robustRecA2B 16 k).size = _ at x
  change (robustRecA2B 16 k).regCount = _ at y
  change (robustRecA2B 16 k).randCount = _ at z
  dsimp only [resources]
  rw [e,f,g,h,ite_eq_right (by decide : 16 ≠ 0), intervalMaskGates, intervalMaskRegs,
    intervalMaskWords, ← a, ← b, ← c, d, x, y, z]
  rfl

example : (resources (robustRecA2B 16 32), resources (robustRecB2A 16 32)) =
    ((42880,19840,2080,48), (67904,31971,3415,61)) := by
  rw [derived]
  decide

example : (resources (robustRecA2B 16 64), resources (robustRecB2A 16 64)) =
    ((51456,23808,2496,56), (81350,38297,4071,71)) := by
  rw [derived]
  decide

#guard ((robustRecB2A 3 4).randCount, (robustKsB2A 3 4).randCount) == (33,41)

end MaskingTest.Review.P3d
