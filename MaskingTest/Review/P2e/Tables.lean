/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.Price
import Masking.Explore.PINIConv.ExactDepth

/-!
# Evaluation of the reported cost and depth pairs

Each cost row follows the five A2B columns and then the three B2A
columns. The depth rows use the order of `conversionDepths`.
-/

namespace MaskingTest.Review.P2e

open Masking Masking.PINIConv

private def costs (n k : ℕ) : List (ℕ × ℕ) :=
  [recA2B n k, xorRecA2B n k, piniRecA2B n k, sparseRecA2B n k, strongSparseA2B n k,
    recB2A n k, xorRecB2A n k, piniRecB2A n k].map fun c => (c.size, c.randCount)

#guard costs 2 32 == [(152,16), (127,16), (125,15), (124,15), (126,16),
  (302,31), (252,31), (127,16)]
#guard costs 3 32 == [(511,64), (425,64), (417,60), (415,60), (421,63),
  (862,108), (715,108), (421,62)]
#guard costs 4 32 == [(958,128), (795,128), (779,120), (775,120), (787,126),
  (1612,224), (1336,224), (958,156)]
#guard costs 6 32 == [(2530,368), (2093,368), (2047,345), (2040,345), (2070,360),
  (4038,608), (3336,608), (2625,467)]
#guard costs 8 32 == [(4630,704), (3823,704), (3735,660), (3723,660), (3779,688),
  (7344,1152), (6056,1152), (5097,947)]
#guard costs 16 32 == [(20318,3328), (16719,3328), (16303,3120), (16271,3120), (16511,3240),
  (31376,5248), (25792,5248), (23444,4662)]
#guard costs 2 64 == [(182,19), (151,19), (149,18), (148,18), (150,19),
  (362,37), (300,37), (151,19)]
#guard costs 3 64 == [(613,76), (506,76), (498,72), (496,72), (502,75),
  (1036,129), (853,129), (502,74)]
#guard costs 4 64 == [(1150,152), (947,152), (931,144), (927,144), (939,150),
  (1936,266), (1592,266), (1143,186)]
#guard costs 6 64 == [(3040,437), (2495,437), (2449,414), (2442,414), (2472,429),
  (4854,722), (3978,722), (3135,557)]
#guard costs 8 64 == [(5566,836), (4559,836), (4471,792), (4459,792), (4515,820),
  (8832,1368), (7224,1368), (6091,1130)]
#guard costs 16 64 == [(24446,3952), (19951,3952), (19535,3744), (19503,3744), (19743,3864),
  (37760,6232), (30784,6232), (28047,5568)]

#guard conversionDepths 2 32 == [(41,9), (38,6), (37,6), (42,9), (159,31)]
#guard conversionDepths 3 32 == [(91,18), (82,12), (79,12), (99,18), (380,62)]
#guard conversionDepths 4 32 == [(101,18), (90,12), (89,12), (174,27), (663,93)]
#guard conversionDepths 6 32 == [(171,27), (154,18), (151,18), (380,45), (1415,155)]
#guard conversionDepths 8 32 == [(201,27), (182,18), (181,18), (658,63), (2415,217)]
#guard conversionDepths 2 64 == [(49,11), (44,7), (43,7), (50,11), (319,63)]
#guard conversionDepths 3 64 == [(109,22), (95,14), (92,14), (119,22), (764,126)]
#guard conversionDepths 4 64 == [(121,22), (106,14), (105,14), (210,33), (1335,189)]
#guard conversionDepths 6 64 == [(205,33), (181,21), (178,21), (460,55), (2855,315)]
#guard conversionDepths 8 64 == [(241,33), (216,21), (215,21), (798,77), (4879,441)]

end MaskingTest.Review.P2e
