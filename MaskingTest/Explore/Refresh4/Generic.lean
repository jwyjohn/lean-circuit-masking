/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.Refresh4.Checker

/-!
# Comparison of the checkers with the generic decision procedure for three shares

The generic decision procedure of the library enumerates all sets of wires. For three shares and
order 2 it needs about 20 seconds. For four shares and order 3 it is too slow. Thus the
evaluations for four shares use the two checkers of `MaskingTest.Explore.Refresh4.Checker`.
-/

namespace MaskingTest.Refresh4

open Masking Cslib.Circuits MaskingTest

-- A gadget that is 2-SNI: 3 shares and 3 random bits.
#guard decide (IsSNI (gadget 1 (ringRefresh 3 1)) 2)
#guard agrees (ringRefresh 3 1) 1
#guard (linViolation (ringRefresh 3 1) 2).isNone && (distViolation (ringRefresh 3 1) 2).isNone
-- A gadget that is not 2-SNI: 3 shares and 2 random bits.
#guard !decide (IsSNI (gadget 1 (refreshMasks 3 1)) 2)
#guard (linViolation (refreshMasks 3 1) 2).isSome && (distViolation (refreshMasks 3 1) 2).isSome

end MaskingTest.Refresh4
