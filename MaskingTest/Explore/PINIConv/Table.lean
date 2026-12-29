/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Checks by evaluation for the table of conversions and for the composed circuits

These checks are compiled evaluations (`#guard`). They are not proofs.

* The secure additions `secAdd` and `secAddRipple` under PINI, two shares, `k = 1, 2`.
* The circuit `logA2B 2`: gates, random words, correctness, 1-SNI, 1-PINI.
* Gates and random words of `coronB2A 3 3`, `cgvA2B 3 3` and `bczB2A 3 3`.
* The pair `b2aThenA2B 2 2` and the refresh before a conversion, two shares.
-/

namespace MaskingTest.PINIConv

open Masking Masking.PINIConv Cslib.Circuits

/-! ### The secure additions -/

#guard !fastIsPINI (secAdd 2 1) 1
#guard (secAdd 2 1).size == 13
#guard !fastIsPINI (secAdd 2 2) 1
#guard fastIsNI (secAdd 2 2) 1
#guard fastIsPINI (secAddRipple 2 1) 1
#guard !fastIsPINI (secAddRipple 2 2) 1

/-! ### The logarithmic A2B with a refresh -/

#guard (logA2B 2).size == 28 * ksRounds 2 - 1
#guard (logA2B 2).randCount == 4
#guard decide (Implements ((logA2B 2).toGadget (wordInterp 2)) (addEncoding 2 (BitVec 2))
  (xorEncoding 2 2) fun s => s)
#guard fastIsSNI (logA2B 2) 1
#guard fastIsPINI (logA2B 2) 1
#guard fastIsPINI (ksA2B 0) 1
#guard fastIsPINI (ksA2B 1) 1
#guard !fastIsPINI (ksA2B 2) 1

/-! ### Three shares: the costs of the PINI conversions of the tree -/

#guard ((coronB2A 3 3).size, (coronB2A 3 3).randCount) == (coronGates 3 + 1, coronRand 3)
#guard ((cgvA2B 3 3).size, (cgvA2B 3 3).randCount) == (cgvA2BGates 3 3 + 1, cgvA2BRand 3 3)
#guard ((coronB2A 3 3).size, (coronB2A 3 3).randCount) == (42, 11)
#guard ((cgvA2B 3 3).size, (cgvA2B 3 3).randCount) == (175, 24)
#guard ((bczB2A 3 3).size, (bczB2A 3 3).randCount) == (36, 7)
#eval ((coronB2A 3 3).size, (coronB2A 3 3).randCount)
#eval ((cgvA2B 3 3).size, (cgvA2B 3 3).randCount)
#eval ((bczB2A 3 3).size, (bczB2A 3 3).randCount)

/-! ### Composed circuits with two shares -/

#guard (b2aThenA2B 2 2).size == (coronB2A 2 2).size + (cgvA2B 2 2).size
#guard (refreshThen (oneWordB2A 2)).size == 2 + 7
#guard (refreshThen (oneWordB2A 2)).randCount == 2
#guard fastIsPINI (refreshThen (oneWordB2A 2)) 1

end MaskingTest.PINIConv
