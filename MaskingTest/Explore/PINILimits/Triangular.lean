/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Triangular

/-! The prefix tape at three shares and width two. -/

namespace Masking.PINILimits.PrefixTape

#guard Fintype.card (Tape 2 2) == 8
#guard decide (∀ (x : Fin 3 → BitVec 2) (j : Fin 3) (r : Fin j.val → EvenWord 2),
  xorSum (sharing j x r) = total x j)
#guard decide (Implements (triangular 2 2) (addEncoding 3 (BitVec 2))
  (xorEncoding 3 2) fun s => s)

end Masking.PINILimits.PrefixTape
