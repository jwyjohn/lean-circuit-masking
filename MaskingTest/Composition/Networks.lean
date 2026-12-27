/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Checks of the networks: outputs and graph conditions

This file is not a part of the default build. Use `lake build MaskingTest.Composition.Networks`.
Each check is an evaluation by the compiler. It is not a proof.
-/

namespace MaskingTest.Composition

open Masking Masking.Network

/-! ### Outputs on small parameters -/

#guard decide (Implements ((squareRefresh 2 2).select fun _ : Fin 1 => .inr 0) (xorEncoding 2 2)
  (xorEncoding 2 2) (fun s _ => s 0))
#guard decide (Implements ((sumProduct 2 1).select fun _ : Fin 1 => .inr 0) (xorEncoding 2 1)
  (xorEncoding 2 1) (fun s _ => (s 0 ^^^ s 1) &&& (s 0 ^^^ s 2)))
#guard decide (Implements ((sumProductPINI 2 1).select fun _ : Fin 1 => .inr 0) (xorEncoding 2 1)
  (xorEncoding 2 1) (fun s _ => (s 0 ^^^ s 1) &&& (s 0 ^^^ s 2)))
-- The final XOR output of `swapXor` gives the secret in each share.
#guard decide (∀ (x : Fin 1 → Fin 2 → Bool) (j : Fin 2),
  swapXor.toGadget.output x ((PUnit.unit, ()), ()) (.inr 0) j = (x 0 0 ^^ x 0 1))

/-! ### The number of cells and of edges -/

#guard (squareRefresh 3 4).cells.length == 2 && Fintype.card (squareRefresh 3 4).Edge == 3
#guard (sumProduct 3 4).cells.length == 4 && Fintype.card (sumProduct 3 4).Edge == 7
#guard (sumProductPINI 3 4).cells.length == 3 && Fintype.card (sumProductPINI 3 4).Edge == 6
#guard (squareIsw 3 4).cells.length == 1 && Fintype.card (squareIsw 3 4).Edge == 2

/-! ### The condition `SinglePath` -/

#guard decide ((squareRefresh 3 4).SinglePath oneInput)
#guard decide ((sumProduct 3 4).SinglePath oneInput)
-- Without a strong cell, the two networks have two paths from `x` to the multiplication.
#guard !decide ((squareRefresh 3 4).SinglePath fun _ => false)
#guard !decide ((sumProduct 3 4).SinglePath fun _ => false)
#guard !decide ((squareIsw 3 4).SinglePath oneInput)
#guard !decide (swapXor.SinglePath fun _ => false)

/-! ### The condition `SingleUse`

The decision procedure of `SingleUse` decides if each cell is a refresh. -/

#guard decide (swapXor.SingleUse 1)
#guard !decide ((squareIsw 2 1).SingleUse 1)
#guard !decide ((sumProduct 2 1).SingleUse 1)
#guard decide ((squareRefresh 2 1).SingleUse 1)

end MaskingTest.Composition
