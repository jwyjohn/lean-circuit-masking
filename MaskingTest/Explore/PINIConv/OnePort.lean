/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINIConv.WordSaving
import Masking.Tools.FastCheck.Decide

namespace Masking.PINIConv

private def shared {k : ℕ} (c : Rec.Circuit 2 k) : Rec.Circuit 2 k :=
  ⟨c.inputCount,1,c.size,c.program,fun i => (c.src i).map id (fun _ => 0),c.out⟩

#guard [1,2,3].all fun k =>
  [piniRecA2B 2 k,sparseRecA2B 2 k,pairRecA2B 2 k].all fun c =>
    !fastIsPINI (shared c) 1 && decide (Implements ((shared c).toGadget (wordInterp k))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) fun s => s)

end Masking.PINIConv
