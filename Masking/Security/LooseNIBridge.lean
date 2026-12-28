/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Folklore.LooseNI
public import Masking.LowerBounds.MultRandomness.Condition

/-!
# Loose non-interference in the multiplication bounds

Both definitions allow the simulator to use at most `t` shares of each input
for every set of at most `t` probes.
-/

@[expose] public section

namespace Masking

/-- The two definitions of loose NI agree for every gadget and order. -/
theorem isLooseNI_iff_multRandomness {ι κ V R W : Type*} {nI nO : ℕ}
    [Fintype R] [DecidableEq V] (G : Gadget ι κ nI nO V R W) (t : ℕ) :
    IsLooseNI G t ↔ MultRandomness.IsLooseNI G t :=
  Iff.rfl

end Masking
