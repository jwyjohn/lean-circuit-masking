import Masking.Explore.PINILimits.Tight

/-! Check the intermediate order two with four shares. -/

namespace MaskingTest.PINILimits

open Masking Masking.PINILimits

private def b2a := evenMaskB2AAt (show 2 ≤ 3 by decide) 2
private def a2b := evenMaskA2BAt (show 2 ≤ 3 by decide) 2

-- Each wire is an output. Compare every pair with the canonical input
-- that keeps just its two indices. Equal indices also test single probes.
private def pairs {t : ℕ} (G : Gadget (Fin 1) (Fin 1) 4 4 (BitVec 2)
    (Fin t → EvenWord 2) (Fin 4)) : Bool :=
  decide (∀ (i j : Fin 4) (x : Fin 4 → BitVec 2),
    let y := fun l => if l = i ∨ l = j then x l else 0
    let obs := fun z r => (G.output (fun _ => z) r 0 i, G.output (fun _ => z) r 0 j)
    SameDist (obs x) (obs y))

#guard pairs b2a
#guard pairs a2b
#guard Fintype.card (Fin 2 → EvenWord 2) == 4
#guard !pairs (evenMaskB2AAt (show 1 ≤ 3 by decide) 2)
#guard !pairs (evenMaskA2BAt (show 1 ≤ 3 by decide) 2)

end MaskingTest.PINILimits
