/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util
import Masking.Gadgets.Coron17.HighOrder
import Masking.Gadgets.CGV14.Conversion

/-!
# Checks of the uniform output sharings of the two conversions

Each check uses all the random values and compares the counts of all the output sharings of the
secret. The inputs are some fixed sharings. These checks use compiled evaluation. They are not
proofs. The theorems are `Masking.coronB2A_isUniform_output` and
`Masking.cgvA2B_isUniform_output`.

The last check is a control. The output sharing of the secure addition is not uniform.
-/

namespace MaskingTest.CGV14

open Masking Cslib.Circuits

/-- The output sharing of the Boolean to arithmetic conversion is uniform for the input `x`. -/
def uniformB2A (n k : ℕ) (x : Fin 1 → Fin n → BitVec k) : Bool :=
  decide (IsUniform fun ρ : Fin (coronB2A n k).randCount → BitVec k =>
    (⟨(gadget k (coronB2A n k)).output x ρ 0, coronB2A_implements n k x ρ 0⟩ :
      (addEncoding n (BitVec k)).Sharing (xorSum (x 0))))

/-- The output sharing of the arithmetic to Boolean conversion is uniform for the input `x`. -/
def uniformA2B (n k : ℕ) (x : Fin 1 → Fin n → BitVec k) : Bool :=
  decide (IsUniform fun ρ : Fin (cgvA2B n k).randCount → BitVec k =>
    (⟨(gadget k (cgvA2B n k)).output x ρ 0, cgvA2B_implements n k x ρ 0⟩ :
      (xorEncoding n k).Sharing (∑ j, x 0 j)))

#guard [0, 1, 6, 11].all fun c => uniformB2A 2 2 fun _ j => BitVec.ofNat 2 (c / 4 ^ j.val)
#guard [0, 3, 5].all fun c => uniformB2A 3 1 fun _ j => BitVec.ofNat 1 (c / 2 ^ j.val)
#guard [0, 1, 6, 11].all fun c => uniformA2B 2 2 fun _ j => BitVec.ofNat 2 (c / 4 ^ j.val)

-- The secure addition is not SNI, and its output sharing is not uniform.
#guard !decide (IsUniform fun ρ : Fin (secAdd 2 2).randCount → BitVec 2 =>
  (⟨(gadget 2 (secAdd 2 2)).output (fun _ _ => 0) ρ 0,
    secAdd_implements 2 2 (fun _ _ => 0) ρ 0⟩ : (xorEncoding 2 2).Sharing _))

end MaskingTest.CGV14
