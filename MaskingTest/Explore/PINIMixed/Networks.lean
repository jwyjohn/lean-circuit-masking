/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking

/-!
# Evaluations for the mixed networks

The compiled checks compare the closed cost formulas with the network counts on small
parameters. The kernel examples also instantiate the circuit construction and the change
of share count.

The last part examines the adder `Masking.secAdd` of the library with the fast checker
`Masking.FastCheck.fastIsPINI`. The checker has a proof (`Masking.FastCheck.fastIsPINI_iff`), but
the results here are evaluations of compiled code.
-/

namespace MaskingTest.PINIMixed

open Masking Masking.PINIMixed Masking.FastCheck

/-! ### Single circuits and a change of share count -/

example (k : ℕ) : (goubinAdder k).Realizable adderOut :=
  convAdder_realizable (B := goubinB2AOneRand k) (A := goubinA2BOneRand k)
    (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinB2AOneRand_buildOk k))
    (MaskedCircuit.complete_build _ _ _ _ _ _)
    (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (goubinA2BOneRand_buildOk k))
    (MaskedCircuit.complete_build _ _ _ _ _ _)

example (n k m : ℕ) :
    let S := coronCgvArx n k 3 5 (fun _ => (0 : Fin 1)) m
    S.net.Realizable fun i : Fin 2 => if i = 0 then S.px else S.py :=
  arxRounds_realizable (B := coronB2A n k) (A := cgvA2B n k)
    (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (coronB2A_buildOk n k))
    (MaskedCircuit.complete_build _ _ _ _ _ _)
    (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (cgvA2B_buildOk n k))
    (MaskedCircuit.complete_build _ _ _ _ _ _) 3 5 (fun _ => (0 : Fin 1)) m

#guard decide (Implements (remaskChain 2 1).toGadget (addEncoding 2 (BitVec 1))
  (addEncoding 2 (BitVec 1)) fun s => s)

example : IsProbingSecure (remaskChain 3 8).toGadget (addEncoding 3 (BitVec 8)) 2 :=
  remaskChain_isProbingSecure 2 8

/-! ### Types -/

#guard decide ((convAdder (Conv.goubinB2A 4) (Conv.goubinA2B 4)).WellTyped fun _ => .bool)
-- An arithmetic input for a Boolean to arithmetic conversion is a type error.
#guard !decide ((convAdder (Conv.goubinB2A 4) (Conv.goubinA2B 4)).WellTyped fun _ => .arith)
#guard decide ((goubinArx (r := 2) 4 1 2 (fun i => ⟨i % 2, Nat.mod_lt _ (by decide)⟩) 3).net.WellTyped
  fun _ => .bool)

/-! ### The cost of the adder through the arithmetic domain -/

-- Two shares: `5 * k + 21` gates, 3 random words.
#guard (List.range 9).all fun k =>
  (goubinAdder (k + 1)).gates == 5 * (k + 1) + 21 && (goubinAdder (k + 1)).rands == 3
-- A network with a high-order conversion is not evaluated here: a `Conv` has a `Fintype`
-- instance for its random space, and the compiled code enumerates this space.
-- The values of the proved formulas `coronCgvAdder_gates` and `coronCgvAdder_rands` for
-- 2, 3, 4 shares and the width 8: (gates, random words).
#eval (List.range 3).map fun i =>
  let n := i + 2
  (2 * (coronGates n + 1) + n + (cgvA2BGates n 8 + 1), 2 * coronRand n + cgvA2BRand n 8)
#eval ((goubinAdder 8).gates, (goubinAdder 8).rands)
-- The adder `secAdd` of the library for the same parameters.
#eval (List.range 3).map fun i => ((secAdd (i + 2) 8).size, (secAdd (i + 2) 8).randCount)

/-! ### The cost of the rounds -/

/-- Two round keys, used in turn. -/
def keys : ℕ → Fin 2 := fun i => ⟨i % 2, Nat.mod_lt _ (by decide)⟩

#guard (List.range 5).all fun m =>
  (goubinArx 8 3 5 keys m).net.gates == m * (5 * 8 + 37) &&
  (goubinArx 8 3 5 keys m).net.rands == 3 * m

-- The values of the proved formulas `coronCgvArx_gates` and `coronCgvArx_rands` for one round
-- with 2, 3, 4 shares and the width 8: (gates, random words).
#eval (List.range 3).map fun i =>
  let n := i + 2
  (2 * (coronGates n + 1) + (cgvA2BGates n 8 + 1) + 9 * n, 2 * coronRand n + cgvA2BRand n 8)

/-! ### The function of the rounds -/

-- The function `arxFn` on one example, width 8: `x = 0x12`, `y = 0x34`, key `0xff`.
#guard arxFn 3 5 (0xff#8) (0x12#8, 0x34#8) ==
  ((((0x12#8).rotateRight 3) + 0x34#8) ^^^ 0xff#8,
    (0x34#8).rotateLeft 5 ^^^ ((((0x12#8).rotateRight 3) + 0x34#8) ^^^ 0xff#8))

/-! ### Is `secAdd` PINI? -/

-- Check the shared Goubin carry recurrence at two small widths.
#guard fastIsPINI (secAdd 2 1) 1 == false
#guard fastIsPINI (secAdd 2 2) 1 == false
-- The ripple adder: 1-PINI for the width 1 (no carry), not for the width 2.
#guard fastIsPINI (secAddRipple 2 1) 1 == true
#guard fastIsPINI (secAddRipple 2 2) 1 == false

end MaskingTest.PINIMixed
