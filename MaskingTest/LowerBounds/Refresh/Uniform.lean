/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks of the uniformity and instances of the randomness lower bound

The `#guard` checks are evaluations by the compiler. The `example` declarations are kernel-checked.
They show that the hypotheses of the lower bounds hold for gadgets of the library.

Use `lake build MaskingTest.LowerBounds.Refresh.Uniform`.
-/

namespace MaskingTest.LowerBounds.Refresh

open Masking Cslib.Circuits

/-! ### Uniform output sharings -/

/-- For each input, the output sharing is a uniformly random sharing of the secret. -/
def uniformOutput {n : Nat} (c : MaskedCircuit (wordSignature 1) (Fin 1) (Fin 1) n n) : Bool :=
  decide (∀ x : Fin 1 → Fin n → BitVec 1,
    HasUniformOutput (gadget 1 c) x 0 (xorEncoding n 1) (xorSum (x 0)))

#guard uniformOutput (refreshThree 1)
#guard uniformOutput (fullRefresh 3 1)
-- `RefreshMasks` with three shares is uniform, but it is not 2-SNI.
#guard uniformOutput (refreshMasks 3 1)
#guard !uniformOutput (oneRandRefresh 1)

/-! ### The hypotheses of the general statement -/

#guard decide (xorEncoding 3 2).IsShareBijective
#guard decide (addEncoding 3 (ZMod 3)).IsShareBijective
#guard decide (boolEncoding 3).IsShareBijective
#guard decide (OutputsSimulatable (gadget 1 (refreshMasks 3 1)) 2)
#guard !decide (OutputsSimulatable (gadget 1 (refreshMasks 3 1)) 3)
#guard decide (OutputsSimulatable (gadget 1 (oneRandRefresh 1)) 1)
#guard !decide (OutputsSimulatable (gadget 1 (oneRandRefresh 1)) 2)

/-! ### A refresh with additive masking modulo 3 -/

/-- The refresh `y₀ = x₀ + r`, `y₁ = x₁ - r` modulo 3. -/
def addRefreshTwo : MaskedCircuit (modSignature 3) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 do
    let r ← freshRand (randId 1 2 0)
    let y₀ ← emitL .add [shareId 2 0 0, r]
    let y₁ ← emitL .sub [shareId 2 0 1, r]
    pure [[y₀, y₁]]

#guard decide (Implements (addRefreshTwo.toGadget (modInterp 3)) (addEncoding 2 (ZMod 3))
  (addEncoding 2 (ZMod 3)) (fun s => s))
#guard decide (IsSNI (addRefreshTwo.toGadget (modInterp 3)) 1)

/-! ### The hypotheses hold for gadgets of the library -/

example (n k : ℕ) (hk : 1 ≤ k) : n - 1 ≤ (fullRefresh n k).randCount :=
  (fullRefresh n k).le_randCount_of_xorRefresh hk (fullRefresh_isSNI n k)
    (fullRefresh_implements n k)

example (n k : ℕ) (x : Fin 1 → Fin n → BitVec k) (T : Finset (Fin n)) (hT : T.card < n) :
    IsUniform (fun r => T.restrict (((fullRefresh n k).toGadget (wordInterp k)).output x r 0)) :=
  (fullRefresh_isSNI n k).isUniform_xorRefresh (fullRefresh_implements n k) x T hT

example (n k : ℕ) (hk : 1 ≤ k) : n - 1 ≤ (iswMul n k).randCount :=
  (iswMul n k).le_randCount_of_xorAnd hk (iswMul_isSNI n k) (iswMul_implements n k)

example (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (goubinSNI k).randCount :=
  (goubinSNI k).le_randCount_of_b2a hk (goubinSNI_isSNI k) (goubinSNI_implements k)

example (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : n - 1 ≤ (bczB2A n k).randCount :=
  (bczB2A n k).le_randCount_of_b2a hk (bczB2A_isSNI n k hn) (bczB2A_implements n k hn)

-- The general statement, for the bit-level basis.
example : 1 ≤ domAnd.randCount :=
  domAnd.le_randCount_of_isSNI boolInterp domAnd_isSNI domAnd_implements
    (boolEncoding_isShareBijective 2) (boolEncoding_isShareBijective 2).isSurjective 0
    (fun v => ⟨fun _ => v, by simp⟩)

end MaskingTest.LowerBounds.Refresh
