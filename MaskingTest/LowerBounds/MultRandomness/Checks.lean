/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks by evaluation for the randomness bound

The checks are evaluations by the compiler. They are not proofs.

* The definitions `HasBiaffineOutputs` and `IsLooseNI` give the expected values for small gadgets.
* The output shares of a non-interfering multiplication are uniform for the zero sharings. This is
  the main step of the proof of the bound `d ≤ m`.
* An AND gadget with two shares and no random bit is first-order probing secure, but it is not
  first-order non-interfering. Thus the bound is not true for probing security.
-/

namespace MaskingTest.MultRandomness

open Masking Masking.MultRandomness Cslib.Circuits

/-! ### The definitions -/

-- The gadgets `domMul 2` and `domMul 3` satisfy Condition 5.2. The gadget `domMul 2` is NI.
#guard decide (HasBiaffineOutputs ((domMul 2).toGadget (modInterp 2)))
#guard decide (HasBiaffineOutputs ((domMul 3).toGadget (modInterp 3)))
#guard decide (IsLooseNI ((domMul 2).toGadget (modInterp 2)) 1)
#guard decide (IsNI ((domMul 2).toGadget (modInterp 2)) 1)

-- Controls for `IsBiaffine`. A square is not biaffine modulo 3, but it is biaffine modulo 2.
#guard !decide (IsBiaffine (fun a _ : Fin 1 → ZMod 3 => a 0 * a 0))
#guard decide (IsBiaffine (fun a _ : Fin 1 → ZMod 2 => a 0 * a 0))
#guard !decide (IsBiaffine (fun a _ : Fin 2 → ZMod 2 => a 0 * a 1))
#guard decide (IsBiaffine (fun a b : Fin 2 → ZMod 3 => a 0 * b 1 + 2 * a 1 + b 0 + 1))

/-! ### The output shares are uniform for the zero sharings -/

#guard decide (IsUniform fun r (j : Fin 1) =>
  ((domMul 3).toGadget (modInterp 3)).output 0 r 0 j.succ)
#guard decide (IsUniform fun r (j : Fin 2) =>
  (gadget 1 (iswMul 3 1)).output (fun _ _ => 0) r 0 j.succ)
#guard decide (IsUniform fun r (j : Fin 3) =>
  (gadget 1 (iswMul 4 1)).output (fun _ _ => 0) r 0 j.succ)

/-! ### Probing security is not sufficient -/

/-- An AND gadget with two shares and no random bit:
`c₀ = (a₀ ∧ b₀) ⊕ (a₀ ∨ ¬b₁)`, `c₁ = (a₁ ∧ b₀) ⊕ (a₁ ∨ ¬b₁)`.
The formula is the formula in Section 4 of `docs/research/04-lower-bounds-and-complexity.md`.
That note gives the paper of Biryukov, Dinu, Le Corre, Udovenko as the source. This file does not
compare the formula with the paper. The basis has no OR gate. Thus the gadget computes
`a ∨ ¬b` as `¬(¬a ∧ b)`. -/
def noRandBody : BuildM boolSignature (2 * 2 + 0) (List (List WireId)) := do
  let a₀ := shareId 2 0 0
  let a₁ := shareId 2 0 1
  let b₀ := shareId 2 1 0
  let b₁ := shareId 2 1 1
  let p₀ ← Bit.and a₀ b₀
  let n₀ ← Bit.not a₀
  let m₀ ← Bit.and n₀ b₁
  let o₀ ← Bit.not m₀
  let c₀ ← Bit.xor p₀ o₀
  let p₁ ← Bit.and a₁ b₀
  let n₁ ← Bit.not a₁
  let m₁ ← Bit.and n₁ b₁
  let o₁ ← Bit.not m₁
  let c₁ ← Bit.xor p₁ o₁
  pure [[c₀, c₁]]

/-- The AND gadget with two shares and no random bit. -/
def noRand : MaskedCircuit boolSignature (Fin 2) (Fin 1) 2 2 :=
  MaskedCircuit.build 2 2 2 1 0 noRandBody

/-- The sets with one wire. They are sufficient for the order one. -/
def singles (W : Type) [Fintype W] [DecidableEq W] : Finset (Finset W) :=
  Finset.univ.image fun w => {w}

#guard MaskedCircuit.buildOk 2 2 2 1 0 noRandBody
#guard noRand.randCount = 0
#guard decide (Implements (noRand.toGadget boolInterp) (boolEncoding 2) (boolEncoding 2)
  (fun s _ => s 0 && s 1))
-- First-order probing security: the distribution of each wire does not depend on the secrets.
#guard decide (∀ P ∈ singles (Option (Wire noRand.inputCount noRand.size)),
  ∀ s s' : Fin 2 → Bool,
    SameDist
      (fun p : ((i : Fin 2) → (boolEncoding 2).Sharing (s i)) × (Fin 0 → Bool) =>
        (noRand.toGadget boolInterp).obs P (fun i => (p.1 i).1) p.2)
      (fun p : ((i : Fin 2) → (boolEncoding 2).Sharing (s' i)) × (Fin 0 → Bool) =>
        (noRand.toGadget boolInterp).obs P (fun i => (p.1 i).1) p.2))
-- The output share 0 is not simulatable from one share of each input. Thus the gadget is not NI.
#guard !decide (∃ S : Fin 2 → Finset (Fin 2), (∀ i, (S i).card ≤ 1) ∧
  Simulatable ((noRand.toGadget boolInterp).obs {noRand.out 0 0}) S)

end MaskingTest.MultRandomness
