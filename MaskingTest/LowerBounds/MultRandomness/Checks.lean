/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Checks by evaluation for the randomness bound

The checks are evaluations by the compiler. They are not proofs.

* The definitions `HasBiaffineOutputs` and `IsLooseNI` give the expected values for small gadgets.
* For the input with all shares equal to zero, the output shares `1, …, d` of a non-interfering
  multiplication are jointly uniform. This is the main step of the proof of the bound `d ≤ m`. All
  `d + 1` output shares together are not uniform.
* The hypotheses of the bound are necessary: a sum gadget is non-interfering and has no random value.
* The notions `IsLooseNI` and `IsNI` are different for a gadget without wires for the input shares.
* An AND gadget with two shares and no random bit is first-order probing secure, but it is not
  first-order non-interfering. Thus the bound is not true for probing security.
-/

namespace MaskingTest.MultRandomness

open Masking Masking.MultRandomness Cslib.Circuits

/-! ### The definitions -/

-- The gadgets `domMul 2` and `domMul 3` satisfy Condition 5.2. The gadget `domMul 2` is NI.
#guard decide (HasBiaffineOutputs ((domMul 2).toGadget (modInterp 2)))
#guard decide (HasBiaffineOutputs ((domMul 3).toGadget (modInterp 3)))
#guard decide (Masking.MultRandomness.IsLooseNI ((domMul 2).toGadget (modInterp 2)) 1)
#guard decide (IsNI ((domMul 2).toGadget (modInterp 2)) 1)

-- Controls for `IsBiaffine`. A square is not biaffine modulo 3, but it is biaffine modulo 2.
#guard !decide (IsBiaffine (fun a _ : Fin 1 → ZMod 3 => a 0 * a 0))
#guard decide (IsBiaffine (fun a _ : Fin 1 → ZMod 2 => a 0 * a 0))
#guard !decide (IsBiaffine (fun a _ : Fin 2 → ZMod 2 => a 0 * a 1))
#guard decide (IsBiaffine (fun a b : Fin 2 → ZMod 3 => a 0 * b 1 + 2 * a 1 + b 0 + 1))

-- The mixed difference is not the coefficient of `a b` for a function that is not biaffine: the
-- function `a² b` modulo 3 has the mixed difference 1.
#guard mixedCoeff (fun a b : Fin 1 → ZMod 3 => a 0 * a 0 * b 0) 0 0 = 1
#guard !decide (IsBiaffine (fun a b : Fin 1 → ZMod 3 => a 0 * a 0 * b 0))

/-- A gadget with one wire: the sum of two shares. The shares are not wires. -/
def sumWire : Gadget (Fin 1) (Fin 0) 3 0 (ZMod 2) (Fin 0 → ZMod 2) (Fin 1) where
  wire _ x _ := x 0 0 + x 0 1
  out k _ := k.elim0

-- One probe needs two shares. The loose notion for the order two permits this.
#guard decide (Masking.MultRandomness.IsLooseNI sumWire 2)
#guard !decide (IsNI sumWire 2)

/-! ### The output shares for the zero input

The input has all shares equal to zero. The output shares `1, …, d` are jointly uniform. -/

#guard decide (IsUniform fun r (j : Fin 1) =>
  ((domMul 3).toGadget (modInterp 3)).output 0 r 0 j.succ)
#guard decide (IsUniform fun r (j : Fin 2) =>
  (gadget 1 (iswMul 3 1)).output (fun _ _ => 0) r 0 j.succ)
#guard decide (IsUniform fun r (j : Fin 3) =>
  (gadget 1 (iswMul 4 1)).output (fun _ _ => 0) r 0 j.succ)
-- The two output shares together are not uniform. Their sum is constant.
#guard !decide (IsUniform fun r (j : Fin 2) =>
  ((domMul 3).toGadget (modInterp 3)).output 0 r 0 j)

/-! ### A sum needs no randomness

The function `a + b` is surjective, but it does not satisfy `mul 0 b = 0`. The bound does not hold. -/

#guard decide (IsNI (gadget 1 (addGadget 2 1)) 1)
#guard decide (Implements (gadget 1 (addGadget 2 1)) (addEncoding 2 (BitVec 1))
  (addEncoding 2 (BitVec 1)) (fun s _ => s 0 + s 1))
#guard (addGadget 2 1).randCount = 0

/-! ### A type with one element needs no randomness

The lower bound needs a value type with two or more elements: `k > 0` for words and `q > 1` for the
arithmetic modulo `q`. The circuits here have no gate. They give the shares of the first input. -/

/-- The circuit without a gate on words of zero bits. -/
def trivialWord : MaskedCircuit (wordSignature 0) (Fin 2) (Fin 1) 2 2 :=
  MaskedCircuit.build 2 2 2 1 0 (pure [[0, 1]])

/-- The circuit without a gate modulo 1. -/
def trivialMod : MaskedCircuit (modSignature 1) (Fin 2) (Fin 1) 2 2 :=
  MaskedCircuit.build 2 2 2 1 0 (pure [[0, 1]])

#guard trivialWord.randCount = 0
#guard decide (Implements (gadget 0 trivialWord) (xorEncoding 2 0) (xorEncoding 2 0)
  (fun s _ => s 0 &&& s 1))
#guard decide (IsNI (gadget 0 trivialWord) 1)
#guard trivialMod.randCount = 0
#guard decide (Implements (trivialMod.toGadget (modInterp 1)) (addEncoding 2 (ZMod 1))
  (addEncoding 2 (ZMod 1)) (fun s _ => s 0 * s 1))
#guard decide (IsNI (trivialMod.toGadget (modInterp 1)) 1)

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
