/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures
public import Masking.Security.Relations

/-!
# Multiplication gadgets

## Main definitions

* `Masking.iswMul n k`: the multiplication of Ishai, Sahai and Wagner on `k`-bit words with `n`
  shares. The multiplication is the bitwise AND. The cost is `n ^ 2` AND gates and
  `n * (n - 1) / 2` random values. The gadget is `(n - 1)`-SNI.
* `Masking.domAnd`: the first-order AND gadget with domain-oriented masking on bits.
  It has two shares and one random bit.

## References

* Y. Ishai, A. Sahai, D. Wagner, *Private Circuits: Securing Hardware against Probing Attacks*,
  CRYPTO 2003.
* G. Barthe et al., *Strong Non-Interference and Type-Directed Higher-Order Masking*, CCS 2016.
* H. Groß, S. Mangard, T. Korak, *Domain-Oriented Masking*, TIS 2016.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### The ISW multiplication -/

section ISW

variable {k inputCount : ℕ}

/-- The pairs `(i, j)` with `i < j < n`, in the sequence of the algorithm. -/
def iswPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map fun j => (i, j)

/-- For each pair `(i, j)` with `i < j`: a new random value `r i j`, and the value
`r j i = (r i j ⊕ a i ∧ b j) ⊕ a j ∧ b i`. The result is the table of these wires. -/
def iswPairsM (base : ℕ) (as bs : List WireId) :
    List (ℕ × ℕ) → BuildM (wordSignature k) inputCount (List ((ℕ × ℕ) × WireId))
  | [] => pure []
  | (i, j) :: rest => do
      let ai ← getWire as i
      let aj ← getWire as j
      let bi ← getWire bs i
      let bj ← getWire bs j
      let r ← freshRand base
      let t ← Word.and ai bj
      let u ← Word.xor r t
      let v ← Word.and aj bi
      let w ← Word.xor u v
      let tail ← iswPairsM base as bs rest
      pure (((i, j), r) :: ((j, i), w) :: tail)

/-- The ISW multiplication of two lists of share wires. -/
def iswMulM (base : ℕ) (as bs : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let n := as.length
  let table ← iswPairsM base as bs (iswPairs n)
  (List.range n).mapM fun i => do
    let ai ← getWire as i
    let bi ← getWire bs i
    let c ← Word.and ai bi
    let rs := ((List.range n).filter (· ≠ i)).filterMap fun j => table.lookup (i, j)
    rs.foldlM (fun c r => Word.xor c r) c

end ISW

/-- The program of the ISW multiplication. -/
def iswMulBody (n k : ℕ) :
    BuildM (wordSignature k) (2 * n + n * (n - 1) / 2) (List (List WireId)) := do
  let cs ← iswMulM (randId 2 n 0) (shareIds n 0) (shareIds n 1)
  pure [cs]

/-- The ISW multiplication with `n` shares on `k`-bit words. -/
def iswMul (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (n * (n - 1) / 2) (iswMulBody n k)

theorem iswMul_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (n * (n - 1) / 2) (iswMulBody n k) = true := by
  sorry

/-- The cost is `3 * n ^ 2 - 2 * n` gates. -/
theorem iswMul_size (n k : ℕ) : (iswMul n k).size + 2 * n = 3 * n * n := by
  sorry

/-- The cost is `n ^ 2` AND gates. -/
theorem iswMul_xorNonlinearCount (n k : ℕ) : (iswMul n k).xorNonlinearCount = n * n := by
  sorry

/-- Correctness: the gadget computes the bitwise AND of the secrets. -/
theorem iswMul_implements (n k : ℕ) :
    Implements ((iswMul n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 &&& s 1) := by
  sorry

/-- The ISW multiplication is `(n - 1)`-SNI (Barthe et al., CCS 2016). -/
theorem iswMul_isSNI (n k : ℕ) : IsSNI ((iswMul n k).toGadget (wordInterp k)) (n - 1) := by
  sorry

/-- The ISW multiplication is not PINI: a cross product uses two share indices. -/
theorem iswMul_not_isPINI (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ¬ IsPINI ((iswMul n k).toGadget (wordInterp k)) 1 := by
  sorry

/-! ### The first-order AND gadget with domain-oriented masking -/

/-- The program of the first-order AND gadget with domain-oriented masking. -/
def domAndBody : BuildM boolSignature (2 * 2 + 1) (List (List WireId)) := do
  let a₀ := shareId 2 0 0
  let a₁ := shareId 2 0 1
  let b₀ := shareId 2 1 0
  let b₁ := shareId 2 1 1
  let z ← freshRand (randId 2 2 0)
  let p₀₀ ← Bit.and a₀ b₀
  let p₀₁ ← Bit.and a₀ b₁
  let p₁₀ ← Bit.and a₁ b₀
  let p₁₁ ← Bit.and a₁ b₁
  let q₀₁ ← Bit.xor p₀₁ z
  let q₁₀ ← Bit.xor p₁₀ z
  let c₀ ← Bit.xor p₀₀ q₀₁
  let c₁ ← Bit.xor p₁₁ q₁₀
  pure [[c₀, c₁]]

/-- The first-order AND gadget with domain-oriented masking. -/
def domAnd : MaskedCircuit boolSignature (Fin 2) (Fin 1) 2 2 :=
  MaskedCircuit.build 2 2 2 1 1 domAndBody

theorem domAnd_buildOk : MaskedCircuit.buildOk 2 2 2 1 1 domAndBody = true := by
  sorry

theorem domAnd_size : domAnd.size = 8 := by
  sorry

theorem domAnd_andCount : domAnd.andCount = 4 := by
  sorry

/-- Correctness: the gadget computes the AND of the secrets. -/
theorem domAnd_implements :
    Implements (domAnd.toGadget boolInterp) (boolEncoding 2) (boolEncoding 2)
      (fun s _ => s 0 && s 1) := by
  sorry

/-- The gadget is SNI for the order one. -/
theorem domAnd_isSNI : IsSNI (domAnd.toGadget boolInterp) 1 := by
  sorry

/-- The gadget is first-order probing secure. -/
theorem domAnd_isProbingSecure : IsProbingSecure (domAnd.toGadget boolInterp) (boolEncoding 2) 1 := by
  sorry

/-- The gadget is not PINI: a cross-domain product uses two share indices. -/
theorem domAnd_not_isPINI : ¬ IsPINI (domAnd.toGadget boolInterp) 1 := by
  sorry

end Masking
