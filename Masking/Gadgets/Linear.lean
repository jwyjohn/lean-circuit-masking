/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Complexity.Measures
public import Masking.Security.Relations

/-!
# Share-wise gadgets and refresh gadgets

## Share-wise gadgets

An operation that is affine for the encoding has a share-wise gadget: gate `j` uses share `j`
of each input only. A share-wise gadget is NI and PINI for each order. It uses no randomness.

* `Masking.xorGadget n k`: the XOR of two Boolean sharings.
* `Masking.addGadget n k`: the sum of two arithmetic sharings.

## Refresh gadgets

A refresh gadget gives a new sharing of the same secret.

* `Masking.refreshMasks n k`: the refresh with `n - 1` random values. It is NI for each order.
  It is not SNI for three or more shares.
* `Masking.fullRefresh n k`: the refresh with `n * (n - 1) / 2` random values.
  It is `(n - 1)`-SNI.

## References

* Y. Ishai, A. Sahai, D. Wagner, *Private Circuits: Securing Hardware against Probing Attacks*,
  CRYPTO 2003.
* M. Rivain, E. Prouff, *Provably Secure Higher-Order Masking of AES*, CHES 2010.
* G. Barthe et al., *Strong Non-Interference and Type-Directed Higher-Order Masking*, CCS 2016.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-! ### Share-wise gadgets -/

/-- The program of the share-wise XOR. -/
def xorGadgetBody (n k : ℕ) : BuildM (wordSignature k) (2 * n + 0) (List (List WireId)) := do
  let outs ← (List.range n).mapM fun j => Word.xor (shareId n 0 j) (shareId n 1 j)
  pure [outs]

/-- The share-wise XOR of two Boolean sharings. -/
def xorGadget (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 0 (xorGadgetBody n k)

/-- The program of the share-wise addition. -/
def addGadgetBody (n k : ℕ) : BuildM (wordSignature k) (2 * n + 0) (List (List WireId)) := do
  let outs ← (List.range n).mapM fun j => Word.add (shareId n 0 j) (shareId n 1 j)
  pure [outs]

/-- The share-wise addition of two arithmetic sharings. -/
def addGadget (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 0 (addGadgetBody n k)

theorem xorGadget_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 0 (xorGadgetBody n k) = true := by
  sorry

theorem xorGadget_size (n k : ℕ) : (xorGadget n k).size = n := by
  sorry

theorem xorGadget_implements (n k : ℕ) :
    Implements ((xorGadget n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 ^^^ s 1) := by
  sorry

/-- The share-wise XOR is NI for each order. -/
theorem xorGadget_isNI (n k t : ℕ) : IsNI ((xorGadget n k).toGadget (wordInterp k)) t := by
  sorry

/-- The share-wise XOR is PINI for each order. -/
theorem xorGadget_isPINI (n k t : ℕ) : IsPINI ((xorGadget n k).toGadget (wordInterp k)) t := by
  sorry

/-- The share-wise XOR is not SNI: one output share uses one share of each input. -/
theorem xorGadget_not_isSNI (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ¬ IsSNI ((xorGadget n k).toGadget (wordInterp k)) 1 := by
  sorry

theorem addGadget_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 0 (addGadgetBody n k) = true := by
  sorry

theorem addGadget_size (n k : ℕ) : (addGadget n k).size = n := by
  sorry

theorem addGadget_implements (n k : ℕ) :
    Implements ((addGadget n k).toGadget (wordInterp k)) (addEncoding n (BitVec k))
      (addEncoding n (BitVec k)) (fun s _ => s 0 + s 1) := by
  sorry

/-- The share-wise addition is NI for each order. -/
theorem addGadget_isNI (n k t : ℕ) : IsNI ((addGadget n k).toGadget (wordInterp k)) t := by
  sorry

/-- The share-wise addition is PINI for each order. -/
theorem addGadget_isPINI (n k t : ℕ) : IsPINI ((addGadget n k).toGadget (wordInterp k)) t := by
  sorry

/-! ### RefreshMasks -/

section Refresh

variable {k inputCount : ℕ}

/-- Refresh a list of wires. Each wire but the last gets a new random value.
The last wire collects all the random values.
The result has the new wires in the same sequence. -/
def refreshLastM (base : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) :=
  match xs.getLast? with
  | none => pure []
  | some last => do
      let step := fun (acc : List WireId × WireId) (x : WireId) => do
        let r ← freshRand base
        let y ← Word.xor x r
        let a ← Word.xor acc.2 r
        pure (acc.1 ++ [y], a)
      let res ← xs.dropLast.foldlM step ([], last)
      pure (res.1 ++ [res.2])

/-- Refresh a list of wires. Each wire but the first gets a new random value.
The first wire collects all the random values.
The result has the new wires in the same sequence. -/
def refreshFirstM (base : ℕ) :
    List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | [] => pure []
  | x :: rest => do
      let step := fun (acc : WireId × List WireId) (y : WireId) => do
        let r ← freshRand base
        let y' ← Word.xor y r
        let a ← Word.xor acc.1 r
        pure (a, acc.2 ++ [y'])
      let res ← rest.foldlM step (x, [])
      pure (res.1 :: res.2)

end Refresh

/-- The program of `RefreshMasks`: the last share collects the random values. -/
def refreshMasksBody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + (n - 1)) (List (List WireId)) := do
  let ys ← refreshLastM (randId 1 n 0) (shareIds n 0)
  pure [ys]

/-- The gadget `RefreshMasks` with `n` shares and `n - 1` random values. -/
def refreshMasks (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (n - 1) (refreshMasksBody n k)

theorem refreshMasks_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (n - 1) (refreshMasksBody n k) = true := by
  sorry

/-- The cost is `2 * (n - 1)` gates. -/
theorem refreshMasks_size (n k : ℕ) : (refreshMasks n k).size = 2 * (n - 1) := by
  sorry

/-- Correctness: the refresh keeps the secret. -/
theorem refreshMasks_implements (n k : ℕ) :
    Implements ((refreshMasks n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s) := by
  sorry

/-- `RefreshMasks` is NI for each order. -/
theorem refreshMasks_isNI (n k t : ℕ) :
    IsNI ((refreshMasks n k).toGadget (wordInterp k)) t := by
  sorry

/-- `RefreshMasks` is PINI for each order. -/
theorem refreshMasks_isPINI (n k t : ℕ) :
    IsPINI ((refreshMasks n k).toGadget (wordInterp k)) t := by
  sorry

/-- Each set of at most `n - 1` output shares of `RefreshMasks` is simulatable from no input
shares: these output shares are uniform and independent. -/
theorem refreshMasks_outputs_simulatable (n k : ℕ) (O : Finset (Fin 1 × Fin n))
    (hO : O.card ≤ n - 1) :
    Simulatable
      (((refreshMasks n k).toGadget (wordInterp k)).obs
        (((refreshMasks n k).toGadget (wordInterp k)).outWires O))
      (fun _ => ∅) := by
  sorry

/-- `RefreshMasks` with three shares is not SNI for the order two. -/
theorem refreshMasks_three_not_isSNI (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSNI ((refreshMasks 3 k).toGadget (wordInterp k)) 2 := by
  sorry

/-! ### The full refresh -/

section FullRefresh

variable {k inputCount : ℕ}

/-- Add one random value to the wire at position `i` and to each later wire in turn.
This is the inner loop of the full refresh. -/
def fullRefreshInnerM (base : ℕ) (i : ℕ) :
    ℕ → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | 0, ys => pure ys
  | m + 1, ys => do
      -- The inner loop index is `j = ys.length - (m + 1)`.
      let j := ys.length - (m + 1)
      let r ← freshRand base
      let yi ← getWire ys i
      let yi' ← Word.xor yi r
      let yj ← getWire ys j
      let yj' ← Word.xor yj r
      fullRefreshInnerM base i m ((ys.set i yi').set j yj')

/-- The outer loop of the full refresh. -/
def fullRefreshOuterM (base : ℕ) :
    ℕ → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | 0, ys => pure ys
  | m + 1, ys => do
      -- The outer loop index is `i = ys.length - (m + 1)`.
      let i := ys.length - (m + 1)
      let ys ← fullRefreshInnerM base i m ys
      fullRefreshOuterM base m ys

/-- The full refresh of a list of wires: for each pair `i < j`, one new random value goes to
wire `i` and to wire `j`. -/
def fullRefreshM (base : ℕ) (xs : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) :=
  fullRefreshOuterM base xs.length xs

end FullRefresh

/-- The program of the full refresh. -/
def fullRefreshBody (n k : ℕ) :
    BuildM (wordSignature k) (1 * n + n * (n - 1) / 2) (List (List WireId)) := do
  let ys ← fullRefreshM (randId 1 n 0) (shareIds n 0)
  pure [ys]

/-- The full refresh with `n` shares and `n * (n - 1) / 2` random values. -/
def fullRefresh (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  MaskedCircuit.build 1 n n 1 (n * (n - 1) / 2) (fullRefreshBody n k)

theorem fullRefresh_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (n * (n - 1) / 2) (fullRefreshBody n k) = true := by
  sorry

/-- The cost is `n * (n - 1)` gates. -/
theorem fullRefresh_size (n k : ℕ) : (fullRefresh n k).size = n * (n - 1) := by
  sorry

/-- Correctness: the refresh keeps the secret. -/
theorem fullRefresh_implements (n k : ℕ) :
    Implements ((fullRefresh n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s => s) := by
  sorry

/-- The full refresh is `(n - 1)`-SNI (Barthe et al., CCS 2016). -/
theorem fullRefresh_isSNI (n k : ℕ) :
    IsSNI ((fullRefresh n k).toGadget (wordInterp k)) (n - 1) := by
  sorry

end Masking
