/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Threshold
public import Masking.Explore.PINIModQ.IntervalCosts

/-!
# Parallel registered comparisons

Both prefix sums start at the depth of the incoming Boolean sharing.
The final XOR and shift are local to one index and add no registers.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIMixed PINIMixed.Pipeline Prefix

namespace RegBit

variable (n k : ℕ)

/-- Extract the high bit of each row at the current depth. -/
def extract : Op n k 1 1 (fun x _ => high (x 0)) n 0 0 0 :=
  ⟨localStage 1 0 0 (fun x j => high (x 0 j)) (fun _ _ _ _ _ _ hs p =>
      Table.unary (.shr (k-1)) hs (p 0)),
    fun x _ _ => xorSum_map high (by simp [high]) (isXorLinear_ushiftRight _) (x 0),
    Nat.mul_one _, Nat.mul_zero _, rfl, rfl⟩

/-- Add a bias at the depth of the incoming data. -/
def biased (c : ℕ) : Op n k 1 1 (fun x _ => x 0 + (if n = 0 then 0 else bias k c))
    (addGates n k + 3*n) (addRegs n k) (addWords n k) (addDepth k) := by
  let b := RegSum.constant n k (bias k c)
  let a := ((Box.delay n k (0 : Fin 1) 0).pair b).seq (adder n k)
  exact a.change (fun _ _ => rfl) (by ring) (by ring) (by omega) (by omega)

/-- A comparison includes the bias, one prefix sum and the extraction. -/
@[irreducible] def compare (c : ℕ) : Op n k 1 1
    (fun x _ => high (x 0 + (if n = 0 then 0 else bias k c)))
    (addGates n k + 4*n) (addRegs n k) (addWords n k) (addDepth k) :=
  ((biased n k c).seq (extract n k)).change (fun _ _ => rfl)
    (by ring) rfl rfl rfl

/-- At positive share count the two comparisons have the register
depth of a single prefix addition. -/
@[irreducible] def window (q : ℕ) :
    Op n k 1 1 (fun x _ => if n = 0 then 0 else intervalWord q (x 0))
      (2*addGates n k + 8*n) (2*addRegs n k) (2*addWords n k) (addDepth k) := by
  let pair := (biased n k (lo q)).pair (biased n k (hi q))
  refine ((pair.seq (Box.xor n k)).seq (extract n k)).change ?_ (by ring) (by ring)
    (by ring) rfl
  intro x i
  change high ((dec x 0 + (if n = 0 then 0 else bias k (lo q))) ^^^
    (dec x 0 + (if n = 0 then 0 else bias k (hi q)))) = _
  by_cases hn : n = 0
  · simp [hn,high]
  · simp [hn,intervalWord]

/-- Join the interval conversion and the comparison stage in one program. -/
@[irreducible] def decoder (q : ℕ) :
    Box n k 1 1 (fun x _ => if n = 0 then 0 else intervalWord q (treeValue q (List.ofFn (x 0))))
      (intervalQGates n k + (2*addGates n k + 8*n)) (intervalQRegs n k + 2*addRegs n k)
      (intervalQWords n k + 2*addWords n k) (Nat.clog 2 n * RegSum.depth k + addDepth k) :=
  (RegInterval.root n k q).box.seq (window n k q)

end RegBit

/-- At positive share count and width, compare the input XOR `x` with
`c ≤ 2^(k-1)` when `x.toNat < 2^(k-1)+c`. -/
abbrev robustGeConst (n k c : ℕ) : RegisteredConversion n k :=
  (RegBit.compare n k c).stage.indexedCircuit

/-- Convert and round canonical arithmetic shares for `0 < q` and `2*q ≤ 2^k`. -/
abbrev robustDecodeQ (n k q : ℕ) : RegisteredConversion n k :=
  (RegBit.decoder n k q).stage.indexedCircuit

end Masking.PINIModQ
