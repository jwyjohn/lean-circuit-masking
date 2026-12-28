/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Gadgets.ModQ.Checker
import Masking.Gadgets.ModQ.B2A

/-!
# Checks of the circuits over `ZMod q`: build flags, cost, correctness

The compiler evaluates each check. A check is not a proof.
The checks agree with the theorems of `Masking.Gadgets.ModQ`.

The cost checks compare the circuits with constants from the tables of Schneider, Paglialonga,
Oder and Güneysu (PKC 2019), Section 4.3. The constants are a transcription of the tables:

* Table 2, row (A), `k = 1`: the number of operations of `SecB2A_q` for one bit. The circuit has
  the same number of gates and random values.
* Table 1, row (A), `k = 4, 8, 15`: the number of operations of `SecB2A_q`. The circuit has
  `2 k n` fewer gates and random values. These are the operations `(x >> j) ∧ 1` of the
  extraction of the bits, which the circuit does not need.
* Table 4, row (A): the number of random values.

The module needs less than one minute.
-/

namespace MaskingTest.ModQ

open Masking

/-- The numbers of shares of the tables. -/
def tableN : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16]

/-! ### Build flags -/

#guard (List.range 6).all fun n => MaskedCircuit.buildOk 2 n n 1 0 (modAddBody n 7)
#guard (List.range 6).all fun n =>
  MaskedCircuit.buildOk 1 n n 1 (n * (n - 1) / 2) (modRefreshBody n 7)
#guard (List.range 6).all fun n =>
  MaskedCircuit.buildOk 2 n n 1 (n * (n - 1) / 2) (modMulBody n 7)
#guard (List.range 6).all fun n =>
  MaskedCircuit.buildOk 1 n n 1 (n * (n - 1) / 2) (b2aBitBody n 7)
#guard (List.range 6).all fun n => MaskedCircuit.buildOk 1 n n 1 (n * (n - 1)) (secB2ABitBody n 7)
#guard (List.range 5).all fun n => (List.range 4).all fun k =>
  MaskedCircuit.buildOk (k + 1) n n 1 ((k + 1) * (n * (n - 1))) (secB2ABody n 7 (k + 1))

/-! ### Cost -/

#guard (List.range 8).all fun n => (modMul n 7).size + 2 * n == 3 * n * n
#guard (List.range 8).all fun n => (modRefresh n 7).size == n * (n - 1)

-- Table 2, row (A), `k = 1`.
#guard tableN.map (fun n => (secB2ABit n 12289).size + (secB2ABit n 12289).randCount) ==
  [12, 33, 63, 102, 150, 207, 273, 348, 432, 525, 1125]

-- Table 1, row (A), `k = 4` and `k = 8`, with the `2 k n` operations of the extraction.
#guard tableN.map (fun n =>
    (secB2A n 4 12289).size + (secB2A n 4 12289).randCount + 2 * 4 * n) ==
  [76, 174, 308, 478, 684, 926, 1204, 1518, 1868, 2254, 4724]
#guard tableN.map (fun n =>
    (secB2A n 8 12289).size + (secB2A n 8 12289).randCount + 2 * 8 * n) ==
  [156, 354, 624, 966, 1380, 1866, 2424, 3054, 3756, 4530, 9480]

-- Table 1, row (A), `k = 15`, for `n ≤ 7`.
#guard [2, 3, 4, 5, 6, 7].map (fun n =>
    (secB2A n 15 12289).size + (secB2A n 15 12289).randCount + 2 * 15 * n) ==
  [296, 669, 1177, 1820, 2598, 3511]

-- Table 4, row (A): the number of random values for `k = 1` and `k = 4`.
#guard tableN.map (fun n => (secB2ABit n 12289).randCount) ==
  [2, 6, 12, 20, 30, 42, 56, 72, 90, 110, 240]
#guard tableN.map (fun n => (secB2A n 4 12289).randCount) ==
  [8, 24, 48, 80, 120, 168, 224, 288, 360, 440, 960]

-- The closed formula of the reference for `k = 1` gives `2 n` more than Table 2.
#guard tableN.map (fun n => (9 * n * n + 5 * n - 4 * n - 6) / 2) ==
  [16, 39, 71, 112, 162, 221, 289, 366, 452, 547, 1157]

/-! ### Correctness on all Boolean input tuples and all residue masks -/

#guard correctB2A (secB2ABit 2 3)
#guard correctB2A (secB2ABit 2 5)
#guard correctB2A (secB2ABit 3 3)
#guard correctB2A (secB2ABit 2 4)
#guard correctB2A (b2aBit 3 5)
#guard correctB2A (b2aBit 4 3)
#guard correctB2A (secB2A 2 2 5)

/-! ### Correctness on pseudo-random Boolean input tuples and residue masks -/

#guard correctB2ASampled (secB2A 3 2 3) 300
#guard correctB2ASampled (secB2A 2 3 11) 300
#guard correctB2ASampled (secB2A 4 4 12289) 100
#guard correctB2ASampled (secB2A 5 8 3329) 50
#guard correctB2ASampled (secB2ABit 6 7681) 100

/-! ### Words (`secB2AWord_correct`) -/

/-- Correctness of the conversion of a word on pseudo-random words and residue masks. The gadget
extracts the bits of the shares, and it evaluates the circuit. -/
def correctWordSampled (n k q trials : ℕ) [NeZero q] : Bool :=
  (List.range trials).all fun s =>
    let xs := words k n (s * 7919 + 13)
    let rs := samples q (secB2A n k q).randCount (s * 104729 + 5)
    let outs := (List.finRange n).map fun j => toResidue ((secB2AWord n k q).output
      (fun _ i => .inl (xs.getD i.val 0)) (fun u => (rs.getD u.val 0 : ℕ)) 0 j)
    outs.sum == ((xorL xs).toNat : ZMod q)

#guard correctWordSampled 2 3 11 20
#guard correctWordSampled 3 4 12289 5
-- The modulus is less than `2 ^ k`: the result is the residue of the word.
#guard correctWordSampled 2 4 5 20

-- The extraction has `2 * k * n` operations and `n` shares.
#guard (List.range 5).all fun n => (List.range 5).all fun k =>
  Fintype.card (ExtractWire n k) == n + 2 * k * n

end MaskingTest.ModQ
