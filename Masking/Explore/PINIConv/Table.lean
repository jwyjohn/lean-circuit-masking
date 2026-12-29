/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Compose
public import Masking.Explore.Joined3
public import Masking.Explore.New.OneWord
public import Masking.Explore.RandomFreeB2A.NonInterference
public import Masking.Gadgets.Linear
public import Masking.Gadgets.ModQ.B2A
public import Masking.Tools.FastCheck.Decide
public import Masking.Gadgets.CGV14.Conversion
public import Masking.Gadgets.TableA2B.CoronTchulkine
public import Masking.Gadgets.Coron17.HighOrder
public import Masking.Tools.FastCheck.Circuit

/-!
# The conversions of the tree under PINI, and the conversions with a refresh for each share count

## The table

The list covers the circuits and gadgets named here. The prefix circuits have
their proofs in `KSConversion.lean`, `B2ASecurity.lean` and `B2ACost.lean`.

* `ksB2A n k` has PINI at every order for each `n, k` by `ksB2A_isPINI`.
  The costs are `ksB2AGates n k + 1` gates and `ksB2ARand n k` random words.
* `ksCgvA2B n k` has PINI at every order for each `n, k` by `ksCgvA2B_isPINI`.
  The costs are `ksCgvGates n k + 1` gates and `ksCgvRand n k` random words.

* `coronB2A n k`: PINI for each order and each `n` (`coronB2A_isPINI`). Cost: `coronB2A_size`,
  `coronB2A_randCount`.
* `cgvA2B n k`: PINI for each order and each `n` (`cgvA2B_isPINI`). Cost: `cgvA2B_size`,
  `cgvA2B_randCount`. Its adder is `secAdd`: the carry recursion of Goubin on shares with `k - 1`
  steps. The standalone circuit has `3 * n ^ 2 * k + 1` gates for `k ≥ 1`
  (`secAdd_size`, `secAddGates_eq`).
* `bczB2A n k`: PINI for each order, `1 ≤ n` (`Masking.bczB2A_isPINI`, in the tree).
* For `k ≥ 1`, `q ≠ 0` and each `n`, the circuit `secB2A n k q` has PINI at every
  order by `secB2A_isPINI` in `Contracts.lean`. It takes `k` shared bits.
  See `secB2A_size` for gates. It uses `k * (n * (n - 1))` random residues.
  The gadget `secB2AWord n k q` takes one shared word and has the same
  security parameters by `secB2AWord_isPINI`.
* `oneWordB2A k`, `goubinB2AOneRand k`, `goubinA2BOneRand k`: PINI for each order, two shares
  (`oneWordB2A_isPINI`; the other two are in the tree).
* `ksA2B k`, `ctA2B c n`, `wordB2A k`: not 1-PINI for words of two or more bits
  (`ksA2B_not_isPINI`, `ctA2B_not_isPINI`, `wordB2A_not_isPINI`). They are not 1-NI.
* The gadget `shortMaskB2A d` fails 1-PINI for each `d` by `shortMaskB2A_not_isPINI`
  in `Contracts.lean`. The circuit has nine gates and the sample has `d + 1` bits.
* `secAdd 2 1` fails 1-PINI by `secAdd_two_one_not_isPINI`, a kernel computation.

## The conversions with a refresh

For each number of shares `n`, `refreshThen c` puts the refresh `fullRefresh n k` before a circuit
`c`, and `thenRefresh c h` puts it after `c` with `h : c.WellFormed`.
The security proof for `refreshThen` assumes `ReadsRands c`. If `c` is `(n - 1)`-NI, the resulting
circuit is `(n - 1)`-SNI and PINI for each order. The cost is the cost of `c` plus `n * (n - 1)`
gates and `n * (n - 1) / 2` random words.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

variable {n k : ℕ}

/-! ### PINI conversions of the tree -/

/-- Coron's high-order B2A is PINI for each order, each number of shares, and each word size. -/
theorem coronB2A_isPINI (n k t : ℕ) : IsPINI ((coronB2A n k).toGadget (wordInterp k)) t :=
  (coronB2A_isSNI n k).isPINI_each_order t

/-- The high-order A2B of Coron, Großschädl and Vadnala is PINI for each order, each number of
shares, and each word size. -/
theorem cgvA2B_isPINI (n k t : ℕ) : IsPINI ((cgvA2B n k).toGadget (wordInterp k)) t :=
  (cgvA2B_isSNI n k).isPINI_each_order t

/-- For positive width and modulus, the B2A with one word input is PINI for each order. -/
theorem secB2AWord_isPINI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) (t : ℕ) :
    IsPINI (secB2AWord n k q) t :=
  (secB2AWord_isSNI n k q hk).isPINI_each_order t

/-- The seven-gate two-share B2A with one random word is PINI for each order. -/
theorem oneWordB2A_isPINI (k t : ℕ) : IsPINI ((oneWordB2A k).toGadget (wordInterp k)) t :=
  IsSNI.isPINI_each_order (oneWordB2A_isSNI k) t

/-! ### Conversions of the tree that are not PINI -/

/-- The Kogge–Stone A2B with two shares is not 1-PINI for words of two or more bits. -/
theorem ksA2B_not_isPINI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsPINI ((ksA2B k).toGadget (wordInterp k)) 1 :=
  fun h => ksA2B_not_isNI k hk h.isNI

/-- The A2B of Coron and Tchulkine is not 1-PINI for words of two or more bits. -/
theorem ctA2B_not_isPINI (c n : ℕ) (h : 2 ≤ c * n) :
    ¬ IsPINI ((ctA2B c n).toGadget (tableInterp (c * n) c)) 1 :=
  fun hp => ctA2B_not_isNI c n h hp.isNI

/-- The B2A without random values is not 1-PINI for words of two or more bits. -/
theorem wordB2A_not_isPINI (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsPINI ((RandomFreeB2A.wordB2A k).toGadget (wordInterp k)) 1 :=
  fun h => RandomFreeB2A.wordB2A_not_isNI k hk h.isNI

/-- The secure addition `secAdd` (the carry recursion of Goubin on shares, linear in `k`) with two
shares on one-bit words is not 1-PINI. The kernel
computes the test `fastIsPINI`. -/
theorem secAdd_two_one_not_isPINI : ¬ IsPINI ((secAdd 2 1).toGadget (wordInterp 1)) 1 := by
  intro h
  have hf : fastIsPINI (secAdd 2 1) 1 = true := (fastIsPINI_iff (secAdd 2 1) 1).mpr h
  exact absurd hf (by decide +kernel)

/-! ### A refresh before or after a conversion, for each number of shares -/

/-- The refresh `fullRefresh` is well-formed. -/
theorem fullRefresh_wellFormed (n k : ℕ) : (fullRefresh n k).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (fullRefresh_buildOk n k)

/-- The refresh `fullRefresh` has a port for each random coordinate. -/
theorem fullRefresh_readsRands (n k : ℕ) : ReadsRands (fullRefresh n k) :=
  readsRands_build 1 n n 1 (n * (n - 1) / 2) (fullRefreshBody n k)

/-- The circuit `c` with the Boolean refresh of `n` shares before it, as one circuit. -/
def refreshThen (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) :
    MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  seqCircuit c (fullRefresh n k) (fullRefresh_wellFormed n k)

/-- The circuit `c` with the Boolean refresh of `n` shares after it, as one circuit. -/
def thenRefresh (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) (h : c.WellFormed) :
    MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  seqCircuit (fullRefresh n k) c h

variable (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n)

/-- **Cost**: the refresh adds `n * (n - 1)` gates. -/
theorem refreshThen_size : (refreshThen c).size = n * (n - 1) + c.size := by
  rw [refreshThen, seqCircuit_size, fullRefresh_size]

/-- **Cost**: the refresh adds `n * (n - 1) / 2` random words. -/
theorem refreshThen_randCount : (refreshThen c).randCount = n * (n - 1) / 2 + c.randCount :=
  rfl

/-- **Cost**: the refresh adds `n * (n - 1)` gates. -/
theorem thenRefresh_size (h : c.WellFormed) :
    (thenRefresh c h).size = c.size + n * (n - 1) := by
  rw [thenRefresh, seqCircuit_size, fullRefresh_size]

/-- **Cost**: the refresh adds `n * (n - 1) / 2` random words. -/
theorem thenRefresh_randCount (h : c.WellFormed) :
    (thenRefresh c h).randCount = c.randCount + n * (n - 1) / 2 :=
  rfl

/-- A B2A with a Boolean refresh before it is a B2A. -/
theorem refreshThen_implements {enc : Encoding n (BitVec k)}
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding n k) enc fun s => s) :
    Implements ((refreshThen c).toGadget (wordInterp k)) (xorEncoding n k) enc fun s => s :=
  seqCircuit_implements (wordInterp k) hc (fullRefresh_implements n k)

/-- An A2B with a Boolean refresh after it is an A2B. -/
theorem thenRefresh_implements (h : c.WellFormed) {enc : Encoding n (BitVec k)}
    (hc : Implements (c.toGadget (wordInterp k)) enc (xorEncoding n k) fun s => s) :
    Implements ((thenRefresh c h).toGadget (wordInterp k)) enc (xorEncoding n k) fun s => s :=
  seqCircuit_implements (wordInterp k) (fullRefresh_implements n k) hc

/-- For a circuit with `ReadsRands c` and NI at order `n - 1`, the preceding
refresh gives SNI at order `n - 1`. -/
theorem refreshThen_isSNI (hr : ReadsRands c) (hc : IsNI (c.toGadget (wordInterp k)) (n - 1)) :
    IsSNI ((refreshThen c).toGadget (wordInterp k)) (n - 1) :=
  seqCircuit_isSNI_of_refresh_before (wordInterp k) hr hc (fullRefresh_isSNI n k)

/-- For a circuit with `ReadsRands c` and NI at order `n - 1`, the preceding
refresh gives PINI at each order. -/
theorem refreshThen_isPINI (hr : ReadsRands c) (hc : IsNI (c.toGadget (wordInterp k)) (n - 1))
    (t : ℕ) : IsPINI ((refreshThen c).toGadget (wordInterp k)) t :=
  (refreshThen_isSNI c hr hc).isPINI_each_order t

/-- For a well-formed circuit with NI at order `n - 1`, the following refresh
gives SNI at order `n - 1`. -/
theorem thenRefresh_isSNI (h : c.WellFormed) (hc : IsNI (c.toGadget (wordInterp k)) (n - 1)) :
    IsSNI ((thenRefresh c h).toGadget (wordInterp k)) (n - 1) :=
  seqCircuit_isSNI_of_refresh_after (wordInterp k) (fullRefresh_readsRands n k)
    (fullRefresh_isSNI n k) hc

/-- For a well-formed circuit with NI at order `n - 1`, the following refresh
gives PINI at each order. -/
theorem thenRefresh_isPINI (h : c.WellFormed) (hc : IsNI (c.toGadget (wordInterp k)) (n - 1))
    (t : ℕ) : IsPINI ((thenRefresh c h).toGadget (wordInterp k)) t :=
  (thenRefresh_isSNI c h hc).isPINI_each_order t

/-! ### A PINI conversion pair as one circuit -/

/-- Coron's B2A and then the A2B of Coron, Großschädl and Vadnala, as one circuit. It is a
Boolean refresh through the arithmetic domain. -/
def b2aThenA2B (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  seqCircuit (cgvA2B n k) (coronB2A n k)
    (show (coronB2A n k).WellFormed from
      MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (coronB2A_buildOk n k))

/-- The pair keeps the secret. -/
theorem b2aThenA2B_implements (n k : ℕ) :
    Implements ((b2aThenA2B n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      fun s => s :=
  seqCircuit_implements (wordInterp k) (cgvA2B_implements n k) (coronB2A_implements n k)

/-- The pair is PINI for each order and each number of shares. -/
theorem b2aThenA2B_isPINI (n k t : ℕ) :
    IsPINI ((b2aThenA2B n k).toGadget (wordInterp k)) t :=
  seqCircuit_isPINI (wordInterp k) (readsRands_build 1 n n 1 _ (cgvA2BBody n k))
    (cgvA2B_isPINI n k t) (coronB2A_isPINI n k t)

/-- **Cost of the pair**: the sum of the two gate counts. -/
theorem b2aThenA2B_size (n k : ℕ) :
    (b2aThenA2B n k).size = (coronGates n + 1) + (cgvA2BGates n k + 1) := by
  have h : (b2aThenA2B n k).size = (coronB2A n k).size + (cgvA2B n k).size := rfl
  rw [h, coronB2A_size, cgvA2B_size]

/-- **Cost of the pair**: the sum of the two numbers of random words. -/
theorem b2aThenA2B_randCount (n k : ℕ) :
    (b2aThenA2B n k).randCount = coronRand n + cgvA2BRand n k :=
  rfl

end Masking.PINIConv
