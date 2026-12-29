/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.Compose
public import Masking.Explore.Joined3
public import Masking.Security.MixedPINI.OneRand
public import Masking.Explore.New.OneWord

/-!
# A two-share A2B with `O(log k)` gates that is 1-SNI and 1-PINI

The prefix conversion `Masking.ksA2B` has first-order probing security.
For `k ≥ 2` it fails 1-NI (`Masking.ksA2B_not_isNI`) and therefore fails 1-PINI.
The uniform refresh rule applies at every width.

This file puts the arithmetic refresh `Masking.addRefreshTwo` before `Masking.ksA2B`. The result
is ONE `MaskedCircuit` (`Masking.PINIConv.logA2B`). It is a correct A2B, it is 1-SNI, and it is PINI
for each order. It has `28 * ksRounds k - 1` gates and 4 random words.

The file also defines the least number of gates of a 1-PINI two-share conversion, in the style of
`Masking.a2bGateComplexity`.

## Main definitions

* `Masking.PINIConv.logA2B k`: the circuit.
* `Masking.PINIConv.IsPINIA2B c`, `Masking.PINIConv.IsPINIB2A c`: `c` is well-formed, correct,
  and 1-PINI.
* `Masking.PINIConv.piniA2BGateComplexity k`, `Masking.PINIConv.piniB2AGateComplexity k`: the
  least number of gates.

## Main statements

* `logA2B_implements`, `logA2B_isSNI`, `logA2B_isPINI`, `logA2B_size`, `logA2B_randCount`.
* `a2bGateComplexity_le_pini`, `piniA2BGateComplexity_le_log`: the chain
  `a2bGateComplexity k ≤ piniA2BGateComplexity k ≤ 28 * ksRounds k - 1`.
* `piniA2BGateComplexity_isBigOAtTop`: the least number of gates is `O(log k)`.
* `three_le_piniA2BGateComplexity`: at least 3 gates for `k ≥ 2`.
* `piniB2AGateComplexity_le`: at most 7 gates for B2A (`Masking.oneWordB2A`); this is a constant.
-/

@[expose] public section

namespace Masking.PINIConv

open Cslib.Circuits

variable {k : ℕ}

/-! ### The uniform output of the arithmetic refresh -/

/-- For a fixed input, the output of `addRefreshTwo` is a uniform arithmetic sharing of the
secret. -/
theorem addRefreshTwo_uniform (k : ℕ) (x : Fin 1 → Fin 2 → BitVec k) :
    ∃ s : Fin 1 → BitVec k, SameDist (((addRefreshTwo k).toGadget (wordInterp k)).output x)
      fun (y : (i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (s i)) i => (y i).1 := by
  let G := (addRefreshTwo k).toGadget (wordInterp k)
  let enc := addEncoding 2 (BitVec k)
  have hG := addRefreshTwo_implements k
  let s (i : Fin 1) := enc.decode (x i)
  let e (ρ : Fin 1 → BitVec k) (i : Fin 1) : enc.Sharing (s i) := ⟨G.output x ρ i, hG x ρ i⟩
  have hout (ρ : Fin 1 → BitVec k) : G.output x ρ 0 0 = x 0 0 + ρ 0 :=
    congrFun (addRefreshTwo_output k x ρ) 0
  have he : Function.Bijective e := by
    constructor
    · intro ρ ρ' h
      have h := congrArg (fun y : (i : Fin 1) → enc.Sharing (s i) => (y 0).1 0) h
      have h : x 0 0 + ρ 0 = x 0 0 + ρ' 0 := (hout ρ).symm.trans (h.trans (hout ρ'))
      funext i
      rw [Subsingleton.elim i 0]
      exact add_left_cancel h
    · intro y
      refine ⟨fun _ => (y 0).1 0 - x 0 0, funext fun i => Subtype.ext ?_⟩
      rw [Subsingleton.elim i 0]
      have h₀ : G.output x (fun _ => (y 0).1 0 - x 0 0) 0 0 = (y 0).1 0 := by
        refine (hout _).trans ?_
        abel
      have hd : enc.decode (G.output x (fun _ => (y 0).1 0 - x 0 0) 0) = enc.decode (y 0).1 :=
        (hG x _ 0).trans (y 0).2.symm
      simp only [enc, addEncoding, Fin.sum_univ_two, h₀] at hd
      funext j
      fin_cases j
      · exact h₀
      · exact add_left_cancel hd
  exact ⟨s, sameDist_of_equiv (Equiv.ofBijective e he) fun _ => rfl⟩

/-! ### The circuit -/

/-- The arithmetic refresh is well-formed. -/
theorem addRefreshTwo_wellFormed (k : ℕ) : (addRefreshTwo k).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (addRefreshTwo_buildOk k)

/-- **The logarithmic two-share A2B that is 1-SNI and 1-PINI.** The arithmetic refresh
`addRefreshTwo` comes first, the Kogge–Stone conversion `ksA2B` comes second. Both are parts of one
circuit. -/
def logA2B (k : ℕ) : A2BCircuit k :=
  seqCircuit (ksA2B k) (addRefreshTwo k) (addRefreshTwo_wellFormed k)

/-- The circuit `logA2B` is well-formed. -/
theorem logA2B_wellFormed (k : ℕ) : (logA2B k).WellFormed :=
  seqCircuit_wellFormed _ _ _ (MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (ksA2B_buildOk k))

/-- Each declared random word of the second part has a program input. -/
theorem ksA2B_readsRands (k : ℕ) : ReadsRands (ksA2B k) :=
  readsRands_build 1 2 2 1 3 (ksA2BBody k)

/-- Correctness: `logA2B` converts an arithmetic sharing to a Boolean sharing of the same
secret. -/
theorem logA2B_implements (k : ℕ) :
    Implements ((logA2B k).toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s) :=
  seqCircuit_implements (wordInterp k) (ksA2B_implements k) (addRefreshTwo_implements k)

/-- **Security: `logA2B` is 1-SNI.** -/
theorem logA2B_isSNI (k : ℕ) : IsSNI ((logA2B k).toGadget (wordInterp k)) 1 :=
  seqCircuit_isSNI_one_of_uniformRefresh (wordInterp k) (ksA2B_readsRands k)
    (ksA2B_isProbingSecure k) (addRefreshTwo_isSNI k).isNI
    (addEncoding_isSurjective 1 (BitVec k)) (addRefreshTwo_uniform k)

/-- **Security: `logA2B` is PINI for each order**; the order 1 is the main order for two
shares. -/
theorem logA2B_isPINI (k t : ℕ) : IsPINI ((logA2B k).toGadget (wordInterp k)) t :=
  IsSNI.isPINI_each_order (logA2B_isSNI k) t

/-- **The exact number of gates of `logA2B`.** The refresh has 2 gates and `ksA2B` has
`28 * ksRounds k - 3` gates. -/
theorem logA2B_size (k : ℕ) : (logA2B k).size = 28 * ksRounds k - 1 := by
  have h : (logA2B k).size = (addRefreshTwo k).size + (ksA2B k).size := rfl
  have h₂ : (addRefreshTwo k).size = 2 := rfl
  have := one_le_ksRounds k
  rw [h, h₂, ksA2B_size]
  omega

/-- **The exact number of random words of `logA2B`**: one for the refresh and three for
`ksA2B`. -/
theorem logA2B_randCount (k : ℕ) : (logA2B k).randCount = 4 := rfl

/-! ### The gate complexity of a 1-PINI conversion -/

/-- The circuit `c` is a 1-PINI A2B with two shares: it is well-formed, the XOR of its two output
shares is the sum of its two input shares, and it is 1-PINI. -/
def IsPINIA2B (c : A2BCircuit k) : Prop :=
  c.WellFormed ∧
    Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s) ∧
    IsPINI (c.toGadget (wordInterp k)) 1

/-- The circuit `c` is a 1-PINI B2A with two shares. The type `A2BCircuit k` is the type of all
two-share word circuits with one input sharing and one output sharing. -/
def IsPINIB2A (c : A2BCircuit k) : Prop :=
  c.WellFormed ∧
    Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k) (addEncoding 2 (BitVec k))
      (fun s => s) ∧
    IsPINI (c.toGadget (wordInterp k)) 1

/-- The least number of gates of a 1-PINI two-share A2B on `k`-bit words. The number of random
values is not bounded. -/
noncomputable def piniA2BGateComplexity (k : ℕ) : ℕ∞ :=
  minCost (IsPINIA2B (k := k)) (fun c => c.size)

/-- The least number of gates of a 1-PINI two-share B2A on `k`-bit words. -/
noncomputable def piniB2AGateComplexity (k : ℕ) : ℕ∞ :=
  minCost (IsPINIB2A (k := k)) (fun c => c.size)

/-- A 1-PINI A2B is a first-order secure A2B. -/
theorem IsPINIA2B.isSecureA2B {c : A2BCircuit k} (h : IsPINIA2B c) : IsSecureA2B c :=
  ⟨h.1, h.2.1, h.2.2.isNI.isProbingSecure (addEncoding_isPrivate 1 (BitVec k))⟩

/-- The circuit `logA2B` is a 1-PINI A2B. -/
theorem isPINIA2B_logA2B (k : ℕ) : IsPINIA2B (logA2B k) :=
  ⟨logA2B_wellFormed k, logA2B_implements k, logA2B_isPINI k 1⟩

/-- First part of the chain: 1-PINI is a stronger condition than probing security, so the
least number of gates is not smaller. -/
theorem a2bGateComplexity_le_pini (k : ℕ) : a2bGateComplexity k ≤ piniA2BGateComplexity k :=
  minCost_mono fun _ h => h.isSecureA2B

/-- Second part of the chain: the circuit `logA2B` bounds the least number of gates. -/
theorem piniA2BGateComplexity_le_log (k : ℕ) :
    piniA2BGateComplexity k ≤ ↑(28 * ksRounds k - 1 : ℕ) := by
  rw [← logA2B_size]
  exact minCost_le (cost := fun c : A2BCircuit k => c.size) (isPINIA2B_logA2B k)

/-- **The chain**: probing secure cost ≤ 1-PINI cost ≤ gates of `logA2B`. -/
theorem a2bGateComplexity_chain (k : ℕ) :
    a2bGateComplexity k ≤ piniA2BGateComplexity k ∧
      piniA2BGateComplexity k ≤ ↑((logA2B k).size : ℕ) :=
  ⟨a2bGateComplexity_le_pini k, by rw [logA2B_size]; exact piniA2BGateComplexity_le_log k⟩

/-- A 1-PINI two-share A2B on words of at least two bits has at least 3 gates. -/
theorem three_le_piniA2BGateComplexity (hk : 2 ≤ k) : 3 ≤ piniA2BGateComplexity k :=
  (three_le_a2bGateComplexity hk).trans (a2bGateComplexity_le_pini k)

/-- The number of gates of `logA2B` is `O(log k)`. -/
theorem logA2B_size_isBigOAtTop :
    IsBigOAtTop (fun k => (logA2B k).size) (fun k => Nat.log 2 k) := by
  refine IsBigOAtTop.trans (isBigOAtTop_of_le fun k => ?_)
    (ksA2B_size_isBigOAtTop.add ksA2B_size_isBigOAtTop)
  have := one_le_ksRounds k
  rw [logA2B_size, ksA2B_size]
  omega

/-- **The least number of gates of a 1-PINI two-share A2B is `O(log k)`.** -/
theorem piniA2BGateComplexity_isBigOAtTop :
    IsBigOAtTop (fun k => (piniA2BGateComplexity k).toNat) (fun k => Nat.log 2 k) := by
  refine IsBigOAtTop.trans (isBigOAtTop_of_le fun k => ?_) logA2B_size_isBigOAtTop
  rw [logA2B_size]
  exact ENat.toNat_le_of_le_natCast (piniA2BGateComplexity_le_log k)

/-! ### B2A -/

/-- The seven-gate conversion `oneWordB2A` is a 1-PINI B2A. -/
theorem isPINIB2A_oneWordB2A (k : ℕ) : IsPINIB2A (oneWordB2A k) :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (oneWordB2A_buildOk k),
    oneWordB2A_implements k, IsSNI.isPINI_each_order (oneWordB2A_isSNI k) 1⟩

/-- A 1-PINI two-share B2A needs at most 7 gates for each word size. The bound does not grow
with `k`. -/
theorem piniB2AGateComplexity_le (k : ℕ) : piniB2AGateComplexity k ≤ 7 := by
  have h := minCost_le (cost := fun c : A2BCircuit k => c.size) (isPINIB2A_oneWordB2A k)
  rwa [oneWordB2A_size] at h

/-- A 1-PINI B2A is a first-order probing secure B2A, so the least number of gates of a probing
secure B2A is not larger. -/
theorem b2aProbingComplexity_le_pini (k : ℕ) :
    probingComplexity (wordInterp k) (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) 1
      (fun c : A2BCircuit k => c.size) ≤ piniB2AGateComplexity k :=
  minCost_mono fun _ h =>
    ⟨h.1, h.2.1, h.2.2.isNI.isProbingSecure (xorEncoding_isPrivate 1 k)⟩

end Masking.PINIConv
