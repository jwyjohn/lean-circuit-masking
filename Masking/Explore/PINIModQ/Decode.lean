/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.BitTransfer
public import Masking.Explore.PINIModQ.B2A

/-!
# Comparison on Boolean shares and rounding on residue shares

The rounder runs the balanced conversion and keeps the intermediate
Boolean sharing internal. Both stages satisfy SNI on all words.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv PINIJoined

/-- Valid outputs and complete ports for the public comparison. -/
theorem geConst_valid (n k c : ℕ) :
    (geConst n k c).WellFormed ∧ (geConst n k c).Complete :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (geConst_cert n k c).buildOk,
    MaskedCircuit.complete_build _ _ _ _ _ _⟩

/-- Exact domain at positive width and share count, for thresholds up to half
the alphabet size. This includes the whole lower half of the input range. -/
theorem geConst_correct_iff (n k c : ℕ) (hn : 0 < n) (hk : 0 < k) (hc : c ≤ 2^(k-1))
    (x : Fin 1 → Words n k) (ρ : Words (geConst n k c).randCount k) (i : Fin 1) :
    (xorSum (((geConst n k c).toGadget (wordInterp k)).output x ρ i)).toNat =
      (if c ≤ (xorSum (x 0)).toNat then 1 else 0) ↔ (xorSum (x 0)).toNat < 2^(k-1)+c := by
  unfold geConst
  rw [(geConst_cert n k c).value x ρ i hn]
  exact high_bias_iff hk hc _

/-- A comparison gives a word of value zero or one on every tape in its domain. -/
theorem geConst_correct (n k c : ℕ) (hn : 0 < n) (hk : 0 < k) (hc : c ≤ 2^(k-1))
    (x : Fin 1 → Words n k) (ρ : Words (geConst n k c).randCount k) (i : Fin 1)
    (hx : (xorSum (x 0)).toNat < 2^(k-1)+c) :
    (xorSum (((geConst n k c).toGadget (wordInterp k)).output x ρ i)).toNat =
      if c ≤ (xorSum (x 0)).toNat then 1 else 0 :=
  (geConst_correct_iff n k c hn hk hc x ρ i).mpr hx

/-- The refresh protects output probes up to order one below the share count. -/
theorem geConst_isSNI (n k c : ℕ) :
    IsSNI ((geConst n k c).toGadget (wordInterp k)) (n-1) :=
  (geConst_cert n k c).isSNI

/-- Comparison satisfies PINI on unrestricted words at every order. -/
theorem geConst_isPINI (n k c t : ℕ) :
    IsPINI ((geConst n k c).toGadget (wordInterp k)) t :=
  (geConst_isSNI n k c).isPINI_each_order t

/-- A uniform Boolean sharing on n+1 indices protects against n probes. -/
theorem geConst_isProbingSecure (n k c : ℕ) :
    IsProbingSecure ((geConst (n+1) k c).toGadget (wordInterp k)) (xorEncoding (n+1) k) n :=
  (geConst_isSNI (n+1) k c).isProbingSecure (xorEncoding_isPrivate n k)

/-- Exact costs including both constants and all pair masks. -/
theorem geConst_cost (n k c : ℕ) :
    (geConst n k c).size = prefixGates n k + n^2 + 2 ∧
    (geConst n k c).randCount = bitRand n (prefixRand n k) := by
  refine ⟨(geConst_cert n k c).size.trans ?_, rfl⟩
  have : n ≤ n^2 := Nat.le_self_pow (by decide) _
  rw [Nat.mul_sub, Nat.mul_one, ← pow_two]
  omega

/-- Valid output wires and complete ports for the interval test. -/
theorem intervalQ_valid (n k q : ℕ) :
    (intervalQ n k q).WellFormed ∧ (intervalQ n k q).Complete :=
  ⟨MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (intervalQ_cert n k q).buildOk,
    MaskedCircuit.complete_build _ _ _ _ _ _⟩

/-- Round any Boolean sharing of a canonical residue with one spare bit. -/
theorem intervalQ_correct (n k q : ℕ) (hk : 2*q ≤ 2^k)
    (x : Fin 1 → Words n k) (ρ : Words (intervalQ n k q).randCount k) (i : Fin 1)
    (hx : (xorSum (x 0)).toNat < q) :
    (xorSum (((intervalQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
      decodeBit q (xorSum (x 0)).toNat := by
  by_cases hn : n = 0
  · subst n
    simp at hx
    simp [decodeBit_eq hx, lo, show ¬ (q+3)/4 ≤ 0 by omega]
  exact (congrArg BitVec.toNat ((intervalQ_cert n k q).value x ρ i (by omega))).trans
    (intervalWord_toNat hk _ hx)

/-- The single refresh gives SNI for the whole interval test. -/
theorem intervalQ_isSNI (n k q : ℕ) :
    IsSNI ((intervalQ n k q).toGadget (wordInterp k)) (n-1) :=
  (intervalQ_cert n k q).isSNI

/-- The interval test costs two prefix sums, three constants, one XOR,
one refresh and one shift of the sharing. -/
theorem intervalQ_cost (n k q : ℕ) :
    (intervalQ n k q).size = 2*prefixGates n k + n^2 + n + 3 ∧
    (intervalQ n k q).randCount = bitRand n (2*prefixRand n k) := by
  refine ⟨(intervalQ_cert n k q).size.trans ?_, rfl⟩
  have : n ≤ n^2 := Nat.le_self_pow (by decide) _
  rw [Nat.mul_sub, Nat.mul_one, ← pow_two]
  omega

/-- All outputs of the decoder are valid and every port occurs. -/
theorem decodeQ_valid (n k q : ℕ) :
    (decodeQ n k q).WellFormed ∧ (decodeQ n k q).Complete := by
  unfold decodeQ
  split
  · exact ⟨recA2BQ_wellFormed n k q,recA2BQ_complete n k q⟩
  exact ⟨seqCircuit_wellFormed _ _ _ (intervalQ_valid n k q).1,
    seqCircuit_complete _ _ _ (recA2BQ_complete n k q)⟩

/-- For a positive modulus with one spare bit and canonical shares, every
tape gives the rounded bit of the sum modulo the modulus. -/
theorem decodeQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2*q ≤ 2^k)
    (x : Fin 1 → Words n k) (ρ : Words (decodeQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueShares q (x 0)) :
    (xorSum (((decodeQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
      decodeBit q ((∑ j, (x 0 j).toNat) % q) := by
  by_cases hn : n = 0
  · subst n
    simp [decodeBit_eq hq, lo, show ¬ (q+3)/4 ≤ 0 by omega]
  revert ρ
  rw [decodeQ, ite_eq_right hn]
  intro ρ
  rw [seq_output]
  let z := seqRand (intervalQ n k q) (recA2BQ n k q) ρ
  let y := ((recA2BQ n k q).toGadget (wordInterp k)).output x z.1
  have hy := recA2BQ_toNat n k q hq hk x z.1 0 hx
  exact (intervalQ_correct n k q hk y z.2 i (hy.trans_lt (Nat.mod_lt _ hq))).trans
    (congrArg (decodeBit q) hy)

/-- The modular decoder satisfies SNI on every word input at full order. -/
theorem decodeQ_isSNI (n k q : ℕ) :
    IsSNI ((decodeQ n k q).toGadget (wordInterp k)) (n-1) := by
  by_cases hn : n = 0
  · rw [decodeQ, ite_eq_left hn]
    exact recA2BQ_isSNI n k q
  rw [decodeQ, ite_eq_right hn]
  exact seqCircuit_isSNI_of_comp _ (readsRands_of_complete (intervalQ_valid n k q).2)
    ((intervalQ_isSNI n k q).comp (recA2BQ_isSNI n k q))

/-- The complete decoder satisfies PINI at every order. -/
theorem decodeQ_isPINI (n k q t : ℕ) :
    IsPINI ((decodeQ n k q).toGadget (wordInterp k)) t :=
  (decodeQ_isSNI n k q).isPINI_each_order t

/-- Uniform canonical sharings protect against n probes on n+1 shares
for any positive modulus fitting in the word. -/
theorem decodeQ_isProbingSecure (n k q : ℕ) [NeZero q] (hk : q ≤ 2^k) :
    IsResidueProbingSecure q (decodeQ (n+1) k q) n :=
  probing_of_isNI hk (decodeQ_isSNI (n+1) k q).isNI

end Masking.PINIModQ
