/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Reduction
public import Masking.Explore.PINIModQ.Unary

/-!
# Security and correctness of reduction and modular addition

The circuit with one input performs conditional subtraction on any word.
For the modular interpretation the input must be below twice the modulus.
The security statements quantify over all input tuples.
-/

@[expose] public section

namespace Masking.PINIModQ

open Cslib.Circuits Word BCZ Coron CGV PINIConv PINIJoined

/-- Certify a standalone reduction from a simulation of the embedded adder. -/
theorem reduction_cert {n k g r d : ℕ} (q : ℕ)
    {adder : ℕ → List WireId → List WireId →
      BuildM (wordSignature k) (1 * n + (r + selectRand n)) (List WireId)}
    (ha : SumTransfer n (randId 1 n 0) g r d adder) :
    Certified (reductionBody n k q r adder) (1 + g + (4 * n + n * (n - 1) + iswGates n))
      (fun x y => 0 < n → y = conditionalSub q (xorSum x)) := by
  let s := BuildState.empty (wordSignature k) (1 * n + (r + selectRand n))
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have ls : (shareIds n 0).length = n := by simp [shareIds]
  obtain ⟨ys, t, et, ht, ky, ly, vt, sim⟩ := reduce_with_transfer ha q u _ hu.last vu
    (known_shares u 0 (by decide)) ls (by rw [ur]; exact le_rfl)
  refine ⟨u, t, ys, _, hu, vu, (bind_run eu).trans (bind_run et), ht, ky.valid, ly,
    fun x ρ hn => ?_, fun P O hP hc => ?_⟩
  · exact (vt _ hn).trans (congrArg (conditionalSub q) (total_shares u x ρ 0))
  obtain ⟨A, cA, tr⟩ := sim P O hP hc
  exact ⟨_, Finset.card_image_le.trans cA, fun _ hj => pick_mem ls hj, tr⟩

private theorem reduce_cert (n k q : ℕ) :
    Certified (reduceBody n k q) (reduceGates n k)
      (fun x y => 0 < n → y = conditionalSub q (xorSum x)) :=
  reduction_cert (n := n) (k := k) (g := prefixGates n k) (r := prefixRand n k)
    (d := prefixAnds n k) (adder := prefixM) q prefix_transfer

/-- The conditional subtraction passes the builder checks. -/
theorem reduceQ_buildOk (n k q : ℕ) :
    MaskedCircuit.buildOk 1 n n 1 (reduceRand n k) (reduceBody n k q) = true :=
  (reduce_cert n k q).buildOk

/-- Each selected output is a program wire. -/
theorem reduceQ_wellFormed (n k q : ℕ) : (reduceQ n k q).WellFormed :=
  MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (reduceQ_buildOk n k q)

/-- The circuit supplies every share and random port. -/
theorem reduceQ_complete (n k q : ℕ) : (reduceQ n k q).Complete :=
  MaskedCircuit.complete_build _ _ _ _ _ _

/-- For `n > 0` the circuit implements `conditionalSub q` on every word. -/
theorem reduceQ_implements (n k q : ℕ) (hn : 0 < n) :
    Implements ((reduceQ n k q).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => conditionalSub q (s 0)) :=
  fun x ρ i => (reduce_cert n k q).value x ρ i hn

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, reduce every decoded word below `2 * q`. -/
theorem reduceQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (x : Fin 1 → Words n k) (ρ : Words (reduceQ n k q).randCount k) (i : Fin 1)
    (hx : (xorSum (x 0)).toNat < 2 * q) :
    (xorSum (((reduceQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
      (xorSum (x 0)).toNat % q := by
  by_cases hn : n = 0
  · subst n
    simp
  exact (congrArg BitVec.toNat ((reduce_cert n k q).value x ρ i (by omega))).trans
    (conditionalSub_toNat hq hk _ hx)

/-- Output requests cost no input shares up to order `n - 1`. -/
theorem reduceQ_isSNI (n k q : ℕ) :
    IsSNI ((reduceQ n k q).toGadget (wordInterp k)) (n - 1) :=
  (reduce_cert n k q).isSNI

/-- Conditional subtraction has PINI for all widths, moduli and orders. -/
theorem reduceQ_isPINI (n k q t : ℕ) :
    IsPINI ((reduceQ n k q).toGadget (wordInterp k)) t :=
  (reduceQ_isSNI n k q).isPINI_each_order t

/-- A Boolean sharing with `n + 1` shares protects against `n` probes. -/
theorem reduceQ_isProbingSecure (n k q : ℕ) :
    IsProbingSecure ((reduceQ (n + 1) k q).toGadget (wordInterp k)) (xorEncoding (n + 1) k) n :=
  (reduceQ_isSNI (n + 1) k q).isProbingSecure (xorEncoding_isPrivate n k)

/-- The standalone cost includes both constants. -/
theorem reduceQ_cost (n k q : ℕ) :
    (reduceQ n k q).size = reduceGates n k + 1 ∧ (reduceQ n k q).randCount = reduceRand n k :=
  ⟨(reduce_cert n k q).size, rfl⟩

/-- Both Boolean secrets are residues. The individual Boolean shares are unrestricted. -/
def ResidueOperands {n k : ℕ} (q : ℕ) (x : Fin 2 → Words n k) : Prop :=
  ∀ i, (xorSum (x i)).toNat < q

/-- Every output of the modular addition selects a program wire. -/
theorem addQ_wellFormed (n k q : ℕ) : (addQ n k q).WellFormed :=
  seqCircuit_wellFormed _ _ _ (reduceQ_wellFormed n k q)

/-- Each input share and each random word has a port. -/
theorem addQ_complete (n k q : ℕ) : (addQ n k q).Complete :=
  seqCircuit_complete _ _ _ (compactAdd_complete n k)

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, addition then subtraction reduces two residues below `q`. -/
theorem sum_correct {n k q : ℕ} (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    {c : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n}
    (impl : 0 < n → Implements (c.toGadget (wordInterp k)) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => conditionalSub q (s 0 + s 1)))
    (x : Fin 2 → Words n k) (ρ : Words c.randCount k) (i : Fin 1)
    (hx : ResidueOperands q x) :
    (xorSum ((c.toGadget (wordInterp k)).output x ρ i)).toNat =
      ((xorSum (x 0)).toNat + (xorSum (x 1)).toNat) % q := by
  by_cases hn : n = 0
  · subst n
    simp
  exact (congrArg BitVec.toNat (impl (by omega) x ρ i)).trans
    (conditionalSub_add hq hk _ _ (hx 0) (hx 1))

/-- For `n > 0` the circuit applies `conditionalSub q` to the sum of any two words. -/
theorem addQ_implements (n k q : ℕ) (hn : 0 < n) :
    Implements ((addQ n k q).toGadget (wordInterp k)) (xorEncoding n k)
      (xorEncoding n k) (fun s _ => conditionalSub q (s 0 + s 1)) := by
  unfold addQ
  exact seqCircuit_implements (c₂ := reduceQ n k q) (c₁ := compactAdd n k)
    (h := compactAdd_wellFormed n k) (wordInterp k) (f := fun s _ => s 0 + s 1)
    (g := fun s _ => conditionalSub q (s 0)) (encM := xorEncoding n k)
    (reduceQ_implements n k q hn) (compactAdd_implements n k)

/-- For `0 < q` and `2 * q ≤ 2 ^ k`, compute the canonical sum of two XORs below `q`. -/
theorem addQ_correct (n k q : ℕ) (hq : 0 < q) (hk : 2 * q ≤ 2 ^ k)
    (x : Fin 2 → Words n k) (ρ : Words (addQ n k q).randCount k) (i : Fin 1)
    (hx : ResidueOperands q x) :
    (xorSum (((addQ n k q).toGadget (wordInterp k)).output x ρ i)).toNat =
      ((xorSum (x 0)).toNat + (xorSum (x 1)).toNat) % q :=
  sum_correct (c := addQ n k q) hq hk (addQ_implements n k q) x ρ i hx

/-- The NI sum followed by the SNI reduction gives SNI. -/
theorem addQ_isSNI (n k q : ℕ) :
    IsSNI ((addQ n k q).toGadget (wordInterp k)) (n - 1) :=
  seqCircuit_isSNI_of_refresh_after (wordInterp k) (readsRands_of_complete (reduceQ_complete n k q))
    (reduceQ_isSNI n k q) (compactAdd_isPINI n k _).isNI

/-- Both stages have PINI at the same arbitrary order. -/
theorem addQ_isPINI (n k q t : ℕ) :
    IsPINI ((addQ n k q).toGadget (wordInterp k)) t :=
  seqCircuit_isPINI (wordInterp k) (readsRands_of_complete (reduceQ_complete n k q))
    (reduceQ_isPINI n k q t) (compactAdd_isPINI n k t)

/-- With `n + 1` shares, every joint observation of at most `n` wires is private. -/
theorem addQ_isProbingSecure (n k q : ℕ) :
    IsProbingSecure ((addQ (n + 1) k q).toGadget (wordInterp k)) (xorEncoding (n + 1) k) n :=
  (addQ_isSNI (n + 1) k q).isProbingSecure (xorEncoding_isPrivate n k)

end Masking.PINIModQ
