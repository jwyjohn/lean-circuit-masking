/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.B2ABit
import Mathlib.Tactic.Ring

/-!
# The conversion of `k` bits from Boolean to arithmetic masking modulo `q`

The circuit `Masking.secB2A n k q` (Algorithm 9 of the reference) converts each bit with
`Masking.secB2ABit` and combines the results with the rule `A ← 2 * A + B`.

## Main statements

* `Masking.secB2A_implements`: the sum of the output shares modulo `q` is
  `∑ u, 2 ^ u * x u`, where `x u` is the bit `u`.
* `Masking.secB2A_size`, `Masking.secB2A_randCount`: the cost of the circuit.
* `Masking.secB2A_ops`: the comparison with the formula
  `9 k n ^ 2 / 2 + 5 k n / 2 - 2 n - 3 k` of the reference.

The security of the circuit for `k ≥ 2` (Proposition 5 of the reference) is not proved in this
file. `MaskingTest.Gadgets.ModQ.Security` examines it by evaluation for small parameters.

## Input format

The reference has one Boolean sharing of a `k`-bit word as input. It extracts bit `j` of each
share with the operations `(x >> j) ∧ 1`. The basis `modSignature q` has no shift and no bitwise
operation. Thus the input of the circuit is one Boolean sharing for each bit, and the circuit
has no operation for the extraction.

## References

* T. Schneider, C. Paglialonga, T. Oder, T. Güneysu, *Efficiently Masking Binomial Sampling at
  Arbitrary Orders for Lattice-Based Crypto*, PKC 2019.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits B2ABit
open MaskedMatrix (Pair acc ext sum_entry)

namespace ModQ

variable {q N n : ℕ}

/-- Output share `i` of the conversion of the bit `u`, when its first random value is the
circuit input `b`. -/
def bitOut (n u b : ℕ) (z : Fin N → ZMod q) (i : Fin n) : ZMod q :=
  acc (diag fun j : Fin n => shareOf (bitShares n u z) (bitRnd n b z) (n - 1) j)
    (rnd (b + tri n) z) i Finset.univ

/-- The secret of the Boolean sharing `u` in the input vector. -/
def bitSecret (n u : ℕ) (z : Fin N → ZMod q) : ZMod q :=
  (bitEncoding n (ZMod q)).decode fun j => look z (shareId n u j)

theorem sum_bitOut (u b : ℕ) (z : Fin N → ZMod q) :
    ∑ i, bitOut n u b z i = bitSecret n u z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold bitOut
  rw [sum_entry]
  simp only [diag, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Nat.add_sub_cancel]
  rw [Fin.sum_univ_eq_sum_range (fun j => shareOf (bitShares (m + 1) u z)
    (bitRnd (m + 1) b z) m j), sum_shareOf, xorOf_eq]
  refine congrArg (bitEncoding (m + 1) (ZMod q)).decode (funext fun j => ?_)
  simp [bitShares, j.isLt]

/-- The values of the shares after the steps for the bits in the list. The random values of the
next bit start at the position `base + r`. -/
def hornerVal (n base : ℕ) :
    List ℕ → ℕ → ((Fin N → ZMod q) → Fin n → ZMod q) → (Fin N → ZMod q) → Fin n → ZMod q
  | [], _, H => H
  | u :: l, r, H => hornerVal n base l (r + n * (n - 1))
      fun z j => H z j + H z j + bitOut n u (base + r) z j

theorem sum_hornerVal (base : ℕ) (l : List ℕ) (r : ℕ)
    (H : (Fin N → ZMod q) → Fin n → ZMod q) (z : Fin N → ZMod q) :
    ∑ j, hornerVal n base l r H z j =
      l.foldl (fun a u => a + a + bitSecret n u z) (∑ j, H z j) := by
  induction l generalizing r H with
  | nil => rfl
  | cons u l ih =>
    rw [hornerVal, ih, List.foldl_cons]
    congr 1
    simp only [Finset.sum_add_distrib, sum_bitOut]

theorem foldl_horner (d : ℕ → ZMod q) (a : ZMod q) (m : ℕ) :
    (List.range m).reverse.foldl (fun a u => a + a + d u) a =
      2 ^ m * a + ∑ u ∈ Finset.range m, 2 ^ u * d u := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih, Finset.sum_range_succ, pow_succ]
    ring

section Run

variable (Φ : Fn q N → Prop) (hΦ : ∀ f, Φ f)
include hΦ

private theorem run_bit (base u : ℕ) (hu : ∀ i < n, shareId n u i < N) (s : State q N)
    (hN : base + s.nextRand + n * (n - 1) ≤ N) :
    ∃ ys t, secB2ABitM n base (shareId n u) s = (ys, t) ∧
      Step Φ s t (bitGates n) (n * (n - 1)) (convMuls (n - 1)) ∧
      ∀ i, Has t (ys i) fun z => bitOut n u (base + s.nextRand) z i := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_secB2ABit Φ base (shareId n u) s (bitShares n u)
    (bitRnd n (base + s.nextRand))
    (fun i hi => (has_input s (hu i hi)).congr fun z => by simp [bitShares, hi])
    (fun m l hl hm z => by simp [bitRnd, hl, hm]) hN (fun _ _ => hΦ _) fun _ _ => hΦ _
  exact ⟨ys, t, et, ht, hy⟩

private theorem run_hornerStep (base u : ℕ) (hu : ∀ i < n, shareId n u i < N) (s : State q N)
    (as : Fin n → WireId) (H : (Fin N → ZMod q) → Fin n → ZMod q)
    (ha : ∀ j, Has s (as j) fun z => H z j) (hN : base + s.nextRand + n * (n - 1) ≤ N) :
    ∃ as' t, hornerStepM n base as u s = (as', t) ∧
      Step Φ s t (bitGates n + 2 * n) (n * (n - 1)) (convMuls (n - 1)) ∧
      ∀ j, Has t (as' j) fun z => H z j + H z j + bitOut n u (base + s.nextRand) z j := by
  obtain ⟨bs, v, ev, hv, hb⟩ := run_bit Φ hΦ base u hu s hN
  obtain ⟨cs, t, et, ht, hc⟩ := run_tabulate Φ (fun j => do
      let d ← add (as j) (as j)
      add d (bs j)) (fun j z => H z j + H z j + bitOut n u (base + s.nextRand) z j) 2 0
    (List.finRange n) v fun j w g' d' hw => by
      obtain ⟨d, w₁, e₁, h₁, hd⟩ := run_add Φ (((ha j).keep hv).keep hw) (((ha j).keep hv).keep hw)
        (hΦ _)
      obtain ⟨c, w₂, e₂, h₂, hc⟩ := run_add Φ hd (((hb j).keep hw).keep h₁) (hΦ _)
      exact ⟨c, w₂, by simp only [BuildM.bind_apply, e₁, e₂], h₁.trans h₂, hc⟩
  refine ⟨cs, t, ?_, (hv.trans ht).cast (by rw [List.length_finRange]; omega) (by simp)
    (by simp), fun j => hc j (List.mem_finRange j)⟩
  simp only [hornerStepM, BuildM.bind_apply, ev, et]

private theorem run_hornerLoop (base : ℕ) (l : List ℕ)
    (hl : ∀ u ∈ l, ∀ i < n, shareId n u i < N) (s : State q N) (as : Fin n → WireId)
    (H : (Fin N → ZMod q) → Fin n → ZMod q) (ha : ∀ j, Has s (as j) fun z => H z j)
    (hN : base + s.nextRand + l.length * (n * (n - 1)) ≤ N) :
    ∃ as' t, l.foldlM (hornerStepM n base) as s = (as', t) ∧
      Step Φ s t (l.length * (bitGates n + 2 * n)) (l.length * (n * (n - 1)))
        (l.length * convMuls (n - 1)) ∧
      ∀ j, Has t (as' j) fun z => hornerVal n base l s.nextRand H z j := by
  induction l generalizing s as H with
  | nil => exact ⟨as, s, rfl, (Step.refl s).cast (by simp) (by simp) (by simp), ha⟩
  | cons u l ih =>
    rw [List.length_cons] at hN
    obtain ⟨bs, v, ev, hv, hb⟩ := run_hornerStep Φ hΦ base u (hl u (by simp)) s as H ha
      (by rw [Nat.succ_mul] at hN; omega)
    have hr := hv.rand
    obtain ⟨cs, t, et, ht, hc⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) v bs _ hb
      (by rw [Nat.succ_mul] at hN; omega)
    refine ⟨cs, t, ?_, (hv.trans ht).cast ?_ ?_ ?_, fun j => ?_⟩
    · simp only [List.foldlM_cons, BuildM.bind_apply, ev]
      exact et
    · rw [List.length_cons, Nat.add_one_mul l.length (bitGates n + 2 * n), Nat.add_comm]
    · rw [List.length_cons, Nat.add_one_mul l.length (n * (n - 1)), Nat.add_comm]
    · rw [List.length_cons, Nat.add_one_mul l.length (convMuls (n - 1)), Nat.add_comm]
    · rw [hornerVal, ← hr]
      exact hc j

end Run

/-- The program of Algorithm 9 computes the values `hornerVal`. -/
theorem run_secB2A (m : ℕ) (Φ : Fn q ((m + 1) * n + (m + 1) * (n * (n - 1))) → Prop)
    (hΦ : ∀ f, Φ f) :
    ∃ ys t, (secB2ABody n q (m + 1)).run' = ([List.ofFn ys], t) ∧
      Step Φ (BuildState.empty _ _) t ((m + 1) * bitGates n + m * (2 * n))
        ((m + 1) * (n * (n - 1))) ((m + 1) * convMuls (n - 1)) ∧
      ∀ j, Has t (ys j) fun z => hornerVal n (randId (m + 1) n 0) (List.range m).reverse
        (n * (n - 1)) (fun z => bitOut n m (randId (m + 1) n 0 + 0) z) z j := by
  have hu : ∀ u ≤ m, ∀ i < n, shareId n u i < (m + 1) * n + (m + 1) * (n * (n - 1)) :=
    fun u hu i hi => shareId_lt _ (⟨u, by omega⟩ : Fin (m + 1)) ⟨i, hi⟩
  have hk := Nat.add_one_mul m (n * (n - 1))
  obtain ⟨as, v, ev, hv, ha⟩ := run_bit Φ hΦ (randId (m + 1) n 0) m (hu m le_rfl)
    (BuildState.empty _ _) (by
      change (m + 1) * n + 0 + 0 + n * (n - 1) ≤ _
      omega)
  have hr : v.nextRand = n * (n - 1) := hv.rand.trans (Nat.zero_add _)
  obtain ⟨ys, t, et, ht, hy⟩ := run_hornerLoop Φ hΦ (randId (m + 1) n 0) (List.range m).reverse
    (fun u h => hu u (by simp at h; omega)) v as _ ha (by
      rw [hr, List.length_reverse, List.length_range]
      change (m + 1) * n + 0 + n * (n - 1) + m * (n * (n - 1)) ≤ _
      omega)
  refine ⟨ys, t, ?_, (hv.trans ht).cast ?_ ?_ ?_, fun j => ?_⟩
  · simp only [BuildM.run', secB2ABody, secB2AM, BuildM.bind_apply, BuildM.pure_apply]
    rw [ev]
    simp only [et]
  · rw [List.length_reverse, List.length_range, Nat.add_one_mul m (bitGates n), Nat.mul_add]
    omega
  · rw [List.length_reverse, List.length_range]
    omega
  · rw [List.length_reverse, List.length_range, Nat.add_one_mul m (convMuls (n - 1))]
    omega
  · rw [hr] at hy
    exact hy j

end ModQ

open ModQ

theorem secB2A_buildOk (n k q : ℕ) (hk : 1 ≤ k) :
    MaskedCircuit.buildOk k n n 1 (k * (n * (n - 1))) (secB2ABody n q k) = true := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ys, t, et, ht, hy⟩ := run_secB2A (n := n) (q := q) m (fun _ => True) (fun _ => trivial)
  exact ModQ.buildOk_ofFn et ht.ok (ht.rand.trans (Nat.zero_add _)) fun j => (hy j).lt

/-- Correctness: the sum of the output shares modulo `q` is `∑ u, 2 ^ u * x u`, where `x u` is
the secret of the Boolean sharing `u`. For shares that are bits and for `2 ^ k ≤ q`, this is the
`k`-bit number of the bits. -/
theorem secB2A_implements (n k q : ℕ) (hk : 1 ≤ k) :
    Implements ((secB2A n k q).toGadget (modInterp q)) (bitEncoding n (ZMod q))
      (addEncoding n (ZMod q)) (fun s _ => ∑ u : Fin k, 2 ^ (u : ℕ) * s u) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ys, t, et, ht, hy⟩ := run_secB2A (n := n) (q := q) m (fun _ => True) (fun _ => trivial)
  intro x ρ i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hsec (u : Fin (m + 1)) :
      bitSecret n u (inputs x ρ) = (bitEncoding n (ZMod q)).decode (x u) :=
    congrArg _ (funext fun j => look_share x ρ u j)
  have hval (j : Fin n) : ((secB2A n (m + 1) q).toGadget (modInterp q)).output x ρ 0 j =
      hornerVal n (randId (m + 1) n 0) (List.range m).reverse (n * (n - 1))
        (fun z => bitOut n m (randId (m + 1) n 0 + 0) z) (inputs x ρ) j :=
    (output_val et x ρ 0 j).trans ((hy j).val _)
  change ∑ j, ((secB2A n (m + 1) q).toGadget (modInterp q)).output x ρ 0 j = _
  rw [Finset.sum_congr rfl fun j _ => hval j, sum_hornerVal, sum_bitOut, foldl_horner]
  simp only [← hsec]
  rw [Fin.sum_univ_eq_sum_range (fun u => 2 ^ u * bitSecret n u (inputs x ρ)) (m + 1),
    Finset.sum_range_succ]
  exact add_comm _ _

/-- Correctness for shares that are bits: the sum of the output shares modulo `q` is the number
with the bits `b u`. -/
theorem secB2A_bits (n k q : ℕ) (hk : 1 ≤ k) (b : Fin k → Fin n → Bool)
    (r : Fin (k * (n * (n - 1))) → ZMod q) :
    ∑ j, ((secB2A n k q).toGadget (modInterp q)).output (fun u j => ringBit (b u j)) r 0 j =
      ∑ u : Fin k, 2 ^ (u : ℕ) * ringBit ((boolEncoding n).decode (b u)) := by
  refine (secB2A_implements n k q hk _ r 0).trans (Finset.sum_congr rfl fun u _ => ?_)
  change 2 ^ (u : ℕ) * (bitEncoding n (ZMod q)).decode (fun j => ringBit (b u j)) = _
  rw [bitEncoding_bits]

/-- The number of gates: `k` conversions of one bit and `2 * n` additions for each bit after the
first. -/
theorem secB2A_size (n k q : ℕ) (hk : 1 ≤ k) :
    (secB2A n k q).size + 2 * n = k * (ModQ.bitGates n + 2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ys, t, et, ht, _⟩ := run_secB2A (n := n) (q := q) m (fun _ => True) (fun _ => trivial)
  have hs : (secB2A n (m + 1) q).size = (m + 1) * ModQ.bitGates n + m * (2 * n) := by
    change (secB2ABody n q (m + 1)).run'.2.size = _
    rw [et, ht.size]
    exact Nat.zero_add _
  rw [hs, Nat.mul_add, Nat.succ_mul m (2 * n)]
  omega

/-- The number of random values is `k * n * (n - 1)`. -/
theorem secB2A_randCount (n k q : ℕ) : (secB2A n k q).randCount = k * (n * (n - 1)) := rfl

/-- The number of multiplication gates is `k * (n ^ 2 + n - 2) / 2`. -/
theorem secB2A_mulCount (n k q : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 * (secB2A n k q).countOps (fun op => !op.IsAddAffine) + 2 * k = k * (n * n + n) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ys, t, et, ht, _⟩ := run_secB2A (n := n) (q := q) m (fun _ => True) (fun _ => trivial)
  have h := congrArg (fun s : ModQ.State q ((m + 1) * n + (m + 1) * (n * (n - 1))) =>
    countOps s.program (fun op => !op.IsAddAffine)) (congrArg Prod.snd et)
  have h' : (secB2A n (m + 1) q).countOps (fun op => !op.IsAddAffine) =
      (m + 1) * ModQ.convMuls (n - 1) := h.trans (ht.cost.trans (Nat.zero_add _))
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have h₂ := ModQ.two_mul_convMuls p
  rw [h', Nat.add_sub_cancel]
  have e : (p + 1) * (p + 1) + (p + 1) = p * p + 3 * p + 2 := by ring
  have e₂ : 2 * ((m + 1) * convMuls p) = (m + 1) * (2 * convMuls p) := by ring
  rw [e, e₂, h₂]
  ring

/-- The comparison with the formula of the reference. The reference gives the cost
`T = 9 k n ^ 2 / 2 + 5 k n / 2 - 2 n - 3 k` (Section 4.3): it counts each operation and each
random value. The circuit has `T - 2 k n` gates and random values. The difference `2 k n` is the
cost of the extraction `(x >> j) ∧ 1` of each bit of each share, which the circuit does not need. -/
theorem secB2A_ops (n k q : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 * ((secB2A n k q).size + (secB2A n k q).randCount + 2 * k * n) + 4 * n + 6 * k =
      9 * k * (n * n) + 5 * k * n := by
  have h := secB2A_size n k q hk
  have h₁ := ModQ.two_mul_bitGates n hn
  rw [secB2A_randCount]
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  -- The products of `k` with the other atoms. `omega` treats each product as one atom.
  have e₁ : k * (ModQ.bitGates (p + 1) + 2 * (p + 1)) =
      k * ModQ.bitGates (p + 1) + 2 * (k * p) + 2 * k := by ring
  have e₂ : k * ((p + 1) * p) = k * (p * p) + k * p := by ring
  have e₃ : 2 * k * (p + 1) = 2 * (k * p) + 2 * k := by ring
  have e₄ : 9 * k * ((p + 1) * (p + 1)) = 9 * (k * (p * p)) + 18 * (k * p) + 9 * k := by ring
  have e₅ : 5 * k * (p + 1) = 5 * (k * p) + 5 * k := by ring
  have e₆ : 2 * (k * ModQ.bitGates (p + 1)) + k * p + 7 * k =
      7 * (k * (p * p)) + 14 * (k * p) + 7 * k := by
    calc 2 * (k * ModQ.bitGates (p + 1)) + k * p + 7 * k =
        k * (2 * ModQ.bitGates (p + 1) + (p + 1) + 6) := by ring
      _ = k * (7 * ((p + 1) * (p + 1))) := by rw [h₁]
      _ = 7 * (k * (p * p)) + 14 * (k * p) + 7 * k := by ring
  omega

end Masking
