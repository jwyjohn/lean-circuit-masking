/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.B2ABit
public import Masking.Gadgets.ModQ.Combine
public import Masking.Gadgets.ModQ.Words
import Mathlib.Tactic.Ring

/-!
# The conversion of `k` bits from Boolean to arithmetic masking modulo `q`

The circuit `Masking.secB2A n k q` (Algorithm 9 of the reference) converts each bit with
`Masking.secB2ABit` and combines the results with the rule `A ← 2 * A + B`.

## Main statements

All statements on the circuit need `k ≥ 1`, except `Masking.secB2A_randCount`. For `k = 0`, the
program has no output.

* `Masking.secB2A_implements`: in `ZMod q`, the sum of the output shares is `∑ u, 2 ^ u * x u`,
  where `x u` is the secret of the input sharing `u`. This holds for each `q`.
* `Masking.secB2A_isSNI`: for `q ≠ 0`, the circuit is `(n - 1)`-SNI (Proposition 5 of the
  reference). `Masking.secB2A_isTotalSNI` is a stronger form: the bound on the number of input
  shares holds for all `k` input sharings together.
* `Masking.secB2A_probing_bits`: for `q ≠ 0`, for `n + 1` shares, and for random Boolean sharings
  of the bits, each set of at most `n` wires has a distribution that does not depend on the bits.
* `Masking.secB2AWord_correct`, `Masking.secB2AWord_isSNI`, `Masking.secB2AWord_probing`: the same
  properties for one Boolean sharing of a `k`-bit word. An adversary can also probe the operations
  that extract the bits.
* `Masking.secB2A_size`, `Masking.secB2A_randCount`: the cost of the circuit.
* `Masking.secB2A_ops`: the comparison with the formula
  `9 k n ^ 2 / 2 + 5 k n / 2 - 2 n - 3 k` of the reference.

## Input format

The reference has one Boolean sharing of a `k`-bit word as input. It extracts bit `j` of each
share with the operations `(x >> j) ∧ 1`. The basis `modSignature q` has no shift and no bitwise
operation. Thus the input of the circuit is one Boolean sharing for each bit, and the circuit
has no operation for the extraction. The gadget `Masking.secB2AWord` adds the extraction as a
semantic model. See `Masking.Gadgets.ModQ.Words`.

## The proof of the security

The semantic gadget `Masking.ModQ.wordSem` has one copy of the conversion of one bit for each
input. Each wire of the combination `A ← 2 * A + B` is a linear combination of the output shares
of the copies, with one share index. `Masking.IsSNI.shareWise` proves the security of such a
gadget. The proof is a derivation of this project. It has the same idea as the proof of
Proposition 5 in the reference, but it has no induction on the number of bits.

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

/-- The property `Φ` holds for the function of each wire of the conversion of `k` bits.

The relation `D u r` says that the conversion of the bit `u` uses the random values from the
position `r`. The property `Ψ H` says that the tuple `H` of share-wise values can occur in the
combination `A ← 2 * A + B`. -/
structure WordCover (n base : ℕ) (Φ : Fn q N → Prop) (D : ℕ → ℕ → Prop)
    (Ψ : ((Fin N → ZMod q) → Fin n → ZMod q) → Prop) : Prop where
  /-- The wires of the conversion of a bit without the final refresh. -/
  conv : ∀ u r, D u r → ∀ w : B2ABit.Wire, w.Valid n → Φ fun z =>
    w.value (bitShares n u z) (bitRnd n (base + r) z)
  /-- The wires of the final refresh of the conversion of a bit. -/
  refresh : ∀ u r, D u r → ∀ (i : Fin n) T, Φ fun z =>
    acc (diag fun j : Fin n => shareOf (bitShares n u z) (bitRnd n (base + r) z) (n - 1) j)
      (rnd (base + r + tri n) z) i T
  /-- The combination starts with the conversion of a bit. -/
  first : ∀ u r, D u r → Ψ (bitOut n u (base + r))
  /-- The doubling. -/
  double : ∀ H, Ψ H → Ψ fun z j => H z j + H z j
  /-- The addition of the conversion of a bit. -/
  add : ∀ H u r, D u r → Ψ H → Ψ fun z j => H z j + bitOut n u (base + r) z j
  /-- Each share of a tuple of the combination is a wire. -/
  wire : ∀ H, Ψ H → ∀ j, Φ fun z => H z j

theorem wordCover_true (n base : ℕ) :
    WordCover (q := q) (N := N) n base (fun _ => True) (fun _ _ => True) fun _ => True :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩

section Run

variable {base : ℕ} {Φ : Fn q N → Prop} {D : ℕ → ℕ → Prop}
  {Ψ : ((Fin N → ZMod q) → Fin n → ZMod q) → Prop} (hc : WordCover n base Φ D Ψ)
include hc

theorem WordCover.hornerVal (l : List ℕ) (r : ℕ) (H : (Fin N → ZMod q) → Fin n → ZMod q)
    (hH : Ψ H) (hD : ∀ i u, l[i]? = some u → D u (r + i * (n * (n - 1)))) :
    Ψ (ModQ.hornerVal n base l r H) := by
  induction l generalizing r H with
  | nil => exact hH
  | cons u l ih =>
    refine ih _ _ (hc.add _ u r (by simpa using hD 0 u rfl) (hc.double H hH)) fun i v hv => ?_
    have h := hD (i + 1) v (by simpa using hv)
    rwa [Nat.add_one_mul i (n * (n - 1)), Nat.add_comm (i * _), ← Nat.add_assoc] at h

private theorem run_bit (u : ℕ) (hu : ∀ i < n, shareId n u i < N) (s : State q N)
    (hD : D u s.nextRand) (hN : base + s.nextRand + n * (n - 1) ≤ N) :
    ∃ ys t, secB2ABitM n base (shareId n u) s = (ys, t) ∧
      Step Φ s t (bitGates n) (n * (n - 1)) (convMuls (n - 1)) ∧
      ∀ i, Has t (ys i) fun z => bitOut n u (base + s.nextRand) z i := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_secB2ABit Φ base (shareId n u) s (bitShares n u)
    (bitRnd n (base + s.nextRand))
    (fun i hi => (has_input s (hu i hi)).congr fun z => by simp [bitShares, hi])
    (fun m l hl hm z => by simp [bitRnd, hl, hm]) hN (hc.conv u _ hD) (hc.refresh u _ hD)
  exact ⟨ys, t, et, ht, hy⟩

private theorem run_hornerStep (u : ℕ) (hu : ∀ i < n, shareId n u i < N) (s : State q N)
    (hD : D u s.nextRand) (as : Fin n → WireId) (H : (Fin N → ZMod q) → Fin n → ZMod q)
    (hH : Ψ H) (ha : ∀ j, Has s (as j) fun z => H z j)
    (hN : base + s.nextRand + n * (n - 1) ≤ N) :
    ∃ as' t, hornerStepM n base as u s = (as', t) ∧
      Step Φ s t (bitGates n + 2 * n) (n * (n - 1)) (convMuls (n - 1)) ∧
      ∀ j, Has t (as' j) fun z => H z j + H z j + bitOut n u (base + s.nextRand) z j := by
  obtain ⟨bs, v, ev, hv, hb⟩ := run_bit hc u hu s hD hN
  have hdbl := hc.double H hH
  obtain ⟨cs, t, et, ht, hcs⟩ := run_tabulate Φ (fun j => do
      let d ← add (as j) (as j)
      add d (bs j)) (fun j z => H z j + H z j + bitOut n u (base + s.nextRand) z j) 2 0
    (List.finRange n) v fun j w g' d' hw => by
      obtain ⟨d, w₁, e₁, h₁, hd⟩ := run_add Φ (((ha j).keep hv).keep hw) (((ha j).keep hv).keep hw)
        (hc.wire _ hdbl j)
      obtain ⟨c, w₂, e₂, h₂, hc'⟩ := run_add Φ hd (((hb j).keep hw).keep h₁)
        (hc.wire _ (hc.add _ u _ hD hdbl) j)
      exact ⟨c, w₂, by simp only [BuildM.bind_apply, e₁, e₂], h₁.trans h₂, hc'⟩
  refine ⟨cs, t, ?_, (hv.trans ht).cast (by rw [List.length_finRange]; omega) (by simp)
    (by simp), fun j => hcs j (List.mem_finRange j)⟩
  simp only [hornerStepM, BuildM.bind_apply, ev, et]

private theorem run_hornerLoop (l : List ℕ)
    (hl : ∀ u ∈ l, ∀ i < n, shareId n u i < N) (s : State q N)
    (hD : ∀ i u, l[i]? = some u → D u (s.nextRand + i * (n * (n - 1)))) (as : Fin n → WireId)
    (H : (Fin N → ZMod q) → Fin n → ZMod q) (hH : Ψ H) (ha : ∀ j, Has s (as j) fun z => H z j)
    (hN : base + s.nextRand + l.length * (n * (n - 1)) ≤ N) :
    ∃ as' t, l.foldlM (hornerStepM n base) as s = (as', t) ∧
      Step Φ s t (l.length * (bitGates n + 2 * n)) (l.length * (n * (n - 1)))
        (l.length * convMuls (n - 1)) ∧
      ∀ j, Has t (as' j) fun z => hornerVal n base l s.nextRand H z j := by
  induction l generalizing s as H with
  | nil => exact ⟨as, s, rfl, (Step.refl s).cast (by simp) (by simp) (by simp), ha⟩
  | cons u l ih =>
    rw [List.length_cons] at hN
    have hD₀ : D u s.nextRand := by simpa using hD 0 u rfl
    obtain ⟨bs, v, ev, hv, hb⟩ := run_hornerStep hc u (hl u (by simp)) s hD₀ as H hH ha
      (by rw [Nat.succ_mul] at hN; omega)
    have hr := hv.rand
    obtain ⟨cs, t, et, ht, hcs⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) v
      (fun i w hw => by
        have h := hD (i + 1) w (by simpa using hw)
        rwa [Nat.add_one_mul i (n * (n - 1)), Nat.add_comm (i * _), ← Nat.add_assoc, ← hr] at h)
      bs _ (hc.add _ u _ hD₀ (hc.double H hH)) hb (by rw [Nat.succ_mul] at hN; omega)
    refine ⟨cs, t, ?_, (hv.trans ht).cast ?_ ?_ ?_, fun j => ?_⟩
    · simp only [List.foldlM_cons, BuildM.bind_apply, ev]
      exact et
    · rw [List.length_cons, Nat.add_one_mul l.length (bitGates n + 2 * n), Nat.add_comm]
    · rw [List.length_cons, Nat.add_one_mul l.length (n * (n - 1)), Nat.add_comm]
    · rw [List.length_cons, Nat.add_one_mul l.length (convMuls (n - 1)), Nat.add_comm]
    · rw [ModQ.hornerVal, ← hr]
      exact hcs j

end Run

/-- After the bit `m`, the loop converts the bits `m - 1, …, 0`: step `i` converts the bit `u` with
`m - u = i + 1`. -/
theorem getElem?_reverse_range {m i u : ℕ} (h : (List.range m).reverse[i]? = some u) :
    u ≤ m ∧ m - u = i + 1 := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.length_reverse, List.length_range] at hi
  rw [List.getElem_reverse, List.getElem_range, List.length_range] at h
  omega

/-- The program of Algorithm 9 computes the values `hornerVal`. -/
theorem run_secB2A (m : ℕ) {Φ : Fn q ((m + 1) * n + (m + 1) * (n * (n - 1))) → Prop}
    {D : ℕ → ℕ → Prop}
    {Ψ : ((Fin ((m + 1) * n + (m + 1) * (n * (n - 1))) → ZMod q) → Fin n → ZMod q) → Prop}
    (hc : WordCover n (randId (m + 1) n 0) Φ D Ψ)
    (hD : ∀ u ≤ m, D u ((m - u) * (n * (n - 1)))) :
    ∃ ys t, (secB2ABody n q (m + 1)).run' = ([List.ofFn ys], t) ∧
      Step Φ (BuildState.empty _ _) t ((m + 1) * bitGates n + m * (2 * n))
        ((m + 1) * (n * (n - 1))) ((m + 1) * convMuls (n - 1)) ∧
      ∀ j, Has t (ys j) fun z => hornerVal n (randId (m + 1) n 0) (List.range m).reverse
        (n * (n - 1)) (fun z => bitOut n m (randId (m + 1) n 0 + 0) z) z j := by
  have hu : ∀ u ≤ m, ∀ i < n, shareId n u i < (m + 1) * n + (m + 1) * (n * (n - 1)) :=
    fun u hu i hi => shareId_lt _ (⟨u, by omega⟩ : Fin (m + 1)) ⟨i, hi⟩
  have hk := Nat.add_one_mul m (n * (n - 1))
  have hm : D m 0 := by simpa using hD m le_rfl
  obtain ⟨as, v, ev, hv, ha⟩ := run_bit hc m (hu m le_rfl) (BuildState.empty _ _) hm (by
      change (m + 1) * n + 0 + 0 + n * (n - 1) ≤ _
      omega)
  have hr : v.nextRand = n * (n - 1) := hv.rand.trans (Nat.zero_add _)
  obtain ⟨ys, t, et, ht, hy⟩ := run_hornerLoop hc (List.range m).reverse
    (fun u h => hu u (by simp at h; omega)) v (fun i u h => by
      obtain ⟨hle, he⟩ := getElem?_reverse_range h
      have h := hD u hle
      rw [he, Nat.add_one_mul i (n * (n - 1)), Nat.add_comm (i * _)] at h
      rwa [hr])
    as _ (hc.first m _ hm) ha (by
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

/-! ### The semantic gadget -/

/-- The semantic gadget of the conversion of `m + 1` bits: one conversion of one bit for each
input sharing, and the linear combinations of their output shares. The wire `(c, j)` has the value
`∑ u, c u * B u j`, where `B u` is the output sharing for the bit `u`. The output is the
combination `c₀`. -/
abbrev wordSem (n m q : ℕ) (c₀ : Fin (m + 1) → ZMod q) :=
  (secSem n q).shareWise (fun (c : Fin (m + 1) → ZMod q) b => ∑ u, c u * b u) c₀

theorem wordSem_isTotalSNI (n m q : ℕ) [NeZero q] (c₀ : Fin (m + 1) → ZMod q) :
    IsTotalSNI (wordSem n m q c₀) (n - 1) :=
  (secSem_isSNI n q).shareWise _ c₀

/-- The position of a random value of the conversion of the bit `u`. The program converts the bit
`m` first. -/
def wordIdx {n m : ℕ} (p : Fin (m + 1) × (Pair n ⊕ Pair n)) : ℕ :=
  (m - p.1) * (n * (n - 1)) + bitIdx p.2

theorem wordIdx_lt {m : ℕ} (p : Fin (m + 1) × (Pair n ⊕ Pair n)) :
    wordIdx p < (m + 1) * (n * (n - 1)) := by
  have h := bitIdx_lt p.2
  have h' : (m - p.1.val + 1) * (n * (n - 1)) ≤ (m + 1) * (n * (n - 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_one_mul (m - p.1.val)] at h'
  unfold wordIdx
  omega

theorem wordIdx_inj {m : ℕ} : Function.Injective (wordIdx (n := n) (m := m)) := by
  rintro ⟨u, p⟩ ⟨v, p'⟩ h
  have hp := bitIdx_lt p
  have hp' := bitIdx_lt p'
  have hdiv (a b : ℕ) (hb : b < n * (n - 1)) :
      (a * (n * (n - 1)) + b) / (n * (n - 1)) = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have huv : m - u.val = m - v.val := by
    rw [← hdiv (m - u.val) _ hp, ← hdiv (m - v.val) _ hp']
    exact congrArg (· / (n * (n - 1))) h
  obtain rfl : u = v := Fin.ext (by omega)
  exact congrArg (Prod.mk u) (bitIdx_inj (Nat.add_left_cancel h))

theorem card_wordIdx (n m : ℕ) :
    Fintype.card (Fin (m + 1) × (Pair n ⊕ Pair n)) = (m + 1) * (n * (n - 1)) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_bitIdx]

/-- The bijection of the random values: one block for the conversion of each bit. -/
noncomputable def wordEquiv (n m q : ℕ) : (Fin ((m + 1) * (n * (n - 1))) → ZMod q) ≃
    (Fin (m + 1) → (Pair n → ZMod q) × (Pair n → ZMod q)) :=
  (randEquiv _ wordIdx wordIdx_lt wordIdx_inj (card_wordIdx n m)).trans
    ((Equiv.curry _ _ _).trans
      (Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _))

section Cover

variable {m : ℕ}

private theorem block_le {u : ℕ} :
    (m - u) * (n * (n - 1)) + n * (n - 1) ≤ (m + 1) * (n * (n - 1)) := by
  rw [← Nat.add_one_mul (m - u)]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The output shares of the conversion of the bit `u` are the output shares of the copy `u`. -/
private theorem bitOut_inputs (x : Fin (m + 1) → Fin n → ZMod q)
    (ρ : Fin ((m + 1) * (n * (n - 1))) → ZMod q) (u : Fin (m + 1)) (j : Fin n) :
    bitOut n u (randId (m + 1) n 0 + (m - u) * (n * (n - 1))) (inputs x ρ) j =
      (secSem n q).output (fun _ => x u) (wordEquiv n m q ρ u) 0 j := by
  rw [randId_add, Nat.zero_add]
  exact acc_block x ρ u block_le j Finset.univ

/-- Each wire of the conversion of `m + 1` bits is a wire of the semantic gadget. -/
private theorem wordCover_carried (n m q : ℕ) (c₀ : Fin (m + 1) → ZMod q) :
    WordCover n (randId (m + 1) n 0) (Carried (wordSem n m q c₀) (wordEquiv n m q))
      (fun u r => u ≤ m ∧ r = (m - u) * (n * (n - 1)))
      fun H => ∃ c : Fin (m + 1) → ZMod q, ∀ x ρ j, H (inputs x ρ) j =
        ∑ u, c u * (secSem n q).output (fun _ => x u) (wordEquiv n m q ρ u) 0 j where
  conv := by
    rintro u _ ⟨hu, rfl⟩ w hw
    refine ⟨.inl (⟨u, Nat.lt_succ_of_le hu⟩, .inl ⟨w, hw⟩), fun x ρ => ?_⟩
    have h := tri_add_tri n
    have hb := block_le (n := n) (m := m) (u := u)
    beta_reduce
    rw [bitShares_inputs x ρ ⟨u, Nat.lt_succ_of_le hu⟩, randId_add, Nat.zero_add,
      bitRnd_inputs x ρ (by omega)]
    rfl
  refresh := by
    rintro u _ ⟨hu, rfl⟩ i T
    refine ⟨.inl (⟨u, Nat.lt_succ_of_le hu⟩, .inr (.acc i T)), fun x ρ => ?_⟩
    beta_reduce
    rw [randId_add, Nat.zero_add]
    exact acc_block x ρ ⟨u, Nat.lt_succ_of_le hu⟩ block_le i T
  first := by
    rintro u _ ⟨hu, rfl⟩
    refine ⟨Pi.single ⟨u, Nat.lt_succ_of_le hu⟩ 1, fun x ρ j => ?_⟩
    rw [bitOut_inputs x ρ ⟨u, Nat.lt_succ_of_le hu⟩ j]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  double := by
    rintro H ⟨c, hc⟩
    refine ⟨fun u => c u + c u, fun x ρ j => ?_⟩
    simp only [hc, add_mul, Finset.sum_add_distrib]
  add := by
    rintro H u _ ⟨hu, rfl⟩ ⟨c, hc⟩
    refine ⟨fun v => c v + (Pi.single ⟨u, Nat.lt_succ_of_le hu⟩ 1 : Fin (m + 1) → ZMod q) v,
      fun x ρ j => ?_⟩
    beta_reduce
    rw [hc, bitOut_inputs x ρ ⟨u, Nat.lt_succ_of_le hu⟩ j]
    simp only [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  wire := by
    rintro H ⟨c, hc⟩ j
    exact ⟨.inr (c, j), fun x ρ => hc x ρ j⟩

end Cover

/-- The circuit of Algorithm 9 refines the semantic gadget, for some coefficients of the output.
The theorem `Masking.secB2A_implements` gives the value of the output. -/
theorem secB2A_refines (n m q : ℕ) : ∃ c₀ : Fin (m + 1) → ZMod q,
    ((secB2A n (m + 1) q).toGadget (modInterp q)).Refines (wordSem n m q c₀)
      (wordEquiv n m q) := by
  -- The type of the wires does not depend on the coefficients of the output.
  have hc := wordCover_carried n m q 0
  have hD : ∀ u ≤ m, u ≤ m ∧ (m - u) * (n * (n - 1)) = (m - u) * (n * (n - 1)) :=
    fun u hu => ⟨hu, rfl⟩
  obtain ⟨ys, t, et, ht, hy⟩ := run_secB2A m hc hD
  obtain ⟨c₀, h₀⟩ := hc.hornerVal (List.range m).reverse (n * (n - 1)) _
    (hc.first m 0 ⟨le_rfl, by simp⟩) fun i u h => by
      obtain ⟨hle, he⟩ := getElem?_reverse_range h
      exact ⟨hle, by rw [he, Nat.add_one_mul i, Nat.add_comm]⟩
  have hcov : Covered t (Carried (wordSem n m q c₀) (wordEquiv n m q)) := by
    refine ht.cov (covered_inputs
      (fun i j => ⟨.inl (i, .inl ⟨.share j, j.isLt⟩), fun x ρ => ?_⟩) fun u => ?_)
    · change extX (x i) j = x i j
      simp [extX]
    · obtain ⟨⟨v, p⟩, hp⟩ := exists_randEquiv (wordIdx (n := n) (m := m)) wordIdx_lt wordIdx_inj
        (card_wordIdx n m) u
      obtain ⟨w, hw⟩ := secSem_exists_rand (q := q) p
      exact ⟨.inl (v, w), fun x ρ =>
        (hw (fun _ => x v) _).trans (by cases p <;> exact congrArg ρ (Fin.ext hp))⟩
  refine ⟨c₀, refines_of_run et _ _ ⟨.inl (0, .inr .zero), fun _ _ => rfl⟩ hcov fun x ρ j => ?_⟩
  rw [(hy j).val]
  exact h₀ x ρ j

end ModQ

open ModQ

theorem secB2A_buildOk (n k q : ℕ) (hk : 1 ≤ k) :
    MaskedCircuit.buildOk k n n 1 (k * (n * (n - 1))) (secB2ABody n q k) = true := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ys, t, et, ht, hy⟩ := run_secB2A (q := q) m (wordCover_true n _) fun _ _ => trivial
  exact ModQ.buildOk_ofFn et ht.ok (ht.rand.trans (Nat.zero_add _)) fun j => (hy j).lt

/-- Correctness, for `k ≥ 1`: in `ZMod q`, the sum of the output shares is `∑ u, 2 ^ u * x u`,
where `x u` is the secret of the input sharing `u`. This is an equality of residues. For example,
for `k = 2` and `q = 3`, two bits with the value one give the residue zero. -/
theorem secB2A_implements (n k q : ℕ) (hk : 1 ≤ k) :
    Implements ((secB2A n k q).toGadget (modInterp q)) (bitEncoding n (ZMod q))
      (addEncoding n (ZMod q)) (fun s _ => ∑ u : Fin k, 2 ^ (u : ℕ) * s u) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ys, t, et, ht, hy⟩ := run_secB2A (q := q) m (wordCover_true n _) fun _ _ => trivial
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

/-- Correctness for shares that are bits, for `k ≥ 1`. Each `b u` is a tuple of `n` bits, and its
XOR is the bit `u` of the secret. In `ZMod q`, the sum of the output shares is the residue of the
number with these bits. -/
theorem secB2A_bits (n k q : ℕ) (hk : 1 ≤ k) (b : Fin k → Fin n → Bool)
    (r : Fin (k * (n * (n - 1))) → ZMod q) :
    ∑ j, ((secB2A n k q).toGadget (modInterp q)).output (fun u j => ringBit (b u j)) r 0 j =
      ∑ u : Fin k, 2 ^ (u : ℕ) * ringBit ((boolEncoding n).decode (b u)) := by
  refine (secB2A_implements n k q hk _ r 0).trans (Finset.sum_congr rfl fun u _ => ?_)
  change 2 ^ (u : ℕ) * (bitEncoding n (ZMod q)).decode (fun j => ringBit (b u j)) = _
  rw [bitEncoding_bits]

/-! ### Security -/

/-- The conversion of `k` bits is `(n - 1)`-SNI, with a bound on the total number of input shares:
the simulation uses at most `|P|` shares of all `k` input sharings together, where `P` is the set
of the internal probes. The input shares are arbitrary elements of `ZMod q`. -/
theorem secB2A_isTotalSNI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsTotalSNI ((secB2A n k q).toGadget (modInterp q)) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨c₀, h⟩ := secB2A_refines n m q
  exact h.isTotalSNI (wordSem_isTotalSNI n m q c₀)

/-- The conversion of `k` bits is `(n - 1)`-SNI (Proposition 5 of the reference). The input shares
are arbitrary elements of `ZMod q`. -/
theorem secB2A_isSNI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsSNI ((secB2A n k q).toGadget (modInterp q)) (n - 1) :=
  (secB2A_isTotalSNI n k q hk).isSNI

/-- Probing security for bits: for independent and uniformly random Boolean sharings of `k` bits,
the values on each set of at most `n` wires of the conversion with `n + 1` shares have a
distribution that does not depend on the bits. -/
theorem secB2A_probing_bits (n k q : ℕ) [NeZero q] (hk : 1 ≤ k)
    (P : Finset (Option (Wire (secB2A (n + 1) k q).inputCount (secB2A (n + 1) k q).size)))
    (hP : P.card ≤ n) (s s' : Fin k → Bool) :
    SameDist
      (fun p : ((u : Fin k) → (boolEncoding (n + 1)).Sharing (s u)) ×
          (Fin (secB2A (n + 1) k q).randCount → ZMod q) =>
        ((secB2A (n + 1) k q).toGadget (modInterp q)).obs P
          (fun u j => ringBit ((p.1 u).1 j)) p.2)
      (fun p : ((u : Fin k) → (boolEncoding (n + 1)).Sharing (s' u)) ×
          (Fin (secB2A (n + 1) k q).randCount → ZMod q) =>
        ((secB2A (n + 1) k q).toGadget (modInterp q)).obs P
          (fun u j => ringBit ((p.1 u).1 j)) p.2) :=
  (secB2A_isSNI (n + 1) k q hk).isNI.sameDist_embedded (boolEncoding_isPrivate n) ringBit P hP s s'

/-! ### Words -/

/-- Correctness for words: the sum of the output shares modulo `q` is the residue of the unsigned
value of the secret word. -/
theorem secB2AWord_correct (n k q : ℕ) (hk : 1 ≤ k) (x : Fin n → BitVec k)
    (r : Fin (secB2A n k q).randCount → ZMod q) :
    ∑ j, toResidue ((secB2AWord n k q).output (fun _ j => .inl (x j)) r 0 j) =
      (((xorEncoding n k).decode x).toNat : ZMod q) := by
  have h : (fun (u : Fin k) (j : Fin n) => (((ExtractWire.bit u j).value x).toNat : ZMod q)) =
      fun (u : Fin k) j => ringBit (bitColumn x u j) :=
    funext fun u => funext fun j => ExtractWire.toNat_value_bit x u j
  change ∑ j, ((secB2A n k q).toGadget (modInterp q)).output
    (fun u j => (((ExtractWire.bit u j).value x).toNat : ZMod q)) r 0 j = _
  rw [h, ← sum_ringBit_getLsbD]
  refine (secB2A_bits n k q hk (fun u => bitColumn x u) r).trans ?_
  simp only [decode_bitColumn]

/-- If the secret word is below the modulus, the sum of the output shares determines it. -/
theorem secB2AWord_val (n k q : ℕ) (hk : 1 ≤ k) (x : Fin n → BitVec k)
    (r : Fin (secB2A n k q).randCount → ZMod q) (hx : ((xorEncoding n k).decode x).toNat < q) :
    (∑ j, toResidue ((secB2AWord n k q).output (fun _ j => .inl (x j)) r 0 j)).val =
      ((xorEncoding n k).decode x).toNat := by
  rw [secB2AWord_correct n k q hk, ZMod.val_natCast_of_lt hx]

/-- The conversion of a word is `(n - 1)`-SNI. The adversary can probe the shares of the word, the
two results of the extraction of each bit, and each wire of the circuit. -/
theorem secB2AWord_isSNI (n k q : ℕ) [NeZero q] (hk : 1 ≤ k) :
    IsSNI (secB2AWord n k q) (n - 1) := by
  intro P O hP
  have hr : P.toRight.card ≤ P.card := Finset.card_toRight_le
  obtain ⟨S, hS, hs⟩ := secB2A_isTotalSNI n k q hk P.toRight O (by omega)
  let T : Finset (Fin n) := P.toLeft.image ExtractWire.idx ∪ Finset.univ.biUnion S
  have hT : T.card ≤ P.card := by
    have h₁ : (P.toLeft.image ExtractWire.idx).card ≤ P.toLeft.card := Finset.card_image_le
    have h₂ : (Finset.univ.biUnion S).card ≤ P.toRight.card := Finset.card_biUnion_le.trans hS
    have h₃ : P.toLeft.card + P.toRight.card = P.card := Finset.card_toLeft_add_card_toRight
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans h₃.le)
  refine ⟨fun _ => T, fun _ => hT, fun x y hxy => ?_⟩
  have hw : ∀ j ∈ T, toWord (x 0 j) = toWord (y 0 j) := fun j hj => congrArg toWord (hxy 0 j hj)
  obtain ⟨e, he⟩ := (hs
    (fun u j => (((ExtractWire.bit u j).value fun j => toWord (x 0 j)).toNat : ZMod q))
    (fun u j => (((ExtractWire.bit u j).value fun j => toWord (y 0 j)).toNat : ZMod q))
    fun u j hj => congrArg (fun w : BitVec k => (w.toNat : ZMod q))
      (ExtractWire.value_congr (.bit u j) (hw j (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hj⟩))))).exists_equiv
  refine sameDist_of_equiv e fun r => ?_
  funext ⟨w, hwP⟩
  rcases Finset.mem_union.mp hwP with h | h
  · rcases w with w | w
    · exact congrArg Sum.inl (ExtractWire.value_congr w (hw _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr h))))).symm
    · exact congrArg Sum.inr (congrFun (he r)
        ⟨w, Finset.mem_union_left _ (Finset.mem_toRight.mpr h)⟩)
  · obtain ⟨⟨i, j⟩, hj, rfl⟩ := Finset.mem_image.mp h
    exact congrArg Sum.inr (congrFun (he r)
      ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), hj, rfl⟩)⟩)

/-- Probing security for words: for a uniformly random Boolean sharing of a `k`-bit word with
`n + 1` shares, the values on each set of at most `n` wires of the extraction and of the circuit
have a distribution that does not depend on the word. -/
theorem secB2AWord_probing (n k q : ℕ) [NeZero q] (hk : 1 ≤ k)
    (P : Finset (ExtractWire (n + 1) k ⊕
      Option (Wire (secB2A (n + 1) k q).inputCount (secB2A (n + 1) k q).size)))
    (hP : P.card ≤ n) (s s' : Fin 1 → BitVec k) :
    SameDist
      (fun p : ((i : Fin 1) → (xorEncoding (n + 1) k).Sharing (s i)) ×
          (Fin (secB2A (n + 1) k q).randCount → ZMod q) =>
        (secB2AWord (n + 1) k q).obs P (fun i j => .inl ((p.1 i).1 j)) p.2)
      (fun p : ((i : Fin 1) → (xorEncoding (n + 1) k).Sharing (s' i)) ×
          (Fin (secB2A (n + 1) k q).randCount → ZMod q) =>
        (secB2AWord (n + 1) k q).obs P (fun i j => .inl ((p.1 i).1 j)) p.2) :=
  (secB2AWord_isSNI (n + 1) k q hk).isNI.sameDist_embedded (xorEncoding_isPrivate n k) Sum.inl
    P hP s s'

/-! ### The cost -/

/-- The number of gates: `k` conversions of one bit and `2 * n` additions for each bit after the
first. -/
theorem secB2A_size (n k q : ℕ) (hk : 1 ≤ k) :
    (secB2A n k q).size + 2 * n = k * (ModQ.bitGates n + 2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ys, t, et, ht, _⟩ := run_secB2A (q := q) m (wordCover_true n _) fun _ _ => trivial
  have hs : (secB2A n (m + 1) q).size = (m + 1) * ModQ.bitGates n + m * (2 * n) := by
    change (secB2ABody n q (m + 1)).run'.2.size = _
    rw [et, ht.size]
    exact Nat.zero_add _
  rw [hs, Nat.mul_add, Nat.succ_mul m (2 * n)]
  omega

/-- The number of random values is `k * n * (n - 1)`, for each `k`. Each random value is an element
of `ZMod q`. The security statements take these elements as uniform and independent. This count
does not tell how many random bits a sampler needs. -/
theorem secB2A_randCount (n k q : ℕ) : (secB2A n k q).randCount = k * (n * (n - 1)) := rfl

/-- The number of multiplication gates is `k * (n ^ 2 + n - 2) / 2`. -/
theorem secB2A_mulCount (n k q : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 * (secB2A n k q).countOps (fun op => !op.IsAddAffine) + 2 * k = k * (n * n + n) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ys, t, et, ht, _⟩ := run_secB2A (q := q) m (wordCover_true n _) fun _ _ => trivial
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
random value. The circuit has `T - 2 k n` gates and random values. The term `2 k n` in this theorem
is an assumption on the cost outside of the circuit: two operations for the extraction
`(x >> j) ∧ 1` of each bit of each share. The circuit has separate sharings of the bits as input,
and it has no such operation. `Masking.card_extractWire` counts these operations in the model of
the extraction. -/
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
