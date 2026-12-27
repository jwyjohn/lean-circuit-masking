/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.ModQ.Linear
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The multiplication over `ZMod q`

## Main definitions

* `Masking.modMul n q`: the multiplication of Ishai, Sahai and Wagner with additive sharings
  modulo `q`. It has `n ^ 2` multiplication gates and `n * (n - 1) / 2` random values.
  It is `(n - 1)`-SNI.

For each pair `i < j`, the program computes `r i j` and
`r j i = (a i * b j - r i j) + a j * b i`. Output share `i` is
`a i * b i + ∑ j ≠ i, r i j`.

## Implementation notes

The proof of `Masking.iswMul_isSNI` is for words with XOR and AND only. This file does not use
that proof. The security comes from `Masking.MaskedMatrix.gadget_isSNI`.

## References

* Y. Ishai, A. Sahai, D. Wagner, *Private Circuits: Securing Hardware against Probing Attacks*,
  CRYPTO 2003.
* T. Schneider, C. Paglialonga, T. Oder, T. Güneysu, *Efficiently Masking Binomial Sampling at
  Arbitrary Orders for Lattice-Based Crypto*, PKC 2019. Algorithm 4 uses a multiplication
  with the name `SecMul`. The paper does not list its program.

The program in this file is a reconstruction, not compared with the paper: it is the sequence of
the gates of `Masking.iswMul`, with the XOR replaced by the addition and the subtraction modulo
`q`. The algorithms of the paper that this project proves (Algorithms 5 to 9) do not use it.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits MaskedMatrix

variable {q n : ℕ}

namespace ModQ

variable {N : ℕ}

/-- One step of the multiplication: the two masked entries of a pair. -/
def mulStepM (base : ℕ) (as bs : Fin n → WireId) (tab : Fin n → Fin n → WireId)
    (p : Fin n × Fin n) : BuildM (modSignature q) N (Fin n → Fin n → WireId) := do
  let r ← freshRand base
  let t ← mul (as p.1) (bs p.2)
  let u ← sub t r
  let v ← mul (as p.2) (bs p.1)
  let w ← add u v
  pure fun i j => if i = p.1 ∧ j = p.2 then r else if i = p.2 ∧ j = p.1 then w else tab i j

/-- One output share: the sum of one row of the masked matrix. -/
def mulRowM (as bs : Fin n → WireId) (tab : Fin n → Fin n → WireId) (i : Fin n) :
    BuildM (modSignature q) N WireId := do
  let c ← mul (as i) (bs i)
  ((List.finRange n).filter (· ≠ i)).foldlM (fun c j => add c (tab i j)) c

/-- The multiplication of two tuples of share wires. -/
def mulM (base : ℕ) (as bs : Fin n → WireId) :
    BuildM (modSignature q) N (Fin n → WireId) := do
  let tab ← (pairList n).foldlM (mulStepM base as bs) fun _ _ => 0
  tabulateM (mulRowM as bs tab) (List.finRange n)

/-- The matrix of the products of the shares. -/
def prods (a b : Fin n → ZMod q) (i j : Fin n) : ZMod q := a i * b j

section Run

variable (Φ : Fn q N → Prop) (as bs : Fin n → WireId) (A B : (Fin N → ZMod q) → Fin n → ZMod q)

private theorem run_mulLoop (base b : ℕ) (hN : ∀ i j : Fin n, i < j → b + pairIdx i j < N)
    (hprod : ∀ i j, Φ fun z => prods (A z) (B z) i j)
    (hhalf : ∀ i j, i < j → Φ fun z => prods (A z) (B z) i j - rnd b z i j)
    (hfull : ∀ i j, i < j →
      Φ fun z => prods (A z) (B z) i j - rnd b z i j + prods (A z) (B z) j i)
    (l : List (Fin n × Fin n)) (s : State q N) (tab : Fin n → Fin n → WireId)
    (K : Fin n → Fin n → Prop) (hl : ∀ p ∈ l, p.1 < p.2)
    (ha : ∀ i, Has s (as i) fun z => A z i) (hb : ∀ i, Has s (bs i) fun z => B z i)
    (hidx : ∀ k (h : k < l.length), base + s.nextRand + k = b + pairIdx l[k].1 l[k].2)
    (hK : ∀ i j, K i j → Has s (tab i j) fun z => entry (prods (A z) (B z)) (rnd b z) i j) :
    ∃ tab' t, l.foldlM (mulStepM base as bs) tab s = (tab', t) ∧
      Step Φ s t (4 * l.length) l.length (2 * l.length) ∧
      ∀ i j, K i j ∨ (i, j) ∈ l ∨ (j, i) ∈ l →
        Has t (tab' i j) fun z => entry (prods (A z) (B z)) (rnd b z) i j := by
  induction l generalizing s tab K with
  | nil => exact ⟨tab, s, rfl, .refl s, by simpa using hK⟩
  | cons p l ih =>
    obtain ⟨i, j⟩ := p
    have hij : i < j := hl (i, j) (by simp)
    have hid : base + s.nextRand = b + pairIdx i j := hidx 0 (by simp)
    obtain ⟨s₁, e₁, h₁, hr⟩ := run_rand Φ s base (by rw [hid]; exact hN i j hij)
    have hr' : Has s₁ (base + s.nextRand) fun z => rnd b z i j := by
      refine hr.congr fun z => ?_
      rw [hid]
      rfl
    obtain ⟨t, s₂, e₂, h₂, ht⟩ := run_mul Φ ((ha i).keep h₁) ((hb j).keep h₁) (hprod i j)
    obtain ⟨u, s₃, e₃, h₃, hu⟩ := run_sub Φ ht (hr'.keep h₂) (hhalf i j hij)
    have h₁₃ := (h₁.trans h₂).trans h₃
    obtain ⟨v, s₄, e₄, h₄, hv⟩ := run_mul Φ ((ha j).keep h₁₃) ((hb i).keep h₁₃) (hprod j i)
    obtain ⟨w, s₅, e₅, h₅, hw⟩ := run_add Φ (hu.keep h₄) hv (hfull i j hij)
    have hs := (h₁₃.trans h₄).trans h₅
    let tab₁ := fun a a' => if a = i ∧ a' = j then base + s.nextRand
      else if a = j ∧ a' = i then w else tab a a'
    obtain ⟨tab', s₆, e₆, h₆, hT⟩ := ih s₅ tab₁
      (fun a a' => K a a' ∨ (a = i ∧ a' = j) ∨ (a = j ∧ a' = i))
      (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (fun a => (ha a).keep hs)
      (fun a => (hb a).keep hs) (by
        intro k hk
        have h := hidx (k + 1) (by simpa using hk)
        have hn := hs.rand
        simp only [List.getElem_cons_succ] at h
        omega) (by
        intro a a' hK'
        unfold tab₁
        by_cases h : a = i ∧ a' = j
        · obtain ⟨rfl, rfl⟩ := h
          rw [ite_eq_left ⟨rfl, rfl⟩]
          refine (hr'.keep (((h₂.trans h₃).trans h₄).trans h₅)).congr fun z => ?_
          simp [entry, hij, hij.ne]
        rw [ite_eq_right h]
        by_cases h' : a = j ∧ a' = i
        · obtain ⟨rfl, rfl⟩ := h'
          rw [ite_eq_left ⟨rfl, rfl⟩]
          refine hw.congr fun z => ?_
          simp [entry, hij.ne', hij.not_gt, prods]
        rw [ite_eq_right h']
        exact (hK a a' (by tauto)).keep hs)
    refine ⟨tab', s₆, ?_, (hs.trans h₆).cast ?_ ?_ ?_, fun a a' h => hT a a' ?_⟩
    · simp only [List.foldlM_cons, mulStepM, BuildM.bind_apply, BuildM.pure_apply, e₁, e₂, e₃,
        e₄, e₅]
      exact e₆
    · rw [List.length_cons]
      omega
    · rw [List.length_cons]
      omega
    · rw [List.length_cons]
      omega
    · simp only [List.mem_cons, Prod.mk.injEq] at h
      tauto

private theorem run_mulFold (b : ℕ) (tab : Fin n → Fin n → WireId) (i : Fin n)
    (hacc : ∀ T, Φ fun z => acc (prods (A z) (B z)) (rnd b z) i T)
    (l : List (Fin n)) (s : State q N) (c : WireId) (T : Finset (Fin n)) (hnd : l.Nodup)
    (hl : ∀ j ∈ l, j ∉ T)
    (htab : ∀ j ∈ l, Has s (tab i j) fun z => entry (prods (A z) (B z)) (rnd b z) i j)
    (hc : Has s c fun z => acc (prods (A z) (B z)) (rnd b z) i T) :
    ∃ c' t, ∃ T' : Finset (Fin n), l.foldlM (fun c j => add c (tab i j)) c s = (c', t) ∧
      Step Φ s t l.length 0 0 ∧
      Has t c' (fun z => acc (prods (A z) (B z)) (rnd b z) i T') ∧
      ∀ j, j ∈ T ∨ j ∈ l → j ∈ T' := by
  induction l generalizing s c T with
  | nil => exact ⟨c, s, T, rfl, .refl s, hc, by simp⟩
  | cons j l ih =>
    obtain ⟨hjl, hnd'⟩ := List.nodup_cons.mp hnd
    have e (z) := acc_insert (prods (A z) (B z)) (rnd b z) (i := i) (hl j (by simp))
    obtain ⟨d, u, eu, hu, hd⟩ := run_add Φ hc (htab j (by simp)) (by
      rw [← funext e]
      exact hacc _)
    obtain ⟨c', t, T', et, ht, hc', hT'⟩ := ih u d (insert j T) hnd' (by
        intro a ha
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hjl (h ▸ ha), hl a (List.mem_cons_of_mem _ ha)⟩)
      (fun a ha => (htab a (List.mem_cons_of_mem _ ha)).keep hu) (hd.congr fun z => (e z).symm)
    refine ⟨c', t, T', ?_, (hu.trans ht).cast ?_ rfl rfl, hc', fun a ha => hT' a ?_⟩
    · simp only [List.foldlM_cons, BuildM.bind_apply, eu]
      exact et
    · rw [List.length_cons, Nat.add_comm]
    · rw [Finset.mem_insert]
      simp only [List.mem_cons] at ha
      tauto

/-- The multiplication gives the row sums of the masked matrix of the products. -/
theorem run_mulM (base : ℕ) (s : State q N) (ha : ∀ i, Has s (as i) fun z => A z i)
    (hb : ∀ i, Has s (bs i) fun z => B z i) (hN : base + s.nextRand + n * (n - 1) / 2 ≤ N)
    (hprod : ∀ i j, Φ fun z => prods (A z) (B z) i j)
    (hhalf : ∀ i j, i < j →
      Φ fun z => prods (A z) (B z) i j - rnd (base + s.nextRand) z i j)
    (hfull : ∀ i j, i < j → Φ fun z =>
      prods (A z) (B z) i j - rnd (base + s.nextRand) z i j + prods (A z) (B z) j i)
    (hacc : ∀ i T, Φ fun z => acc (prods (A z) (B z)) (rnd (base + s.nextRand) z) i T) :
    ∃ ys t, mulM base as bs s = (ys, t) ∧
      Step Φ s t (4 * (pairList n).length + n * n) (n * (n - 1) / 2) (n * n) ∧
      ∀ i, Has t (ys i) fun z =>
        acc (prods (A z) (B z)) (rnd (base + s.nextRand) z) i Finset.univ := by
  have hlen : (pairList n).length = n * (n - 1) / 2 := (length_pairList n).trans (card_pair n)
  have htwo : 2 * (pairList n).length + n = n * n := by
    rw [length_pairList]
    exact two_mul_card_pair n
  obtain ⟨tab, u, eu, hu, htab⟩ := run_mulLoop Φ as bs A B base (base + s.nextRand)
    (fun i j h => by have := pairIdx_lt h; omega) hprod hhalf hfull (pairList n) s (fun _ _ => 0)
    (fun _ _ => False) (fun p hp => mem_pairList.mp hp) ha hb
    (fun k hk => by rw [pairIdx, Prod.mk.eta, (nodup_pairList n).idxOf_getElem])
    (fun _ _ h => h.elim)
  have hrow : ∀ (i : Fin n) v g' d', Step Φ u v g' 0 d' → ∃ c t,
      mulRowM as bs tab i v = (c, t) ∧ Step Φ v t n 0 1 ∧
        Has t c fun z =>
          acc (prods (A z) (B z)) (rnd (base + s.nextRand) z) i Finset.univ := by
    intro i v g' d' hv
    obtain ⟨c, w, ew, hw, hc⟩ := run_mul Φ (((ha i).keep hu).keep hv) (((hb i).keep hu).keep hv)
      (hprod i i)
    let l := (List.finRange n).filter (· ≠ i)
    have hl : ∀ j, j ∈ l ↔ j ≠ i := fun j => by simp [l]
    have len : l.length + 1 = n := by
      have h := List.length_erase_of_mem (List.mem_finRange i)
      have hn := i.isLt
      rw [(List.nodup_finRange n).erase_eq_filter, List.length_finRange] at h
      have h' : l.length = n - 1 := by simpa [l, bne_eq, Bool.beq_eq_decide_eq] using h
      omega
    obtain ⟨c', t, T, et, ht, hc', hT⟩ := run_mulFold Φ A B (base + s.nextRand) tab i (hacc i) l w
      c {i} ((List.nodup_finRange n).filter _) (fun j hj => by simpa using (hl j).mp hj)
      (fun j hj => by
        refine ((htab i j (.inr ?_)).keep hv).keep hw
        rcases lt_or_gt_of_ne ((hl j).mp hj) with h | h
        · exact .inr (mem_pairList.mpr h)
        · exact .inl (mem_pairList.mpr h))
      (hc.congr fun z =>
        (acc_singleton (prods (A z) (B z)) (rnd (base + s.nextRand) z) i).symm)
    have hu : T = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro j
      refine hT j ?_
      rw [Finset.mem_singleton, hl]
      exact em _
    refine ⟨c', t, ?_, (hw.trans ht).cast (by omega) rfl rfl, hu ▸ hc'⟩
    simp only [mulRowM, BuildM.bind_apply, ew]
    exact et
  obtain ⟨ys, t, et, ht, hy⟩ := run_tabulate Φ (mulRowM as bs tab) _ n 1 (List.finRange n) u hrow
  refine ⟨ys, t, ?_, (hu.trans ht).cast ?_ hlen ?_, fun i => hy i (List.mem_finRange i)⟩
  · simp only [mulM, BuildM.bind_apply, eu, et]
  · rw [List.length_finRange]
  · rw [List.length_finRange]
    omega

end Run

/-- The matrix of the products, as a function of the two input sharings. -/
def mulMatrix (x : Fin 2 → Fin n → ZMod q) : Fin n → Fin n → ZMod q := prods (x 0) (x 1)

/-- The semantic gadget of the multiplication. -/
abbrev mulSem (n q : ℕ) :
    Gadget (Fin 2) (Fin 1) n n (ZMod q) (Pair n → ZMod q) (MaskedMatrix.Wire (Fin 2) n) :=
  MaskedMatrix.gadget mulMatrix

theorem mulSem_isSNI (n q : ℕ) [NeZero q] : IsSNI (mulSem n q) (n - 1) := by
  refine gadget_isSNI (row := fun u => decide (u = 0)) ⟨fun x y i j h => ?_⟩
  have h₀ : x 0 i = y 0 i := h 0
  have h₁ : x 1 j = y 1 j := h 1
  simp [mulMatrix, prods, h₀, h₁]

theorem mulSem_implements (n q : ℕ) :
    Implements (mulSem n q) (addEncoding n (ZMod q)) (addEncoding n (ZMod q))
      (fun s _ => s 0 * s 1) := by
  intro x r k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact (sum_entry (mulMatrix x) (ext r)).trans (Finset.sum_mul_sum _ _ _ _).symm

end ModQ

/-- The program of the multiplication over `ZMod q`. -/
def modMulBody (n q : ℕ) :
    BuildM (modSignature q) (2 * n + n * (n - 1) / 2) (List (List WireId)) := do
  let ys ← ModQ.mulM (randId 2 n 0) (fun i : Fin n => shareId n 0 i) fun i => shareId n 1 i
  pure [List.ofFn ys]

/-- The multiplication with `n` shares and `n * (n - 1) / 2` random values over `ZMod q`. -/
def modMul (n q : ℕ) : MaskedCircuit (modSignature q) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (n * (n - 1) / 2) (modMulBody n q)

namespace ModQ

/-- The sharing `u` in the input vector of a circuit. -/
def shares {N : ℕ} (n u : ℕ) (z : Fin N → ZMod q) (i : Fin n) : ZMod q := look z (shareId n u i)

theorem shares_inputs {m r : ℕ} (x : Fin m → Fin n → ZMod q) (ρ : Fin r → ZMod q) (u : Fin m) :
    shares n u (inputs x ρ) = x u := funext fun i => look_share x ρ u i

theorem run_modMul (Φ : Fn q (2 * n + n * (n - 1) / 2) → Prop)
    (hprod : ∀ i j, Φ fun z => prods (shares n 0 z) (shares n 1 z) i j)
    (hhalf : ∀ i j, i < j →
      Φ fun z => prods (shares n 0 z) (shares n 1 z) i j - rnd (randId 2 n 0) z i j)
    (hfull : ∀ i j, i < j → Φ fun z => prods (shares n 0 z) (shares n 1 z) i j -
      rnd (randId 2 n 0) z i j + prods (shares n 0 z) (shares n 1 z) j i)
    (hacc : ∀ i T, Φ fun z =>
      acc (prods (shares n 0 z) (shares n 1 z)) (rnd (randId 2 n 0) z) i T) :
    ∃ ys t, (modMulBody n q).run' = ([List.ofFn ys], t) ∧
      Step Φ (BuildState.empty _ _) t (4 * (pairList n).length + n * n) (n * (n - 1) / 2)
        (n * n) ∧
      ∀ i : Fin n, Has t (ys i) fun z =>
        acc (prods (shares n 0 z) (shares n 1 z)) (rnd (randId 2 n 0) z) i Finset.univ := by
  obtain ⟨ys, t, et, ht, hy⟩ := run_mulM Φ (fun i : Fin n => shareId n 0 i)
    (fun i => shareId n 1 i) (shares n 0) (shares n 1) (randId 2 n 0) (BuildState.empty _ _)
    (fun i => has_input _ (shareId_lt _ (0 : Fin 2) i))
    (fun i => has_input _ (shareId_lt _ (1 : Fin 2) i)) le_rfl hprod hhalf hfull hacc
  refine ⟨ys, t, ?_, ht, hy⟩
  simp only [BuildM.run', modMulBody, BuildM.bind_apply, BuildM.pure_apply, et]

theorem modMul_refines (n q : ℕ) :
    ((modMul n q).toGadget (modInterp q)).Refines (mulSem n q) (pairEquiv n q) := by
  have hm (x : Fin 2 → Fin n → ZMod q) (ρ : Fin (n * (n - 1) / 2) → ZMod q) :
      prods (shares n 0 (inputs x ρ)) (shares n 1 (inputs x ρ)) = mulMatrix x :=
    congrArg₂ prods (shares_inputs x ρ 0) (shares_inputs x ρ 1)
  have hr (x : Fin 2 → Fin n → ZMod q) (ρ : Fin (n * (n - 1) / 2) → ZMod q) {i j : Fin n}
      (h : i < j) : rnd (randId 2 n 0) (inputs x ρ) i j = pairEquiv n q ρ ⟨(i, j), h⟩ := by
    rw [rnd_inputs x ρ h, ext, dite_eq_left h]
  have ha (x : Fin 2 → Fin n → ZMod q) (ρ : Fin (n * (n - 1) / 2) → ZMod q) (i : Fin n) (T) :
      acc (prods (shares n 0 (inputs x ρ)) (shares n 1 (inputs x ρ)))
        (rnd (randId 2 n 0) (inputs x ρ)) i T =
          acc (mulMatrix x) (ext (pairEquiv n q ρ)) i T := by
    rw [hm, acc_congr fun i j h => rnd_inputs x ρ h]
  obtain ⟨ys, t, et, ht, hy⟩ := run_modMul (Carried (mulSem n q) (pairEquiv n q))
    (fun i j => ⟨.prod i j, fun x ρ => by beta_reduce; rw [hm]; rfl⟩)
    (fun i j h => ⟨.half ⟨(i, j), h⟩, fun x ρ => by beta_reduce; rw [hm, hr x ρ h]; rfl⟩)
    (fun i j h => ⟨.full ⟨(i, j), h⟩, fun x ρ => by beta_reduce; rw [hm, hr x ρ h]; rfl⟩)
    fun i T => ⟨.acc i T, fun x ρ => ha x ρ i T⟩
  refine refines_of_run et _ _ ⟨.zero, fun _ _ => rfl⟩ (ht.cov (covered_inputs
    (fun i j => ⟨.share i j, fun _ _ => rfl⟩) fun u => ?_)) fun x ρ j => ?_
  · obtain ⟨p, hp⟩ := exists_randEquiv (fun p : Pair n => pairIdx p.1.1 p.1.2)
      (fun p => pairIdx_lt p.2) (fun _ _ h => pairIdx_inj h) (card_pair n) u
    exact ⟨.rand p, fun x ρ => congrArg ρ (Fin.ext hp)⟩
  · rw [(hy j).val]
    exact ha x ρ j _

end ModQ

theorem modMul_buildOk (n q : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (n * (n - 1) / 2) (modMulBody n q) = true := by
  obtain ⟨ys, t, et, ht, hy⟩ := ModQ.run_modMul (n := n) (q := q) (fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun _ _ => trivial
  exact ModQ.buildOk_ofFn et ht.ok (ht.rand.trans (Nat.zero_add _)) fun j => (hy j).lt

/-- The cost is `3 * n ^ 2 - 2 * n` gates. -/
theorem modMul_size (n q : ℕ) : (modMul n q).size + 2 * n = 3 * n * n := by
  obtain ⟨ys, t, et, ht, _⟩ := ModQ.run_modMul (n := n) (q := q) (fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun _ _ => trivial
  have h := ModQ.two_mul_card_pair n
  rw [← ModQ.length_pairList] at h
  have hs : (modMul n q).size = 4 * (ModQ.pairList n).length + n * n := by
    change (modMulBody n q).run'.2.size = _
    rw [et, ht.size]
    exact Nat.zero_add _
  rw [hs, Nat.mul_assoc]
  omega

theorem modMul_randCount (n q : ℕ) : (modMul n q).randCount = n * (n - 1) / 2 := rfl

/-- The cost is `n ^ 2` multiplication gates. -/
theorem modMul_mulCount (n q : ℕ) :
    (modMul n q).countOps (fun op => !op.IsAddAffine) = n * n := by
  obtain ⟨ys, t, et, ht, _⟩ := ModQ.run_modMul (n := n) (q := q) (fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun _ _ => trivial
  have h := congrArg (fun s : ModQ.State q (2 * n + n * (n - 1) / 2) =>
    countOps s.program (fun op => !op.IsAddAffine)) (congrArg Prod.snd et)
  exact h.trans (ht.cost.trans (Nat.zero_add _))

/-- Correctness: the gadget computes the product of the secrets modulo `q`. -/
theorem modMul_implements (n q : ℕ) :
    Implements ((modMul n q).toGadget (modInterp q)) (addEncoding n (ZMod q))
      (addEncoding n (ZMod q)) (fun s _ => s 0 * s 1) :=
  (ModQ.modMul_refines n q).implements (ModQ.mulSem_implements n q)

/-- The multiplication over `ZMod q` is `(n - 1)`-SNI. -/
theorem modMul_isSNI (n q : ℕ) [NeZero q] :
    IsSNI ((modMul n q).toGadget (modInterp q)) (n - 1) :=
  (ModQ.modMul_refines n q).isSNI (ModQ.mulSem_isSNI n q)

end Masking
