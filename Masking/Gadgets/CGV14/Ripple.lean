/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.CGV14.Conversion

/-!
# The ripple-carry addition of Coron, Großschädl and Vadnala (CHES 2014)

This is Algorithm 1 (`SecAdd`) on the slides of the authors. It computes the carry one bit at a time.
The inputs are `n` Boolean shares of `x` and `n` Boolean shares of `y`. The output is `n` Boolean
shares of `x + y`.

1. `c⁽⁰⁾ = 0`.
2. For `j = 0, …, k - 2`:
   `c⁽ʲ⁺¹⁾ = SecAnd(x⁽ʲ⁾, y⁽ʲ⁾) ⊕ SecAnd(x⁽ʲ⁾, c⁽ʲ⁾) ⊕ SecAnd(y⁽ʲ⁾, c⁽ʲ⁾)`.
3. The result is `x ⊕ y ⊕ c`.

The circuit `Masking.secAdd` is Algorithm 2 (`SecAddGoubin`) on the same slides.

## Main definitions

* `Masking.secAddRipple n k`: the addition for `n` shares on `k`-bit words.

## Main statements

* `Masking.secAddRipple_size`, `Masking.rippleGates_eq`: the circuit has
  `(k - 1) * (9 * n ^ 2 + 2 * n) + 2 * n + 1` gates.
* `Masking.secAddRipple_implements`: functional correctness.
* `Masking.secAddRipple_isNI`: the addition is `(n - 1)`-NI.

## Implementation notes

The basis of this library has words of `k` bits. The slides do not give the gates for the bit
operations. These choices are choices of this project:

* Two shifts move the bit `j` of each share to the position 0 and remove the other bits.
* The word `c` starts with the value zero. In each step, a shift moves the new carry bit to its
  position, and an XOR writes it into `c`.
* `SecAnd` is `Masking.iswMulM` on words. It uses random words. Only the bit 0 of the secret can be
  different from zero.

## References

* J.-S. Coron, J. Großschädl, P. K. Vadnala, *Secure Conversion between Boolean and Arithmetic
  Masking of Any Order*, CHES 2014. The source for this file is the slides of the authors.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

section Program

variable {k inputCount : ℕ}

/-- Move the bit `j` of each share to the position 0 and remove the other bits, for `j < k`. -/
def bitSharesM (j : ℕ) (xs : List WireId) : BuildM (wordSignature k) inputCount (List WireId) := do
  let us ← xs.mapM fun x => Word.shl x (k - 1 - j)
  us.mapM fun u => Word.shr u (k - 1)

/-- The shares of `(a ∧ b) ⊕ (a ∧ c) ⊕ (b ∧ c)`. These are the lines 3 to 6 of the algorithm. -/
def majSharesM (base : ℕ) (as bs cs : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let ps ← iswMulM base as bs
  let qs ← iswMulM base as cs
  let rs ← iswMulM base bs cs
  let ts ← xorSharesM ps qs
  xorSharesM ts rs

/-- One step of the loop. The list `cs` has the carry bit `j` at the position 0. The list `acc` has
the word with the carry bits up to `j`. The result has the two lists for `j + 1`. -/
def rippleStepM (base j : ℕ) (xs ys cs acc : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId × List WireId) := do
  let as ← bitSharesM j xs
  let bs ← bitSharesM j ys
  let cs ← majSharesM base as bs cs
  let ds ← cs.mapM fun c => Word.shl c (j + 1)
  let acc ← xorSharesM acc ds
  pure (cs, acc)

/-- The loop from the index `j` with `m` steps. The result is the word with the carry bits. -/
def rippleM (base : ℕ) (xs ys : List WireId) :
    ℕ → ℕ → List WireId → List WireId → BuildM (wordSignature k) inputCount (List WireId)
  | 0, _, _, acc => pure acc
  | m + 1, j, cs, acc => do
      let p ← rippleStepM base j xs ys cs acc
      rippleM base xs ys m (j + 1) p.1 p.2

/-- The ripple-carry addition of two lists of Boolean shares. The two lists must have the same
length. The wire `z` has the value zero. -/
def secAddRippleM (base : ℕ) (z : WireId) (xs ys : List WireId) :
    BuildM (wordSignature k) inputCount (List WireId) := do
  let cs ← rippleM base xs ys (k - 1) 0 (List.replicate xs.length z) (List.replicate xs.length z)
  let as ← xorSharesM xs ys
  xorSharesM as cs

end Program

/-- The number of random values of the ripple-carry addition. -/
def rippleRand (n k : ℕ) : ℕ := (k - 1) * (3 * (n * (n - 1) / 2))

/-- The gate count of the ripple-carry addition without the constant gate. -/
def rippleGates (n k : ℕ) : ℕ := (k - 1) * (3 * iswGates n + 8 * n) + 2 * n

/-- The program of the ripple-carry addition. -/
def secAddRippleBody (n k : ℕ) :
    BuildM (wordSignature k) (2 * n + rippleRand n k) (List (List WireId)) := do
  let z ← Word.const 0
  let cs ← secAddRippleM (randId 2 n 0) z (shareIds n 0) (shareIds n 1)
  pure [cs]

/-- The ripple-carry addition of two Boolean sharings with `n` shares on `k`-bit words. -/
def secAddRipple (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 2) (Fin 1) n n :=
  MaskedCircuit.build 2 n n 1 (rippleRand n k) (secAddRippleBody n k)

namespace CGV

open Word BCZ Coron

variable {k N base n : ℕ} {z : WireId}

/-! ### Values -/

/-- A linear map on each share is the linear map on the secret. -/
theorem xorSum_linear {f : BitVec k → BitVec k} (hf : IsXorLinear f) (a : Words n k) :
    xorSum (fun i => f (a i)) = f (xorSum a) := by
  induction n with
  | zero => rw [xorSum_zero, xorSum_zero, hf.map_zero]
  | succ n ih => rw [xorSum_succ, xorSum_succ a, ih fun i => a i.succ, hf]

/-- The word with the bit `b` at the position 0. -/
def bitWord (k : ℕ) (b : Bool) : BitVec k := if b then 1 else 0

/-- The bits of `bitWord`. -/
theorem getLsbD_bitWord (b : Bool) (i : ℕ) (hi : i < k) :
    (bitWord k b).getLsbD i = (decide (i = 0) && b) := by
  cases b
  · simp [bitWord]
  · simp only [bitWord, ↓reduceIte, Bool.and_true]
    change (1#k).getLsbD i = _
    rw [BitVec.getLsbD_one]
    have hk : 0 < k := by omega
    simp [hk]

/-- The two shifts give the bit `j`. -/
theorem shift_bit (a : BitVec k) (j : ℕ) (hj : j < k) :
    (a <<< (k - 1 - j)) >>> (k - 1) = bitWord k (a.getLsbD j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, getLsbD_bitWord _ _ hi]
  by_cases h : i = 0
  · subst i
    have h₁ : ¬ k - 1 < k - 1 - j := by omega
    have h₂ : k - 1 - (k - 1 - j) = j := by omega
    simp [hi, h₁, h₂]
  · have h₁ : ¬ k - 1 + i < k := by omega
    simp [h₁, h]

/-- The three products give the next carry bit. -/
theorem maj_bit (a b c : Bool) :
    (bitWord k a &&& bitWord k b) ^^^ (bitWord k a &&& bitWord k c) ^^^
      (bitWord k b &&& bitWord k c) = bitWord k (Bool.atLeastTwo a b c) := by
  cases a <;> cases b <;> cases c <;> simp [bitWord, Bool.atLeastTwo]

/-- The word `A` has the carry bits of `a + b` up to the position `j`. -/
def Carries (a b : BitVec k) (j : ℕ) (A : BitVec k) : Prop :=
  ∀ i, i < k → A.getLsbD i = (decide (i ≤ j) && BitVec.carry i a b false)

/-- At the start there is no carry. -/
theorem carries_zero (a b : BitVec k) : Carries a b 0 0 := by
  intro i _
  cases i with
  | zero => simp [BitVec.carry_zero]
  | succ i => simp

/-- One step writes the next carry bit. -/
theorem Carries.succ {a b A : BitVec k} {j : ℕ} (h : Carries a b j A) :
    Carries a b (j + 1) (A ^^^ bitWord k (BitVec.carry (j + 1) a b false) <<< (j + 1)) := by
  intro i hi
  rw [BitVec.getLsbD_xor, h i hi, BitVec.getLsbD_shiftLeft,
    getLsbD_bitWord _ _ (show i - (j + 1) < k by omega)]
  rcases Nat.lt_trichotomy i (j + 1) with h | h | h
  · have h₁ : i ≤ j := by omega
    have h₂ : i ≤ j + 1 := by omega
    simp [h, h₁, h₂]
  · subst i
    simp [hi]
  · have h₁ : ¬ i ≤ j := by omega
    have h₂ : ¬ i ≤ j + 1 := by omega
    have h₃ : ¬ i - (j + 1) = 0 := by omega
    simp [h₁, h₂, h₃]

/-- The two XOR layers after the loop give the sum. -/
theorem Carries.sum {a b A : BitVec k} (h : Carries a b (k - 1) A) : a ^^^ b ^^^ A = a + b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h₁ : i ≤ k - 1 := by omega
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor, h i hi]
  simp [h₁]

/-! ### Parts with values and simulators -/

/-- The wires in a set are known. -/
def Fixed (base : ℕ) (s : Word.State k N) (K : Finset WireId) : Prop := Known base s K.toList

/-- Selected known shares. -/
theorem Known.fix {s : Word.State k N} {xs : List WireId} (h : Known base s xs)
    (hl : xs.length = n) (S : Finset (Fin n)) : Fixed base s (pick xs S) :=
  fun j hj => h j (pick_mem hl (Finset.mem_toList.mp hj))

/-- Two sets of known wires. -/
theorem Fixed.union {s : Word.State k N} {K L : Finset WireId} (hK : Fixed base s K)
    (hL : Fixed base s L) : Fixed base s (K ∪ L) := by
  intro j hj
  rcases Finset.mem_union.mp (Finset.mem_toList.mp hj) with h | h
  · exact hK j (Finset.mem_toList.mpr h)
  · exact hL j (Finset.mem_toList.mpr h)

/-- Two parts one after the other. The second part can also use the old wires in `K`. -/
theorem Transfer.next {s u t : Word.State k N} {r₁ r₂ : ℕ} {A B C D K : Finset WireId}
    (h₁ : Transfer base s u r₁ A B) (h₂ : Transfer base u t r₂ C D) (hK : Fixed base s K)
    (hC : C ⊆ B ∪ K) : Transfer base s t (r₁ + r₂) (A ∪ K) (B ∪ D) :=
  ((h₁.frame K hK fun _ hj => Finset.mem_toList.mpr hj).seq h₂ hC).mono Finset.Subset.rfl (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)

/-- A shift to the right is one gate with one input. -/
theorem unary_shr (j : ℕ) :
    Unary (k := k) (N := N) (fun a => Word.shr a j) (fun v => v >>> j) := fun u _ ha =>
  run_emitL u (.shr j) [_] rfl (by simpa [Valid] using ha)

/-- A share-wise linear gate: values and simulator. -/
theorem part_unary {f : WireId → BuildM (wordSignature k) N WireId} {g : BitVec k → BitVec k}
    (hf : Unary f g) (hg : IsXorLinear g) (s : Word.State k N) (xs : List WireId)
    (hx : Known base s xs) (lx : xs.length = n) (hr : base + s.nextRand ≤ N) :
    ∃ zs t, xs.mapM f s = (zs, t) ∧ Step s t n 0 0 ∧ Known base t zs ∧ zs.length = n ∧
      (∀ x, total t zs x = g (total s xs x)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ L : Finset (Fin n), L.card ≤ P.card ∧
          Transfer base s t 0 (pick xs (O ∪ L)) (P ∪ pick zs O) := by
  obtain ⟨zs, t, et, ht, kz, lz, sim⟩ := sim_unary hf s xs hx lx hr
  obtain ⟨zs', t', et', _, _, _, vz, _⟩ := run_unary hf s xs hx.valid lx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et.symm.trans et')
  refine ⟨zs, t, et, ht, kz, lz, fun x => ?_, sim⟩
  rw [total_read t zs lz, funext (vz x), total_read s xs lx]
  exact xorSum_linear hg _

/-- The share-wise XOR: values and simulator. -/
theorem part_xor (s : Word.State k N) (xs ys : List WireId) (hx : Known base s xs)
    (hy : Known base s ys) (lx : xs.length = n) (ly : ys.length = n)
    (hr : base + s.nextRand ≤ N) :
    ∃ zs t, xorSharesM xs ys s = (zs, t) ∧ Step s t n 0 0 ∧ Known base t zs ∧ zs.length = n ∧
      (∀ x, total t zs x = total s xs x ^^^ total s ys x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ L : Finset (Fin n), L.card ≤ P.card ∧
          Transfer base s t 0 (pick xs (O ∪ L) ∪ pick ys (O ∪ L)) (P ∪ pick zs O) := by
  obtain ⟨zs, t, et, ht, kz, lz, sim⟩ := sim_xorShares s xs ys hx hy lx ly hr
  obtain ⟨zs', t', et', _, _, _, vz, _⟩ := run_xorShares s xs ys hx.valid hy.valid lx ly
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et.symm.trans et')
  refine ⟨zs, t, et, ht, kz, lz, fun x => ?_, sim⟩
  rw [total_read t zs lz, funext (vz x), total_read s xs lx, total_read s ys ly]
  exact xorSum_xor _ _

/-- The ISW multiplication: values and simulator. -/
theorem part_isw (s : Word.State k N) (as bs : List WireId) (ha : Known base s as)
    (hb : Known base s bs) (la : as.length = n) (lb : bs.length = n)
    (hr : base + s.nextRand + n * (n - 1) / 2 ≤ N) :
    ∃ ys t, iswMulM base as bs s = (ys, t) ∧
      Step s t (iswGates n) (n * (n - 1) / 2) (n * n) ∧ Known base t ys ∧ ys.length = n ∧
      (∀ x, total t ys x = total s as x &&& total s bs x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ S T : Finset (Fin n), S.card ≤ P.card ∧ T.card ≤ P.card ∧
          Transfer base s t (n * (n - 1) / 2) (pick as S ∪ pick bs T) (P ∪ pick ys O) := by
  obtain ⟨ys, t, et, ht, ky, ly, sim⟩ := sim_isw s as bs ha hb la lb hr
  obtain ⟨ys', t', et', _, _, _, vy, _⟩ := run_isw (base := base) s ha.valid hb.valid la lb hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (et.symm.trans et')
  exact ⟨ys, t, et, ht, ky, ly, fun x => total_isw la lb ly (vy x), sim⟩

/-- The bit `j` of each share: values and simulator. -/
theorem part_bit (j : ℕ) (hj : j < k) (s : Word.State k N) (xs : List WireId)
    (hx : Known base s xs) (lx : xs.length = n) (hr : base + s.nextRand ≤ N) :
    ∃ zs t, bitSharesM j xs s = (zs, t) ∧ Step s t (2 * n) 0 0 ∧ Known base t zs ∧
      zs.length = n ∧ (∀ x, total t zs x = bitWord k ((total s xs x).getLsbD j)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        ∃ L : Finset (Fin n), L.card ≤ P.card ∧
          Transfer base s t 0 (pick xs (O ∪ L)) (P ∪ pick zs O) := by
  obtain ⟨us, u, eu, hu, ku, lu, vu, su⟩ := part_unary (base := base) (unary_shl (k - 1 - j))
    (isXorLinear_shiftLeft _) s xs hx lx hr
  obtain ⟨zs, t, et, ht, kz, lz, vz, st⟩ := part_unary (base := base) (unary_shr (k - 1))
    (isXorLinear_ushiftRight _) u us ku lu (by rw [hu.rand]; exact hr)
  refine ⟨zs, t, (bind_run eu).trans et, (hu.trans ht).cast (by omega) rfl rfl, kz, lz,
    fun x => ?_, fun P O hP => ?_⟩
  · rw [vz, vu]
    exact shift_bit _ j hj
  obtain ⟨P₁, P₂, c₁, h₁, h₂, m₁⟩ := split_region s u t P hP
  obtain ⟨L₂, cL₂, t₂⟩ := st P₂ O h₂
  obtain ⟨L₁, cL₁, t₁⟩ := su P₁ (O ∪ L₂) h₁
  refine ⟨L₂ ∪ L₁, (Finset.card_union_le _ _).trans (by omega),
    (t₁.seq t₂ Finset.subset_union_right).mono (by rw [Finset.union_assoc]) fun j hj => ?_⟩
  simp only [Finset.mem_union] at hj ⊢
  grind

/-- The lines 3 to 6 of the algorithm: values and simulator. The simulator needs shares only for the
probes. It needs no shares for the outputs in `O`. -/
theorem part_maj (s : Word.State k N) (as bs cs : List WireId) (ha : Known base s as)
    (hb : Known base s bs) (hc : Known base s cs) (la : as.length = n) (lb : bs.length = n)
    (lc : cs.length = n) (hr : base + s.nextRand + 3 * (n * (n - 1) / 2) ≤ N) :
    ∃ zs t, majSharesM base as bs cs s = (zs, t) ∧
      Step s t (3 * iswGates n + 2 * n) (3 * (n * (n - 1) / 2)) (3 * (n * n)) ∧
      Known base t zs ∧ zs.length = n ∧
      (∀ x, total t zs x = (total s as x &&& total s bs x) ^^^ (total s as x &&& total s cs x) ^^^
        (total s bs x &&& total s cs x)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ S T U : Finset (Fin n), S.card ≤ P.card ∧ T.card ≤ P.card ∧
          U.card ≤ P.card ∧ Transfer base s t (3 * (n * (n - 1) / 2))
            (pick as S ∪ pick bs T ∪ pick cs U) (P ∪ pick zs O) := by
  obtain ⟨ps, p, ep, hp, kp, lp, vp, sp⟩ := part_isw s as bs ha hb la lb (by omega)
  obtain ⟨qs, q, eq, hq, kq, lq, vq, sq⟩ := part_isw p as cs (ha.keep hp) (hc.keep hp) la lc
    (by rw [hp.rand]; omega)
  have hpq := hp.trans hq
  obtain ⟨rs, r, er, hr', kr, lr, vr, sr⟩ := part_isw q bs cs (hb.keep hpq) (hc.keep hpq) lb lc
    (by rw [hpq.rand]; omega)
  have hqr := hq.trans hr'
  have hpr := hpq.trans hr'
  obtain ⟨ts, v, ev, hv, kt, lt, vt, sv⟩ := part_xor r ps qs (kp.keep hqr) (kq.keep hr') lp lq
    (by rw [hpr.rand]; omega)
  have hpv := hpr.trans hv
  obtain ⟨zs, t, et, ht, kz, lz, vz, st⟩ := part_xor v ts rs kt (kr.keep hv) lt lr
    (by rw [hpv.rand]; omega)
  refine ⟨zs, t, (bind_run ep).trans ((bind_run eq).trans ((bind_run er).trans
    ((bind_run ev).trans et))), (hpv.trans ht).cast (by omega) (by omega) (by omega), kz, lz,
    fun x => ?_, fun P O hP hcard => ?_⟩
  · rw [vz, vt, total_keep hv kr.valid, vr, total_keep hqr kp.valid, vp, total_keep hr' kq.valid,
      vq, total_keep hp ha.valid, total_keep hp hc.valid, total_keep hpq hb.valid,
      total_keep hpq hc.valid]
  obtain ⟨P₁, R₁, c₁, h₁, hR₁, m₁⟩ := split_region s p t P hP
  obtain ⟨P₂, R₂, c₂, h₂, hR₂, m₂⟩ := split_region p q t R₁ hR₁
  obtain ⟨P₃, R₃, c₃, h₃, hR₃, m₃⟩ := split_region q r t R₂ hR₂
  obtain ⟨P₄, P₅, c₄, h₄, h₅, m₄⟩ := split_region r v t R₃ hR₃
  obtain ⟨L₅, cL₅, t₅⟩ := st P₅ O h₅
  have cV := Finset.card_union_le O L₅
  obtain ⟨L₄, cL₄, t₄⟩ := sv P₄ (O ∪ L₅) h₄
  have cW := Finset.card_union_le (O ∪ L₅) L₄
  obtain ⟨S₃, T₃, cS₃, cT₃, t₃⟩ := sr P₃ (O ∪ L₅) h₃ (by omega)
  obtain ⟨S₂, T₂, cS₂, cT₂, t₂⟩ := sq P₂ (O ∪ L₅ ∪ L₄) h₂ (by omega)
  obtain ⟨S₁, T₁, cS₁, cT₁, t₁⟩ := sp P₁ (O ∪ L₅ ∪ L₄) h₁ (by omega)
  have g₄ := t₄.next t₅ (kr.fix lr (O ∪ L₅)) (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have g₃ := t₃.next g₄ (((kp.keep hq).fix lp (O ∪ L₅ ∪ L₄)).union (kq.fix lq (O ∪ L₅ ∪ L₄))) (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have g₂ := t₂.next g₃ (((kp.fix lp (O ∪ L₅ ∪ L₄)).union ((hb.keep hp).fix lb S₃)).union
    ((hc.keep hp).fix lc T₃)) (by
      intro j hj
      simp only [Finset.mem_union] at hj ⊢
      grind)
  have g₁ := t₁.next g₂ (((ha.fix la S₂).union (hc.fix lc T₂)).union
    ((hb.fix lb S₃).union (hc.fix lc T₃))) (by
      intro j hj
      simp only [Finset.mem_union] at hj ⊢
      grind)
  refine ⟨S₁ ∪ S₂, T₁ ∪ S₃, T₂ ∪ T₃, (Finset.card_union_le _ _).trans (by omega),
    (Finset.card_union_le _ _).trans (by omega), (Finset.card_union_le _ _).trans (by omega),
    (g₁.mono ?_ ?_).cast (by omega)⟩
  · intro j hj
    rw [pick_union as, pick_union bs, pick_union cs]
    simp only [Finset.mem_union] at hj ⊢
    grind
  · intro j hj
    have := m₁ j
    have := m₂ j
    have := m₃ j
    have := m₄ j
    simp only [Finset.mem_union] at hj ⊢
    grind

/-! ### The loop -/

/-- One step of the loop: values and simulator. The set `U` has the shares of the new carry bit that
the next steps need. The set `W` has the shares of the new carry word that the next steps need. -/
theorem part_step (j : ℕ) (hj : j + 1 < k) (s : Word.State k N) (xs ys cs acc : List WireId)
    (hx : Known base s xs) (hy : Known base s ys) (hc : Known base s cs) (ha : Known base s acc)
    (lx : xs.length = n) (ly : ys.length = n) (lc : cs.length = n) (la : acc.length = n)
    (hr : base + s.nextRand + 3 * (n * (n - 1) / 2) ≤ N) :
    ∃ cs' acc' t, rippleStepM base j xs ys cs acc s = ((cs', acc'), t) ∧
      Step s t (3 * iswGates n + 8 * n) (3 * (n * (n - 1) / 2)) (3 * (n * n)) ∧
      Known base t cs' ∧ Known base t acc' ∧ cs'.length = n ∧ acc'.length = n ∧
      (∀ x, total s cs x = bitWord k (BitVec.carry j (total s xs x) (total s ys x) false) →
        total t cs' x = bitWord k (BitVec.carry (j + 1) (total s xs x) (total s ys x) false) ∧
        total t acc' x = total s acc x ^^^ total t cs' x <<< (j + 1)) ∧
      ∀ (P : Finset WireId) (U W : Finset (Fin n)), (∀ i ∈ P, Region base s t i) →
        P.card + (U ∪ W).card < n → ∃ X Y U' W' : Finset (Fin n), X.card ≤ P.card ∧
          Y.card ≤ P.card ∧ (U' ∪ W').card ≤ P.card + (U ∪ W).card ∧
          Transfer base s t (3 * (n * (n - 1) / 2))
            (pick xs X ∪ pick ys Y ∪ pick cs U' ∪ pick acc W')
            (P ∪ pick cs' U ∪ pick acc' W) := by
  obtain ⟨as, p, ep, hp, kp, lp, vp, sp⟩ := part_bit (base := base) j (by omega) s xs hx lx
    (by omega)
  obtain ⟨bs, q, eq, hq, kq, lq, vq, sq⟩ := part_bit (base := base) j (by omega) p ys
    (hy.keep hp) ly (by rw [hp.rand]; omega)
  have hpq := hp.trans hq
  obtain ⟨cs', r, er, hr', kr, lr, vr, sr⟩ := part_maj q as bs cs (kp.keep hq) kq (hc.keep hpq) lp
    lq lc (by rw [hpq.rand]; omega)
  have hpr := hpq.trans hr'
  obtain ⟨ds, v, ev, hv, kv, lv, vv, sv⟩ := part_unary (base := base) (unary_shl (j + 1))
    (isXorLinear_shiftLeft _) r cs' kr lr (by rw [hpr.rand]; omega)
  have hpv := hpr.trans hv
  obtain ⟨acc', t, et, ht, kt, lt, vt, st⟩ := part_xor v acc ds (ha.keep hpv) kv la lv
    (by rw [hpv.rand]; omega)
  refine ⟨cs', acc', t, (bind_run ep).trans ((bind_run eq).trans ((bind_run er).trans
    ((bind_run ev).trans (bind_run et)))), (hpv.trans ht).cast (by omega) (by omega) (by omega),
    kr.keep (hv.trans ht), kt, lr, lt, fun x h => ⟨?_, ?_⟩, fun P U W hP hcard => ?_⟩
  · rw [total_keep (hv.trans ht) kr.valid, vr, total_keep hq kp.valid, vp, vq,
      total_keep hpq hc.valid, total_keep hp hy.valid, h, BitVec.carry_succ]
    exact maj_bit _ _ _
  · rw [vt, vv, total_keep hpv ha.valid, total_keep (hv.trans ht) kr.valid]
  obtain ⟨P₁, R₁, c₁, h₁, hR₁, m₁⟩ := split_region s p t P hP
  obtain ⟨P₂, R₂, c₂, h₂, hR₂, m₂⟩ := split_region p q t R₁ hR₁
  obtain ⟨P₃, R₃, c₃, h₃, hR₃, m₃⟩ := split_region q r t R₂ hR₂
  obtain ⟨P₄, P₅, c₄, h₄, h₅, m₄⟩ := split_region r v t R₃ hR₃
  obtain ⟨L₅, cL₅, t₅⟩ := st P₅ W h₅
  obtain ⟨L₄, cL₄, t₄⟩ := sv P₄ (W ∪ L₅) h₄
  have cW : W.card ≤ (U ∪ W).card := Finset.card_le_card Finset.subset_union_right
  have cV : (U ∪ (W ∪ L₅ ∪ L₄)).card ≤ (U ∪ W).card + L₅.card + L₄.card := by
    rw [← Finset.union_assoc, ← Finset.union_assoc]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  obtain ⟨S, T, U', cS, cT, cU', t₃⟩ := sr P₃ (U ∪ (W ∪ L₅ ∪ L₄)) h₃ (by omega)
  obtain ⟨L₂, cL₂, t₂⟩ := sq P₂ T h₂
  obtain ⟨L₁, cL₁, t₁⟩ := sp P₁ S h₁
  have g₄ := t₄.next t₅ ((ha.keep hpr).fix la (W ∪ L₅)) (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have g₃ := t₃.next g₄ ((ha.keep hpq).fix la (W ∪ L₅)) (by
    intro j hj
    rw [pick_union cs' U]
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have g₂ := t₂.next g₃ (((kp.fix lp S).union ((hc.keep hp).fix lc U')).union
    ((ha.keep hp).fix la (W ∪ L₅))) (by
      intro j hj
      simp only [Finset.mem_union] at hj ⊢
      grind)
  have g₁ := t₁.next g₂ (((hy.fix ly (T ∪ L₂)).union (hc.fix lc U')).union (ha.fix la (W ∪ L₅))) (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have cR : (U' ∪ (W ∪ L₅)).card ≤ U'.card + (W.card + L₅.card) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  refine ⟨S ∪ L₁, T ∪ L₂, U', W ∪ L₅, (Finset.card_union_le _ _).trans (by omega),
    (Finset.card_union_le _ _).trans (by omega), cR.trans (by omega),
    (g₁.mono ?_ ?_).cast (by omega)⟩
  · intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind
  · intro j hj
    have := m₁ j
    have := m₂ j
    have := m₃ j
    have := m₄ j
    rw [pick_union cs' U]
    simp only [Finset.mem_union] at hj ⊢
    grind

/-- The loop: values and simulator. -/
theorem part_ripple (m j : ℕ) (hj : j + m < k ∨ m = 0) (s : Word.State k N)
    (xs ys cs acc : List WireId) (hx : Known base s xs) (hy : Known base s ys)
    (hc : Known base s cs) (ha : Known base s acc) (lx : xs.length = n) (ly : ys.length = n)
    (lc : cs.length = n) (la : acc.length = n)
    (hr : base + s.nextRand + m * (3 * (n * (n - 1) / 2)) ≤ N) :
    ∃ zs t, rippleM base xs ys m j cs acc s = (zs, t) ∧
      Step s t (m * (3 * iswGates n + 8 * n)) (m * (3 * (n * (n - 1) / 2))) (m * (3 * (n * n))) ∧
      Known base t zs ∧ zs.length = n ∧
      (∀ x, total s cs x = bitWord k (BitVec.carry j (total s xs x) (total s ys x) false) →
        Carries (total s xs x) (total s ys x) j (total s acc x) →
          Carries (total s xs x) (total s ys x) (j + m) (total t zs x)) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ i ∈ P, Region base s t i) →
        P.card + O.card < n → ∃ X Y U W : Finset (Fin n), X.card ≤ P.card ∧ Y.card ≤ P.card ∧
          (U ∪ W).card ≤ P.card + O.card ∧ Transfer base s t (m * (3 * (n * (n - 1) / 2)))
            (pick xs X ∪ pick ys Y ∪ pick cs U ∪ pick acc W) (P ∪ pick zs O) := by
  induction m generalizing j s cs acc with
  | zero =>
    refine ⟨acc, s, rfl, by simpa using Step.refl s, ha, la, fun x _ h => h, fun P O hP _ => ?_⟩
    refine ⟨∅, ∅, ∅, O, by simp, by simp, by simp, ?_⟩
    rw [region_empty hP]
    have h : Transfer base s s 0 (pick acc O) (pick acc O) :=
      Transfer.refl ha (by omega) fun j hj => pick_mem la hj
    exact (h.mono (by simp [pick]) (by simp)).cast (Nat.zero_mul _).symm
  | succ m ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨cs', acc', u, eu, hu, kc, ka, lc', la', vu, su⟩ := part_step j (by omega) s xs ys cs acc
      hx hy hc ha lx ly lc la (by omega)
    obtain ⟨zs, t, et, ht, kz, lz, vt, st⟩ := ih (j + 1) (by omega) u cs' acc' (hx.keep hu)
      (hy.keep hu) kc ka lc' la' (by rw [hu.rand]; omega)
    refine ⟨zs, t, (bind_run eu).trans et, (hu.trans ht).cast (by rw [Nat.succ_mul m]; omega)
      (by rw [Nat.succ_mul m]; omega) (by rw [Nat.succ_mul m]; omega), kz, lz, fun x h₁ h₂ => ?_,
      fun P O hP hcard => ?_⟩
    · obtain ⟨e₁, e₂⟩ := vu x h₁
      have h := vt x
      rw [total_keep hu hx.valid, total_keep hu hy.valid] at h
      rw [show j + (m + 1) = j + 1 + m by omega]
      refine h e₁ ?_
      rw [e₂, e₁]
      exact h₂.succ
    obtain ⟨P₁, P₂, c₁, h₁, h₂, m₁⟩ := split_region s u t P hP
    obtain ⟨X₂, Y₂, U₂, W₂, cX₂, cY₂, cU₂, t₂⟩ := st P₂ O h₂ (by omega)
    obtain ⟨X₁, Y₁, U₁, W₁, cX₁, cY₁, cU₁, t₁⟩ := su P₁ U₂ W₂ h₁ (by omega)
    have g := t₁.next t₂ ((hx.fix lx X₂).union (hy.fix ly Y₂)) (by
      intro j hj
      simp only [Finset.mem_union] at hj ⊢
      grind)
    refine ⟨X₁ ∪ X₂, Y₁ ∪ Y₂, U₁, W₁, (Finset.card_union_le _ _).trans (by omega),
      (Finset.card_union_le _ _).trans (by omega), by omega,
      (g.mono ?_ ?_).cast (by rw [Nat.succ_mul m]; omega)⟩
    · intro j hj
      rw [pick_union xs, pick_union ys]
      simp only [Finset.mem_union] at hj ⊢
      grind
    · intro j hj
      have := m₁ j
      simp only [Finset.mem_union] at hj ⊢
      grind

/-! ### The addition -/

/-- The ripple-carry addition: values and simulator. -/
theorem part_addRipple (s : Word.State k N) (xs ys : List WireId) (hz : z < N + s.size)
    (vz : ∀ x, valAt s x z = 0) (hx : Known base s xs) (hy : Known base s ys)
    (lx : xs.length = n) (ly : ys.length = n) (hr : base + s.nextRand + rippleRand n k ≤ N) :
    ∃ zs t, secAddRippleM base z xs ys s = (zs, t) ∧
      Step s t (rippleGates n k) (rippleRand n k) ((k - 1) * (3 * (n * n))) ∧ Known base t zs ∧
      zs.length = n ∧ (∀ x, total t zs x = total s xs x + total s ys x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region base s t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n), X.card ≤ P.card + O.card ∧
          Y.card ≤ P.card + O.card ∧
          Transfer base s t (rippleRand n k) (pick xs X ∪ pick ys Y) (P ∪ pick zs O) := by
  unfold rippleRand at hr
  have zero : ∀ j ∈ List.replicate xs.length z, j < N + s.size ∧ ∀ x, valAt s x j = 0 := by
    intro j hj
    rw [List.eq_of_mem_replicate hj]
    exact ⟨hz, vz⟩
  have l₀ : (List.replicate xs.length z).length = n := by simpa using lx
  have k₀ : Known base s (List.replicate xs.length z) := known_const zero
  obtain ⟨cs, u, eu, hu, ku, lu, vu, su⟩ := part_ripple (k - 1) 0 (by omega) s xs ys _ _ hx hy k₀ k₀
    lx ly l₀ l₀ hr
  obtain ⟨as, v, ev, hv, kv, lv, vv, sv⟩ := part_xor (base := base) u xs ys (hx.keep hu)
    (hy.keep hu) lx ly (by rw [hu.rand]; omega)
  have huv := hu.trans hv
  obtain ⟨zs, t, et, ht, kt, lt, vt, st⟩ := part_xor (base := base) v as cs kv (ku.keep hv) lv lu
    (by rw [huv.rand]; omega)
  refine ⟨zs, t, (bind_run eu).trans ((bind_run ev).trans et), (huv.trans ht).cast ?_ ?_ ?_, kt, lt,
    fun x => ?_, fun P O hP hcard => ?_⟩
  · unfold rippleGates
    omega
  · unfold rippleRand
    omega
  · omega
  · have t₀ : total s (List.replicate xs.length z) x = 0 := total_replicate x (vz x) _
    have h := vu x (by rw [t₀, BitVec.carry_zero]; rfl) (by rw [t₀]; exact carries_zero _ _)
    rw [Nat.zero_add] at h
    rw [vt, vv, total_keep hu hx.valid, total_keep hu hy.valid, total_keep hv ku.valid]
    exact h.sum
  obtain ⟨P₁, R₁, c₁, h₁, hR₁, m₁⟩ := split_region s u t P hP
  obtain ⟨P₂, P₃, c₂, h₂, h₃, m₂⟩ := split_region u v t R₁ hR₁
  obtain ⟨L₃, cL₃, t₃⟩ := st P₃ O h₃
  have cV := Finset.card_union_le O L₃
  obtain ⟨L₂, cL₂, t₂⟩ := sv P₂ (O ∪ L₃) h₂
  have cW := Finset.card_union_le (O ∪ L₃) L₂
  obtain ⟨X, Y, U, W, cX, cY, _, t₁⟩ := su P₁ (O ∪ L₃) h₁ (by omega)
  have t₁' : Transfer base s u _ (pick xs X ∪ pick ys Y) _ := t₁.remove (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    rcases hj with (h | h) | h
    · exact Or.inl h
    · exact Or.inr ⟨0, (zero j (pick_mem l₀ h)).2⟩
    · exact Or.inr ⟨0, (zero j (pick_mem l₀ h)).2⟩)
  have g₂ := t₂.next t₃ (ku.fix lu (O ∪ L₃)) (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  have g₁ := t₁'.next g₂ ((hx.fix lx (O ∪ L₃ ∪ L₂)).union (hy.fix ly (O ∪ L₃ ∪ L₂))) (by
    intro j hj
    simp only [Finset.mem_union] at hj ⊢
    grind)
  refine ⟨X ∪ (O ∪ L₃ ∪ L₂), Y ∪ (O ∪ L₃ ∪ L₂), (Finset.card_union_le _ _).trans (by omega),
    (Finset.card_union_le _ _).trans (by omega), (g₁.mono ?_ ?_).cast ?_⟩
  · intro j hj
    rw [pick_union xs X, pick_union ys Y]
    simp only [Finset.mem_union] at hj ⊢
    grind
  · intro j hj
    have := m₁ j
    have := m₂ j
    simp only [Finset.mem_union] at hj ⊢
    grind
  · unfold rippleRand
    omega

/-- The run of the program `secAddRippleBody` with its simulator. -/
private theorem top_ripple (n k : ℕ) :
    ∃ (u t : Word.State k (2 * n + rippleRand n k)) (ds : List WireId),
      u.size = 1 ∧ u.nextRand = 0 ∧ (∀ x, valAt u x (2 * n + rippleRand n k) = 0) ∧
      (secAddRippleBody n k).run' = ([ds], t) ∧
      Step (BuildState.empty _ _) t (rippleGates n k + 1) (rippleRand n k)
        ((k - 1) * (3 * (n * n))) ∧
      Step u t (rippleGates n k) (rippleRand n k) ((k - 1) * (3 * (n * n))) ∧
      Valid t ds ∧ ds.length = n ∧
      (∀ x, total t ds x = total u (shareIds n 0) x + total u (shareIds n 1) x) ∧
      ∀ (P : Finset WireId) (O : Finset (Fin n)), (∀ j ∈ P, Region (randId 2 n 0) u t j) →
        P.card + O.card < n → ∃ X Y : Finset (Fin n), X.card ≤ P.card + O.card ∧
          Y.card ≤ P.card + O.card ∧ Transfer (randId 2 n 0) u t (rippleRand n k)
            (pick (shareIds n 0) X ∪ pick (shareIds n 1) Y) (P ∪ pick ds O) := by
  let s := BuildState.empty (wordSignature k) (2 * n + rippleRand n k)
  obtain ⟨u, eu, hu, vu⟩ := run_const s 0
  have ur : u.nextRand = 0 := hu.rand
  have hl (i : ℕ) : (shareIds n i).length = n := by simp [shareIds]
  have hr : randId 2 n 0 + u.nextRand + rippleRand n k ≤ 2 * n + rippleRand n k := by
    rw [ur]
    exact le_rfl
  obtain ⟨ds, t, et, ht, kd, ld, vt, sim⟩ := part_addRipple u (shareIds n 0) (shareIds n 1) hu.last
    vu (known_shares u 0 (by decide)) (known_shares u 1 (by decide)) (hl 0) (hl 1) hr
  exact ⟨u, t, ds, hu.size, ur, vu, (bind_run eu).trans (bind_run et),
    (hu.trans ht).cast (Nat.add_comm _ _) (Nat.zero_add _) (Nat.zero_add _), ht, kd.valid, ld,
    vt, sim⟩

end CGV

/-! ### The circuit -/

/-- A formula for the gate count of the ripple-carry addition. -/
theorem rippleGates_eq (n k : ℕ) :
    rippleGates n k = (k - 1) * (9 * n ^ 2 + 2 * n) + 2 * n := by
  have h := iswGates_add n
  rw [rippleGates, show 3 * iswGates n + 8 * n = 9 * n ^ 2 + 2 * n by omega]

/-- The program of the ripple-carry addition gives a well-formed circuit description. -/
theorem secAddRipple_buildOk (n k : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (rippleRand n k) (secAddRippleBody n k) = true := by
  obtain ⟨_, t, ds, _, _, _, et, ht, _, hd, ld, _⟩ := CGV.top_ripple n k
  exact Word.buildOk_single et ht.ok (by simpa [BuildState.empty] using ht.rand) hd ld

/-- The gate count of the ripple-carry addition. One gate is the constant zero. -/
theorem secAddRipple_size (n k : ℕ) : (secAddRipple n k).size = rippleGates n k + 1 := by
  obtain ⟨_, t, ds, _, _, _, et, ht, _⟩ := CGV.top_ripple n k
  simp [secAddRipple, MaskedCircuit.build, et, ht.size, BuildState.empty]

/-- The number of random values of the ripple-carry addition. -/
theorem secAddRipple_randCount (n k : ℕ) : (secAddRipple n k).randCount = rippleRand n k := rfl

/-- The number of gates of the ripple-carry addition that are not XOR-affine. -/
theorem secAddRipple_xorNonlinearCount (n k : ℕ) :
    (secAddRipple n k).xorNonlinearCount = (k - 1) * (3 * n ^ 2) := by
  obtain ⟨_, t, ds, _, _, _, et, ht, _⟩ := CGV.top_ripple n k
  have h := congrArg (fun s : Word.State k (2 * n + rippleRand n k) =>
    countOps s.program (fun op => !op.IsXorAffine)) (congrArg Prod.snd et)
  rw [pow_two]
  exact h.trans (ht.cost.trans (Nat.zero_add _))

/-- Functional correctness: the ripple-carry addition adds the secrets modulo `2 ^ k`. -/
theorem secAddRipple_implements (n k : ℕ) :
    Implements ((secAddRipple n k).toGadget (wordInterp k)) (xorEncoding n k) (xorEncoding n k)
      (fun s _ => s 0 + s 1) := by
  obtain ⟨u, t, ds, _, _, _, et, _, _, _, ld, vt, _⟩ := CGV.top_ripple n k
  intro x ρ i
  have h := Word.output_list et ld x ρ i
  refine (congrArg (List.foldr (· ^^^ ·) 0) h).trans ((vt _).trans ?_)
  exact congrArg₂ (· + ·) (CGV.total_shares u x ρ 0) (CGV.total_shares u x ρ 1)

/-- The ripple-carry addition is `(n - 1)`-NI for each number of shares and each word size. -/
theorem secAddRipple_isNI (n k : ℕ) :
    IsNI ((secAddRipple n k).toGadget (wordInterp k)) (n - 1) := by
  by_cases hn : n = 0
  · rw [show n - 1 = 0 by omega]
    exact isNI_zero _
  obtain ⟨u, t, ds, us, ur, vu, et, _, ht, _, ld, _, sim⟩ := CGV.top_ripple n k
  refine CGV.isNI_of_transfer (Nat.pos_of_ne_zero hn) _ u t ds et ld us ur vu ht fun P hP hc => ?_
  obtain ⟨X, Y, cX, cY, h⟩ := sim P ∅ hP (by rw [Finset.card_empty]; omega)
  exact ⟨X, Y, cX, cY, h.mono Finset.Subset.rfl Finset.subset_union_left⟩

/-- The ripple-carry addition with `n + 1` shares is secure for `n` probes. -/
theorem secAddRipple_isProbingSecure (n k : ℕ) :
    IsProbingSecure ((secAddRipple (n + 1) k).toGadget (wordInterp k))
      (xorEncoding (n + 1) k) n :=
  (secAddRipple_isNI (n + 1) k).isProbingSecure (xorEncoding_isPrivate n k)

end Masking
