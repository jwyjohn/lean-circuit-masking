/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.Refresh4.Criterion
import Masking.Foundations.XorAffine
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases

/-!
# A multiplication on words, and a criterion for four shares

## The multiplication

Let `k ≥ 3`. A `k`-bit word is a polynomial over `GF(2)` with a degree less than `k`.
`Masking.mulX` is the multiplication by `X` modulo `X ^ k + X ^ a + 1`.
Here `a = 2` for `k ≡ 2` modulo 3, and `a = 1` for each other `k`.
The operation needs two shifts to the left, one shift to the right, and two XOR gates.

For `k = 1` and `k = 2` the definition of `Masking.mulX` gives an XOR-linear map also, but this map is
not the multiplication by `X` modulo a polynomial of degree `k`. The exponent `a` is then not less
than `k`.

The modulus is not irreducible for each `k`. The proofs need only three facts for `k ≥ 3`: only
the word zero has the product zero with `X`, with `X + 1`, and with `X ^ 2 + X + 1`.

`Masking.polyX p` applies the polynomial with the list `p` of coefficients to the map `mulX`. For
`k ≥ 3` it is the multiplication by this polynomial modulo `X ^ k + X ^ a + 1`.
The list `Masking.unitPolys` has 14 polynomials that are products of the three factors.

## The criterion

`Masking.masksIndependent_four` is a sufficient criterion for `Masking.MasksIndependent` with four
shares and `N = 3`. It is not a necessary condition. Each word `l` that does not use the shares must be
of one of two types:

* `Masking.IsVertexWord`: for some `i`, the equation `t i δ = 0` implies `l δ = 0`;
* `Masking.IsGenericWord`: some map `D` with `D v = 0 → v = 0` gives `D (l δ) = ∑ i, A i (t i δ)`. The
  maps `A i` are XOR-linear, and `A p ⊕ A q` is surjective for `p ≠ q`.
-/

@[expose] public section

namespace Masking

variable {k m : ℕ}

/-! ### The multiplication by `X` -/

/-- The exponent `a` of the modulus `X ^ k + X ^ a + 1`. -/
def mulExp (k : ℕ) : ℕ := if k % 3 = 2 then 2 else 1

/-- For `k ≥ 3`: the multiplication by `X` modulo `X ^ k + X ^ a + 1`. For `k < 3` this is an XOR-linear
map without this meaning. For example, `mulX 1 = 2` for `k = 2`. -/
def mulX (w : BitVec k) : BitVec k :=
  ((w <<< 1) ^^^ (w >>> (k - 1))) ^^^ ((w >>> (k - 1)) <<< mulExp k)

theorem mulX_xor (v w : BitVec k) : mulX (v ^^^ w) = mulX v ^^^ mulX w := by
  simp only [mulX, BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib]
  ac_rfl

theorem mulX_zero : mulX (0 : BitVec k) = 0 :=
  IsXorLinear.map_zero mulX_xor

private theorem iter_xor (i : ℕ) (v w : BitVec k) :
    mulX^[i] (v ^^^ w) = mulX^[i] v ^^^ mulX^[i] w := by
  induction i generalizing v w with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, mulX_xor, ih]; rfl

private theorem iter_zero (i : ℕ) : mulX^[i] (0 : BitVec k) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, mulX_zero, ih]

private theorem getLsbD_mulX (w : BitVec k) (j : ℕ) (hj : j < k) :
    (mulX w).getLsbD j = ((decide (1 ≤ j) && w.getLsbD (j - 1)) ^^
      (decide (j = 0) && w.getLsbD (k - 1)) ^^
      (decide (j = mulExp k) && w.getLsbD (k - 1))) := by
  have hi : ∀ i, w.getLsbD (k - 1 + i) = (decide (i = 0) && w.getLsbD (k - 1)) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp
    · rw [BitVec.getLsbD_of_ge w _ (by omega)]
      simp [h.ne']
  simp only [mulX, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
    hj, decide_true, Bool.true_and]
  congr 1
  · congr 1
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp
    · simp [h.ne', show 1 ≤ j from h]
  · by_cases h : j < mulExp k
    · simp [h, h.ne]
    · simp only [h, decide_false, Bool.not_false, Bool.true_and]
      congr 1
      simp only [decide_eq_decide]
      omega

private theorem mulExp_pos (k : ℕ) : 1 ≤ mulExp k := by unfold mulExp; split <;> decide

private theorem mulExp_le (k : ℕ) : mulExp k ≤ 2 := by unfold mulExp; split <;> decide

private theorem mulX_twoPow {i : ℕ} (hi : i + 1 < k) :
    mulX (BitVec.twoPow k i) = BitVec.twoPow k (i + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_mulX _ _ hj]
  simp only [BitVec.getLsbD_twoPow, show i < k by omega, hi, decide_true, Bool.true_and,
    show ¬ i = k - 1 by omega, decide_false, Bool.and_false, Bool.xor_false]
  rw [← Bool.decide_and, decide_eq_decide]
  omega

private theorem mulX_twoPow_last (hk : 3 ≤ k) :
    mulX (BitVec.twoPow k (k - 1)) = BitVec.twoPow k 0 ^^^ BitVec.twoPow k (mulExp k) := by
  have h1 := mulExp_pos k
  have h2 := mulExp_le k
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_mulX _ _ hj]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, show k - 1 < k by omega,
    show 0 < k by omega, show mulExp k < k by omega, decide_true, Bool.true_and, Bool.and_true]
  have e : (decide (1 ≤ j) && decide (k - 1 = j - 1)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  rw [e, Bool.false_xor]
  congr 1 <;> rw [decide_eq_decide] <;> exact eq_comm

/-- The relation of the modulus: `X ^ k = X ^ a + 1`. -/
private theorem mulX_relation (hk : 3 ≤ k) (w : BitVec k) :
    mulX^[k] w = mulX^[mulExp k] w ^^^ w := by
  have h2 := mulExp_le k
  have pow : ∀ i, i < k → mulX^[i] (BitVec.twoPow k 0) = BitVec.twoPow k i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), mulX_twoPow hi]
  have one : mulX^[k] (BitVec.twoPow k 0) =
      mulX^[mulExp k] (BitVec.twoPow k 0) ^^^ BitVec.twoPow k 0 := by
    have e : mulX^[k] (BitVec.twoPow k 0) = mulX^[(k - 1) + 1] (BitVec.twoPow k 0) :=
      congrArg (fun i => mulX^[i] (BitVec.twoPow k 0)) (by omega)
    rw [e, Function.iterate_succ_apply', pow (k - 1) (by omega), pow (mulExp k) (by omega),
      mulX_twoPow_last hk, BitVec.xor_comm]
  have basis : ∀ i, i < k → mulX^[k] (BitVec.twoPow k i) =
      mulX^[mulExp k] (BitVec.twoPow k i) ^^^ BitVec.twoPow k i := by
    intro i hi
    rw [← pow i hi, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, one,
      iter_xor, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  have low : ∀ l, l ≤ k → ∀ v : BitVec k, (∀ i, l ≤ i → v.getLsbD i = false) →
      mulX^[k] v = mulX^[mulExp k] v ^^^ v := by
    intro l
    induction l with
    | zero =>
      intro _ v hv
      have : v = 0 := BitVec.eq_of_getLsbD_eq fun i _ => by simp [hv i (Nat.zero_le i)]
      subst this
      rw [iter_zero, iter_zero]
      exact BitVec.xor_self.symm
    | succ l ih =>
      intro hl v hv
      by_cases hb : v.getLsbD l
      · have hv' : ∀ i, l ≤ i → (v ^^^ BitVec.twoPow k l).getLsbD i = false := by
          intro i hi
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
          rcases Nat.eq_or_lt_of_le hi with rfl | h
          · simp [hb, show l < k by omega]
          · simp [hv i h, h.ne]
        have e := ih (by omega) _ hv'
        have hsum : (v ^^^ BitVec.twoPow k l) ^^^ BitVec.twoPow k l = v := by
          simp [BitVec.xor_assoc]
        generalize v ^^^ BitVec.twoPow k l = u at e hsum
        rw [← hsum, iter_xor k u, iter_xor (mulExp k) u, e, basis l (by omega)]
        ac_rfl
      · refine ih (by omega) v fun i hi => ?_
        rcases Nat.eq_or_lt_of_le hi with rfl | h
        · simpa using hb
        · exact hv i h
  exact low k le_rfl w fun i hi => BitVec.getLsbD_of_ge w i hi

/-! ### The invertible factors -/

private theorem eq_zero_of_xor_self {v : BitVec k} (h : v = v ^^^ v) : v = 0 :=
  h.trans BitVec.xor_self

private theorem factorX (hk : 3 ≤ k) {w : BitVec k} (h : mulX w = 0) : w = 0 := by
  have r := mulX_relation hk w
  have z : ∀ i, 1 ≤ i → mulX^[i] w = 0 := by
    intro i hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [Function.iterate_succ_apply, h, iter_zero]
  rw [z k (by omega), z _ (mulExp_pos k)] at r
  exact (BitVec.zero_xor.symm.trans r.symm)

private theorem factorX1 (hk : 3 ≤ k) {w : BitVec k} (h : mulX w ^^^ w = 0) : w = 0 := by
  have h : mulX w = w := BitVec.xor_eq_zero_iff.mp h
  have z : ∀ i, mulX^[i] w = w := fun i => Function.iterate_fixed h i
  have r := mulX_relation hk w
  rw [z, z] at r
  exact eq_zero_of_xor_self r

private theorem factorX2 (hk : 3 ≤ k) {w : BitVec k} (h : mulX (mulX w) ^^^ mulX w ^^^ w = 0) :
    w = 0 := by
  have h2 : mulX (mulX w) = mulX w ^^^ w := by
    rw [BitVec.xor_assoc] at h
    exact BitVec.xor_eq_zero_iff.mp h
  have h3 : mulX^[3] w = w := by
    change mulX (mulX (mulX w)) = w
    rw [h2, mulX_xor, h2, BitVec.xor_comm (mulX w) w, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]
  have hq : ∀ q, mulX^[3 * q] w = w := by
    intro q
    rw [Function.iterate_mul]
    exact Function.iterate_fixed h3 q
  have r := mulX_relation hk w
  have e : mulX^[k] w = mulX^[k % 3] w := by
    refine (congrArg (fun i => mulX^[i] w) (Nat.mod_add_div k 3).symm).trans ?_
    rw [Function.iterate_add_apply, hq]
  rw [e] at r
  have hlt := Nat.mod_lt k (show 0 < 3 by decide)
  unfold mulExp at r
  generalize k % 3 = s at r hlt
  interval_cases s
  · -- `1 = X + 1` gives `X = 0`.
    change w = mulX w ^^^ w at r
    refine factorX hk ?_
    have : mulX w ^^^ w ^^^ w = w ^^^ w := congrArg (· ^^^ w) r.symm
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this
    exact this
  · -- `X = X + 1` gives `1 = 0`.
    change mulX w = mulX w ^^^ w at r
    have : mulX w ^^^ mulX w = mulX w ^^^ (mulX w ^^^ w) := congrArg (mulX w ^^^ ·) r
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at this
    exact this.symm
  · -- `X ^ 2 = X ^ 2 + 1` gives `1 = 0`.
    change mulX (mulX w) = mulX (mulX w) ^^^ w at r
    have : mulX (mulX w) ^^^ mulX (mulX w) = mulX (mulX w) ^^^ (mulX (mulX w) ^^^ w) :=
      congrArg (mulX (mulX w) ^^^ ·) r
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at this
    exact this.symm

/-! ### Multiplication by a polynomial -/

/-- The polynomial with the coefficients `p` in the map `mulX`, applied to a word. The first element of
the list is the constant coefficient. For `k ≥ 3` this is the multiplication by the polynomial modulo
`X ^ k + X ^ a + 1`. -/
def polyX : List Bool → BitVec k → BitVec k
  | [], _ => 0
  | b :: p, v => (if b then v else 0) ^^^ mulX (polyX p v)

theorem polyX_xor (p : List Bool) (v w : BitVec k) :
    polyX p (v ^^^ w) = polyX p v ^^^ polyX p w := by
  induction p with
  | nil => exact BitVec.xor_self.symm
  | cons b p ih =>
    simp only [polyX, ih, mulX_xor]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      have z : (0 : BitVec k) = 0 ^^^ 0 := BitVec.xor_self.symm
      conv_lhs => rw [z]
      ac_rfl
    · simp only [ite_true]
      ac_rfl

/-- The sum of two multiplications is the multiplication by the sum of the polynomials. -/
theorem polyX_add (p q : List Bool) (h : p.length = q.length) (v : BitVec k) :
    polyX p v ^^^ polyX q v = polyX (List.zipWith xor p q) v := by
  induction p generalizing q with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero h.symm
    exact BitVec.xor_self
  | cons b p ih =>
    cases q with
    | nil => simp at h
    | cons b' q =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [polyX, List.zipWith_cons_cons, ← ih q h, mulX_xor]
      have e : (if (b ^^ b') then v else 0) = (if b then v else 0) ^^^ (if b' then v else 0) := by
        cases b <;> cases b' <;> simp
      rw [e]
      ac_rfl

/-- The products of `X`, `X + 1`, and `X ^ 2 + X + 1` that the refresh gadget uses. Each list has
five coefficients. -/
def unitPolys : List (List Bool) :=
  [[true, false, false, false, false], [false, true, false, false, false],
    [false, false, true, false, false], [true, true, false, false, false],
    [false, true, true, false, false], [true, false, true, false, false],
    [false, false, true, true, false], [true, false, false, true, false],
    [true, true, true, true, false], [false, true, true, true, false],
    [false, true, false, true, false], [false, false, false, true, true],
    [false, true, false, false, true], [true, true, false, true, true]]

/-- A rule to sort the terms of an XOR. -/
theorem xorWord_left_comm (u v w : BitVec k) : u ^^^ (v ^^^ w) = v ^^^ (u ^^^ w) := by
  ac_rfl

/-- Two equal terms of an XOR cancel. -/
theorem xorWord_cancel_left (v w : BitVec k) : v ^^^ (v ^^^ w) = w := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- For words of three or more bits, only the word zero has the product zero with a polynomial of
`unitPolys`. With the XOR-linearity (`polyX_xor`) the map is thus injective, and it is surjective by
`polyX_surjective`. -/
theorem polyX_eq_zero (hk : 3 ≤ k) {p : List Bool} (hp : p ∈ unitPolys) {v : BitVec k}
    (h : polyX p v = 0) : v = 0 := by
  have A : ∀ {w : BitVec k}, mulX w = 0 → w = 0 := factorX hk
  have B : ∀ {w : BitVec k}, mulX w ^^^ w = 0 → w = 0 := factorX1 hk
  have C : ∀ {w : BitVec k}, mulX (mulX w) ^^^ mulX w ^^^ w = 0 → w = 0 := factorX2 hk
  have z : (0 : BitVec k) = 0#k := rfl
  have mz : mulX (0#k) = 0#k := mulX_zero
  simp only [unitPolys, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [polyX, z, mz, ite_true, ite_false, Bool.false_eq_true, BitVec.xor_zero,
      BitVec.zero_xor] at h
  · exact h
  · exact A h
  · exact A (A h)
  · exact B ((BitVec.xor_comm _ _).trans h)
  · refine A (B (w := mulX v) ?_)
    refine Eq.trans ?_ h
    simp only [mulX_xor]
    ac_rfl
  · refine B (B ?_)
    refine Eq.trans ?_ h
    simp [mulX_xor, BitVec.xor_assoc, BitVec.xor_comm, xorWord_left_comm, xorWord_cancel_left]
  · refine A (A (B ?_))
    refine Eq.trans ?_ h
    simp only [mulX_xor]
    ac_rfl
  · refine B (C ?_)
    refine Eq.trans ?_ h
    simp [mulX_xor, BitVec.xor_assoc, BitVec.xor_comm, xorWord_left_comm, xorWord_cancel_left]
  · refine B (B (B ?_))
    refine Eq.trans ?_ h
    simp [mulX_xor, BitVec.xor_assoc, BitVec.xor_comm, xorWord_left_comm, xorWord_cancel_left]
  · refine A (C ?_)
    refine Eq.trans ?_ h
    simp only [mulX_xor]
    ac_rfl
  · refine A (B (B ?_))
    refine Eq.trans ?_ h
    simp [mulX_xor, BitVec.xor_assoc, BitVec.xor_comm, xorWord_left_comm, xorWord_cancel_left]
  · refine A (A (A (B ?_)))
    refine Eq.trans ?_ h
    simp only [mulX_xor]
    ac_rfl
  · refine A (B (C ?_))
    refine Eq.trans ?_ h
    simp [mulX_xor, BitVec.xor_assoc, BitVec.xor_comm, xorWord_left_comm, xorWord_cancel_left]
  · refine B (B (C ?_))
    refine Eq.trans ?_ h
    simp [mulX_xor, BitVec.xor_assoc, BitVec.xor_comm, xorWord_left_comm, xorWord_cancel_left]

/-- Each polynomial of `unitPolys` gives a surjective multiplication. -/
theorem polyX_surjective (hk : 3 ≤ k) {p : List Bool} (hp : p ∈ unitPolys) :
    Function.Surjective (polyX p : BitVec k → BitVec k) := by
  refine Finite.injective_iff_surjective.mp fun v w h => ?_
  refine BitVec.xor_eq_zero_iff.mp (polyX_eq_zero hk hp ?_)
  rw [polyX_xor, h]
  exact BitVec.xor_self

/-! ### Arithmetic on the coefficients -/

/-- The sum of two polynomials over `GF(2)`. -/
def addP : List Bool → List Bool → List Bool
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a ^^ b) :: addP p q

/-- The product of two polynomials over `GF(2)`. -/
def mulP : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: p, q => addP (if a then q else []) (false :: mulP p q)

theorem polyX_addP (p q : List Bool) (v : BitVec k) :
    polyX (addP p q) v = polyX p v ^^^ polyX q v := by
  induction p generalizing q with
  | nil => exact BitVec.zero_xor.symm
  | cons a p ih =>
    cases q with
    | nil => exact BitVec.xor_zero.symm
    | cons b q =>
      simp only [addP, polyX, ih, mulX_xor]
      have e : (if (a ^^ b) then v else 0) = (if a then v else 0) ^^^ (if b then v else 0) := by
        cases a <;> cases b <;> simp
      rw [e]
      ac_rfl

theorem polyX_mulP (p q : List Bool) (v : BitVec k) :
    polyX (mulP p q) v = polyX p (polyX q v) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [mulP, polyX_addP, polyX, ih, Bool.false_eq_true, ite_false]
    have e : polyX (if a then q else []) v = if a then polyX q v else 0 := by cases a <;> rfl
    rw [e]
    congr 1
    exact BitVec.zero_xor

theorem polyX_eq_zero_of_all {p : List Bool} (h : p.all (!·) = true) (v : BitVec k) :
    polyX p v = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [polyX, ih h.2, h.1, mulX_zero]
    exact BitVec.xor_self

/-- A word that is linear in three random words. The polynomials `c` are the coefficients. -/
def linX (c : Fin 3 → List Bool) (r : Fin 3 → BitVec k) : BitVec k :=
  polyX (c 0) (r 0) ^^^ (polyX (c 1) (r 1) ^^^ polyX (c 2) (r 2))

theorem linX_add (c c' : Fin 3 → List Bool) (r : Fin 3 → BitVec k) :
    linX c r ^^^ linX c' r = linX (fun j => addP (c j) (c' j)) r := by
  simp only [linX, polyX_addP]
  ac_rfl

theorem polyX_linX (p : List Bool) (c : Fin 3 → List Bool) (r : Fin 3 → BitVec k) :
    polyX p (linX c r) = linX (fun j => mulP p (c j)) r := by
  simp only [linX, polyX_mulP, polyX_xor]

theorem linX_eq_zero {c : Fin 3 → List Bool} (h : ∀ j, (c j).all (!·) = true)
    (r : Fin 3 → BitVec k) : linX c r = 0 := by
  rw [linX, polyX_eq_zero_of_all (h 0), polyX_eq_zero_of_all (h 1), polyX_eq_zero_of_all (h 2)]
  exact (congrArg _ BitVec.xor_self).trans BitVec.xor_self

/-! ### The criterion for four shares -/

/-- For some mask `t i`, each zero of `t i` is a zero of `l`. If `t i` and `l` are XOR-linear, then the
word `l` is a function of the mask `t i`. The word `l` can be zero, thus this is not an equivalence of
`l` and `t i`. -/
def IsVertexWord (t : Fin 4 → (Fin m → BitVec k) → BitVec k) (l : (Fin m → BitVec k) → BitVec k) :
    Prop :=
  ∃ i, ∀ δ, t i δ = 0 → l δ = 0

/-- Some map `D` with `D v = 0 → v = 0` satisfies the identity `D (l δ) = ∑ i, A i (t i δ)`, where the
sum is the XOR. Each map `A i` is XOR-linear, and `v ↦ A p v ⊕ A q v` is surjective for each `p ≠ q`.
The definition has no other condition on `D`. For example, `D` does not have to be XOR-linear. -/
def IsGenericWord (t : Fin 4 → (Fin m → BitVec k) → BitVec k)
    (l : (Fin m → BitVec k) → BitVec k) : Prop :=
  ∃ (D : BitVec k → BitVec k) (A : Fin 4 → BitVec k → BitVec k), (∀ v, D v = 0 → v = 0) ∧
    (∀ i v w, A i (v ^^^ w) = A i v ^^^ A i w) ∧
    (∀ p q, p ≠ q → Function.Surjective fun v => A p v ^^^ A q v) ∧
    ∀ δ, D (l δ) = xorSum fun i => A i (t i δ)

private theorem exists_order : ∀ O : Finset (Fin 4), O.card ≤ 2 →
    ∃ e : Equiv.Perm (Fin 4), O ⊆ {e 2, e 3} := by
  decide +kernel

/-- The XOR of four words. -/
theorem xorSum_four (x : Fin 4 → BitVec k) :
    xorSum x = x 0 ^^^ (x 1 ^^^ (x 2 ^^^ x 3)) := by
  simp only [xorSum_succ, xorSum_zero]
  change x 0 ^^^ (x 1 ^^^ (x 2 ^^^ (x 3 ^^^ 0#k))) = _
  rw [BitVec.xor_zero]

private theorem xorSum_perm (x : Fin 4 → BitVec k) (e : Equiv.Perm (Fin 4)) :
    xorSum x = x (e 0) ^^^ (x (e 1) ^^^ (x (e 2) ^^^ x (e 3))) :=
  (xorSum_comp_equiv x e).symm.trans (xorSum_four _)

/-- **A sufficient criterion for four shares.** Let the masks `t` and the words `L` be XOR-linear. Let
the masks take each value with the XOR zero. Let each word be a vertex word or a generic word. Then the
condition `MasksIndependent t L 3` holds. -/
theorem masksIndependent_four {B : Type*} {t : Fin 4 → (Fin m → BitVec k) → BitVec k}
    {L : B → (Fin m → BitVec k) → BitVec k}
    (mask_xor : ∀ i r r', t i (fun q => r q ^^^ r' q) = t i r ^^^ t i r')
    (rand_xor : ∀ a r r', L a (fun q => r q ^^^ r' q) = L a r ^^^ L a r')
    (surj : ∀ d : Fin 4 → BitVec k, xorSum d = 0 → ∃ δ, ∀ i, t i δ = d i)
    (words : ∀ b, IsVertexWord t (L b) ∨ IsGenericWord t (L b)) : MasksIndependent t L 3 := by
  classical
  -- Each value of three masks is possible.
  have three : ∀ O : Finset (Fin 4), O.card ≤ 3 → ∀ d : Fin 4 → BitVec k,
      ∃ δ, ∀ i ∈ O, t i δ = d i := by
    intro O hO d
    obtain ⟨p, hp⟩ : ∃ p, p ∉ O := by
      by_contra hall
      push Not at hall
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin] at hO
      omega
    let e := Equiv.swap (0 : Fin 4) p
    let d' : Fin 4 → BitVec k := fun i => if i = p then d (e 1) ^^^ (d (e 2) ^^^ d (e 3)) else d i
    have he0 : e 0 = p := Equiv.swap_apply_left _ _
    have hne : ∀ i, i ≠ 0 → e i ≠ p := fun i hi h => hi (e.injective (h.trans he0.symm))
    obtain ⟨δ, hδ⟩ := surj d' (by
      rw [xorSum_perm d' e]
      simp only [d', he0, ite_true, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
        ite_false]
      exact BitVec.xor_self)
    refine ⟨δ, fun i hi => ?_⟩
    have : i ≠ p := by rintro rfl; exact hp hi
    rw [hδ]
    simp [d', this]
  refine masksIndependent_of_le_five (n := 4) (by decide) mask_xor rand_xor three ?_
  intro b O hO
  rcases words b with ⟨i, hi⟩ | ⟨D, A, hD, hA, hdiff, hl⟩
  · refine ⟨O.filter (· = i), Finset.filter_subset _ _, ?_, fun d hd => ?_⟩
    · rw [Finset.card_le_one]
      intro a ha a' ha'
      exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp ha').2.symm
    · obtain ⟨δ, hδ⟩ := three (insert i O) (by
        have := Finset.card_insert_le i O
        omega) (fun j => if j = i then 0 else d j)
      refine ⟨δ, hi δ ?_, fun j hj => ?_⟩
      · rw [hδ i (Finset.mem_insert_self i O)]
        simp
      · rw [hδ j (Finset.mem_insert_of_mem hj)]
        by_cases h : j = i
        · simp only [h, ite_true]
          exact (hd i (Finset.mem_filter.mpr ⟨h ▸ hj, rfl⟩)).symm
        · simp [h]
  · refine ⟨∅, Finset.empty_subset _, by simp, fun d _ => ?_⟩
    obtain ⟨e, he⟩ := exists_order O hO
    have ne : ∀ {i j : Fin 4}, i ≠ j → e i ≠ e j := fun h h' => h (e.injective h')
    obtain ⟨z, hz⟩ := hdiff (e 0) (e 1) (ne (by decide))
      (A (e 1) (d (e 2) ^^^ d (e 3)) ^^^ (A (e 2) (d (e 2)) ^^^ A (e 3) (d (e 3))))
    let d' : Fin 4 → BitVec k := fun i =>
      if i = e 0 then z else if i = e 1 then z ^^^ (d (e 2) ^^^ d (e 3)) else d i
    have h0 : d' (e 0) = z := by simp [d']
    have h1 : d' (e 1) = z ^^^ (d (e 2) ^^^ d (e 3)) := by
      simp [d', show (1 : Fin 4) ≠ 0 by decide]
    have h2 : d' (e 2) = d (e 2) := by
      simp [d', show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
    have h3 : d' (e 3) = d (e 3) := by
      simp [d', show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide]
    obtain ⟨δ, hδ⟩ := surj d' (by
      rw [xorSum_perm d' e, h0, h1, h2, h3]
      have c : z ^^^ (z ^^^ (d (e 2) ^^^ d (e 3)) ^^^ (d (e 2) ^^^ d (e 3))) =
          (z ^^^ z) ^^^ ((d (e 2) ^^^ d (e 3)) ^^^ (d (e 2) ^^^ d (e 3))) := by ac_rfl
      rw [c, BitVec.xor_self, BitVec.xor_self]
      exact BitVec.xor_self)
    refine ⟨δ, hD _ ?_, fun i hi => ?_⟩
    · rw [hl, xorSum_perm _ e]
      simp only [hδ, h0, h1, h2, h3]
      rw [hA]
      change A (e 0) z ^^^ A (e 1) z = _ at hz
      generalize A (e 1) (d (e 2) ^^^ d (e 3)) = u at hz ⊢
      generalize A (e 2) (d (e 2)) ^^^ A (e 3) (d (e 3)) = u' at hz ⊢
      have c : A (e 0) z ^^^ (A (e 1) z ^^^ u ^^^ u') =
          (A (e 0) z ^^^ A (e 1) z) ^^^ (u ^^^ u') := by ac_rfl
      rw [c, hz]
      exact BitVec.xor_self
    · rw [hδ]
      rcases Finset.mem_insert.mp (he hi) with rfl | h
      · exact h2
      · rw [Finset.mem_singleton.mp h]
        exact h3

end Masking
