/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Foundations.Borrow
public import Masking.LowerBounds.AndCount.Degree

/-!
# The degree of an addition

The top bit of `x + y` modulo `2 ^ k` has the algebraic degree exactly `k` as a function of the
`2 * k` input bits, for `k ≥ 1`.
Thus a Boolean circuit for the addition modulo `2 ^ k` has at least `k - 1` AND gates.

## Main definitions

* `Masking.addWord k`: the addition as a function `BitVec (k + k) → BitVec k`.
  The low half of the argument is `x`. The high half is `y`.
* `Masking.addBits k`: the same function on tuples of bits, for the circuit model.

## Main statements

* `Masking.hasXorDegreeLE_addWord_bit`: bit `i` of the sum has degree at most `i + 1`.
* `Masking.hasXorDegreeLE_addWord_top_iff`: the top bit has degree at most `d` exactly when
  `k ≤ d`. This says that the degree is exactly `k`.
* `Masking.le_andGates_of_computes_addBits`: the lower bound `k - 1` for the AND gates.
* `Masking.le_andGates_of_eval_eq_true_iff`: a circuit with an output that is the product of all `n`
  input bits has at least `n - 1` AND gates.

## The proof of the lower bound for the degree

Replace `x` with the low `k - 1` bits of a word `v`. Replace `y` with the top bit of `v` at
position zero. This replacement is XOR-linear. Then the top bit of `x + y` is the product of all
`k` bits of `v`. The derivative of this product in the `k` unit directions is the constant one.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {k n m d : ℕ}

/-! ### A lower bound for the degree -/

/-- If a derivative of order `l` is not zero, then each degree bound is at least `l`. -/
theorem HasXorDegreeLE.length_le {f : BitVec n → BitVec m} (hf : HasXorDegreeLE d f)
    {as : List (BitVec n)} {x : BitVec n} (h : xorDerivs as f x ≠ 0) : as.length ≤ d := by
  by_contra hd
  obtain ⟨l, hl⟩ : ∃ l, as.length = l + 1 := ⟨as.length - 1, by omega⟩
  exact h (hf.mono (show d ≤ l by omega) as hl x)

/-- The product of the low `l` bits of a word. -/
def prodBits (v : BitVec n) : ℕ → Bool
  | 0 => true
  | l + 1 => prodBits v l && v.getLsbD l

/-- A change of bit `l` does not change the product of lower bits. -/
private theorem prodBits_xor_twoPow (v : BitVec n) {j l : ℕ} (h : j ≤ l) :
    prodBits (v ^^^ BitVec.twoPow n l) j = prodBits v j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj : j ≠ l := by omega
    simp [prodBits, ih (by omega), BitVec.getLsbD_twoPow, hj.symm]

/-- The derivative of the product in the direction of its last factor removes this factor. -/
private theorem xorDeriv_prodBits {l : ℕ} (hl : l < n) :
    xorDeriv (BitVec.twoPow n l) (fun v => BitVec.ofBool (prodBits v (l + 1))) =
      fun v => BitVec.ofBool (prodBits v l) := by
  funext v
  simp only [xorDeriv, prodBits, prodBits_xor_twoPow v le_rfl, BitVec.getLsbD_xor,
    BitVec.getLsbD_twoPow, hl, decide_true, Bool.and_self, BitVec.ofBool_xor_ofBool]
  cases prodBits v l <;> cases v.getLsbD l <;> rfl

private theorem xorDerivs_prodBits {l : ℕ} (hl : l ≤ n) (v : BitVec n) :
    xorDerivs ((List.range l).map (BitVec.twoPow n)) (fun v => BitVec.ofBool (prodBits v l)) v =
      1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, xorDerivs_concat,
      xorDeriv_prodBits hl]
    exact ih (Nat.le_of_succ_le hl)

/-- The product of the low `l` bits of an `n`-bit word, with `l ≤ n`, has degree at least `l`. -/
theorem le_of_hasXorDegreeLE_prodBits {l : ℕ} (hl : l ≤ n)
    (h : HasXorDegreeLE d fun v : BitVec n => BitVec.ofBool (prodBits v l)) : l ≤ d := by
  have h := h.length_le (as := (List.range l).map (BitVec.twoPow n)) (x := 0)
    (by rw [xorDerivs_prodBits hl]; decide)
  simpa using h

/-- The product of the low `l` bits is one exactly when each of these bits is one. -/
theorem prodBits_eq_true_iff (v : BitVec n) (l : ℕ) :
    prodBits v l = true ↔ ∀ i < l, v.getLsbD i = true := by
  induction l with
  | zero => simp [prodBits]
  | succ l ih => rw [prodBits, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

/-- If an output of a circuit is the product of all `n` input bits, then the circuit has at least
`n - 1` AND gates. -/
theorem le_andGates_of_eval_eq_true_iff {C : Circuit boolSignature n m} (j : Fin m)
    (h : ∀ z, C.eval boolInterp z j = true ↔ ∀ i, z i = true) :
    n ≤ andGates C.program + 1 := by
  refine le_of_hasXorDegreeLE_prodBits (n := n) le_rfl ?_
  have e : (fun v : BitVec n => BitVec.ofBool (prodBits v n)) =
      bitFn fun z => C.program.trace boolInterp z (C.outputs j) := by
    funext v
    refine congrArg BitVec.ofBool (Bool.eq_iff_iff.mpr ?_)
    refine (prodBits_eq_true_iff v n).trans (Iff.trans ?_ (h fun i => v[i]).symm)
    exact ⟨fun hv i => (BitVec.getLsbD_eq_getElem i.isLt).symm.trans (hv i i.isLt),
      fun hv i hi => (BitVec.getLsbD_eq_getElem hi).trans (hv ⟨i, hi⟩)⟩
  rw [e]
  exact hasXorDegreeLE_wire C.program (C.outputs j)

/-! ### The addition -/

/-- The addition modulo `2 ^ k` as a function of `k + k` bits.
The low half of the argument is the first word. The high half is the second word. -/
def addWord (k : ℕ) (v : BitVec (k + k)) : BitVec k :=
  v.extractLsb' 0 k + v.extractLsb' k k

/-- The function `addWord` on two words is their sum. -/
@[simp]
theorem addWord_append (x y : BitVec k) : addWord k (y ++ x) = x + y := by
  unfold addWord
  congr 1
  · ext i hi
    simp [BitVec.getLsbD_append, hi]
  · ext i hi
    rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
    simp [BitVec.getLsbD_eq_getElem hi]

private theorem hasXorDegreeLE_bit (i : ℕ) :
    HasXorDegreeLE 1 (fun v : BitVec n => BitVec.ofBool (v.getLsbD i)) := by
  rw [← isXorAffine_iff_hasXorDegreeLE_one]
  apply IsXorLinear.isXorAffine
  intro a b
  simp

/-- Each bit of a part of a word has degree at most one. -/
private theorem hasXorDegreeLE_extractLsb'_bit (s i : ℕ) :
    HasXorDegreeLE 1 fun v : BitVec n => BitVec.ofBool ((v.extractLsb' s k).getLsbD i) :=
  (hasXorDegreeLE_bit i).comp_affine (φ := fun v : BitVec n => v.extractLsb' s k)
    (IsXorLinear.isXorAffine fun _ _ => BitVec.extractLsb'_xor)

/-- The carry into position `i` has degree at most `i + 1`. -/
theorem hasXorDegreeLE_carry (i : ℕ) :
    HasXorDegreeLE (i + 1) fun v : BitVec (k + k) =>
      BitVec.ofBool (BitVec.carry i (v.extractLsb' 0 k) (v.extractLsb' k k) false) := by
  have bit (s i : ℕ) := hasXorDegreeLE_extractLsb'_bit (n := k + k) (k := k) s i
  induction i with
  | zero =>
    simp only [BitVec.carry_zero]
    exact hasXorDegreeLE_const _ _
  | succ i ih =>
    have e (x y : BitVec k) : BitVec.ofBool (BitVec.carry (i + 1) x y false) =
        (BitVec.ofBool (x.getLsbD i) &&& BitVec.ofBool (y.getLsbD i)) ^^^
          ((BitVec.ofBool (x.getLsbD i) ^^^ BitVec.ofBool (y.getLsbD i)) &&&
            BitVec.ofBool (BitVec.carry i x y false)) := by
      rw [carry_succ_eq_majority]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl
    simp only [e]
    exact (((bit 0 i).and (bit k i)).mono (by omega)).xor
      ((((bit 0 i).xor (bit k i)).and ih).mono (by omega))

/-- Bit `i` of a sum has degree at most `i + 1` as a function of the bits of the two words. -/
theorem hasXorDegreeLE_addWord_bit (k i : ℕ) :
    HasXorDegreeLE (i + 1) fun v => BitVec.ofBool ((addWord k v).getLsbD i) := by
  by_cases hi : i < k
  · have bit (s : ℕ) := hasXorDegreeLE_extractLsb'_bit (n := k + k) (k := k) s i
    simp only [addWord, getLsbD_add_eq_carry _ _ i hi, ← BitVec.ofBool_xor_ofBool]
    exact (((bit 0).xor (bit k)).mono (by omega)).xor (hasXorDegreeLE_carry i)
  · simp only [BitVec.getLsbD_of_ge _ i (Nat.le_of_not_lt hi)]
    exact hasXorDegreeLE_const _ _

/-- The words `x` and `y` for the lower bound: `x` has the low bits of `v`, and bit zero of `y`
is the top bit of `v`. The top bit of `x + y` is the product of all bits of `v`. -/
private theorem getLsbD_add_split (l : ℕ) (v : BitVec (l + 1)) :
    ((v.setWidth l).setWidth (l + 1) + v >>> l).getLsbD l = prodBits v (l + 1) := by
  let x : BitVec (l + 1) := (v.setWidth l).setWidth (l + 1)
  let y : BitVec (l + 1) := v >>> l
  have hx (i : ℕ) (hi : i < l) : x.getLsbD i = v.getLsbD i := by
    simp [x, hi, Nat.lt_succ_of_lt hi]
  have hxl : x.getLsbD l = false := by simp [x]
  have hy0 : y.getLsbD 0 = v.getLsbD l := by simp [y]
  have hy (i : ℕ) (hi : 0 < i) : y.getLsbD i = false := by
    simp only [y, BitVec.getLsbD_ushiftRight]
    exact BitVec.getLsbD_of_ge _ _ (by omega)
  have hc (i : ℕ) (hi : i < l) :
      BitVec.carry (i + 1) x y false = (prodBits v (i + 1) && v.getLsbD l) := by
    induction i with
    | zero =>
      rw [carry_succ_eq_majority, hx 0 hi, hy0, BitVec.carry_zero]
      simp only [prodBits, Bool.and_false, Bool.or_false, Bool.true_and]
    | succ i ih =>
      rw [carry_succ_eq_majority, ih (by omega), hx _ hi, hy _ (Nat.succ_pos i)]
      simp only [prodBits]
      cases v.getLsbD (i + 1) <;> simp
  change (x + y).getLsbD l = _
  rw [getLsbD_add_eq_carry x y l (Nat.lt_succ_self l), hxl]
  cases l with
  | zero =>
    rw [hy0, BitVec.carry_zero]
    simp only [prodBits, Bool.false_xor, Bool.xor_false, Bool.true_and]
  | succ l =>
    rw [hy _ (Nat.succ_pos l), hc l (Nat.lt_succ_self l)]
    simp [prodBits]

/-- **The degree of the top bit of a sum is exactly `k`.** The bound `d` is a bound for the degree
exactly when `k ≤ d`. -/
theorem hasXorDegreeLE_addWord_top_iff (hk : 1 ≤ k) :
    HasXorDegreeLE d (fun v => BitVec.ofBool ((addWord k v).getLsbD (k - 1))) ↔ k ≤ d := by
  constructor
  · intro h
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    let φ (v : BitVec (l + 1)) : BitVec ((l + 1) + (l + 1)) :=
      (v >>> l) ++ (v.setWidth l).setWidth (l + 1)
    have hφ : IsXorAffine φ := by
      apply IsXorLinear.isXorAffine
      intro a b
      simp only [φ, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor, BitVec.xor_append]
    have h := h.comp_affine hφ
    simp only [φ, addWord_append, Nat.add_sub_cancel, getLsbD_add_split] at h
    exact le_of_hasXorDegreeLE_prodBits le_rfl h
  · intro h
    exact (hasXorDegreeLE_addWord_bit k (k - 1)).mono (by omega)

/-- The addition as a function with `k` output bits has the degree exactly `k`. -/
theorem hasXorDegreeLE_addWord_iff (hk : 1 ≤ k) : HasXorDegreeLE d (addWord k) ↔ k ≤ d := by
  rw [hasXorDegreeLE_iff_bits]
  constructor
  · intro h
    refine (hasXorDegreeLE_addWord_top_iff hk).mp ?_
    simpa [BitVec.getLsbD_eq_getElem (show k - 1 < k by omega)] using h ⟨k - 1, by omega⟩
  · intro h i
    have h := (hasXorDegreeLE_addWord_bit k i.val).mono (show i.val + 1 ≤ d by omega)
    simpa [BitVec.getLsbD_eq_getElem i.isLt] using h

/-! ### Circuits for the addition -/

/-- The addition modulo `2 ^ k` as a function of `k + k` bits, for the circuit model.
The first `k` input bits are the first word, the least significant bit first. -/
def addBits (k : ℕ) (z : Fin (k + k) → Bool) (j : Fin k) : Bool :=
  (BitVec.ofFnLE (fun i => z (Fin.castAdd k i)) + BitVec.ofFnLE fun i => z (Fin.natAdd k i))[j]

/-- The two forms of the addition agree. -/
theorem wordFn_addBits (k : ℕ) : wordFn (addBits k) = addWord k := by
  funext v
  have hx : BitVec.ofFnLE (fun i : Fin k => v[Fin.castAdd k i]) = v.extractLsb' 0 k := by
    ext i hi
    simp [BitVec.getLsbD_eq_getElem (show i < k + k by omega)]
  have hy : BitVec.ofFnLE (fun i : Fin k => v[Fin.natAdd k i]) = v.extractLsb' k k := by
    ext i hi
    simp [BitVec.getLsbD_eq_getElem (show k + i < k + k by omega), Nat.add_comm]
  ext i hi
  rw [wordFn, BitVec.getElem_ofFnLE]
  change (BitVec.ofFnLE (fun i : Fin k => v[Fin.castAdd k i]) +
    BitVec.ofFnLE fun i : Fin k => v[Fin.natAdd k i])[i] = _
  rw [hx, hy, addWord]

/-- **The lower bound for the addition.** A Boolean circuit that computes the addition modulo
`2 ^ k` has at least `k - 1` AND gates. -/
theorem le_andGates_of_computes_addBits {C : Circuit boolSignature (k + k) k}
    (h : C.Computes boolInterp (addBits k)) : k - 1 ≤ andGates C.program := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  have h := hasXorDegreeLE_of_computes h
  rw [wordFn_addBits, hasXorDegreeLE_addWord_iff hk] at h
  omega

end Masking
