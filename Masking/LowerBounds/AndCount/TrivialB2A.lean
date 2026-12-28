/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.LowerBounds.AndCount.Words

/-!
# AND gates of the conversion from Boolean masking to arithmetic masking

The numbers of input shares and output shares are `nI` and `nO`.

## Correctness gives no positive bound

The output shares of a conversion from arithmetic masking to Boolean masking combine with XOR
gates. An XOR gate is free. Thus, for two or more input shares, the AND gates of the addition must
be in the conversion.

The output shares of a conversion from Boolean masking to arithmetic masking combine with an
addition. This addition is outside the circuit, and it can contain all AND gates.
The circuit `Masking.trivialB2A` shows this: `A₁ = x₁ ⊕ x₂` and `A₂ = 0`.
Thus a positive lower bound for this direction needs an additional hypothesis, such as probing
security.

* `Masking.trivialB2A_implements`, `Masking.trivialB2A_andCount`: the circuit is correct and has no
  AND gate.
* `Masking.exists_b2a_andCount_eq_zero`: for each `nI` and each `nO > 0`, some correct conversion has
  no AND gate. This statement says nothing about security.
* `Masking.trivialB2A_not_isProbingSecure`: for `k > 0`, the circuit `trivialB2A k` is not
  first-order probing secure. This statement is about this circuit only.

## First-order probing security gives a bound for at most five output shares

* `Masking.one_le_andCount_of_b2a`: for `nI > 0`, `nO ≤ 5` and `k ≥ 2`, a correct and first-order
  probing secure conversion has at least one AND gate.
* `Masking.affineB2A`: a correct and first-order probing secure conversion with `nI = 2`, `nO = 6`,
  `k = 2` and no AND gate. Thus the bound is false with the hypothesis `nO ≤ 6`.

The proof of the bound: without AND gates, each wire is an affine function of the shares and of the
random bits. Let `a` be the tuple of the low bits of the output shares. The XOR of `a` is the low
bit of the secret. The carry into bit one is the second binary digit of the number of ones of `a`,
and this carry must be affine also. Then the differences of the tuples `a` for the secret zero are
binary vectors with an even number of ones and with even numbers of common ones. Security gives a
sufficient number of these vectors. A count of the positions gives `nO ≥ 6`.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {n k nI nO : ℕ}

/-! ### A correct conversion without AND gates -/

/-- The first `m` XOR gates of `Masking.trivialB2A`, after one constant gate. -/
def trivialB2AProgram (k : ℕ) : (m : ℕ) → m ≤ k → Program boolSignature (k + k) (m + 1)
  | 0, _ => .gate .empty ⟨.const false, fun i => i.elim0⟩
  | m + 1, h => .gate (trivialB2AProgram k m (Nat.le_of_succ_le h))
      ⟨.xor, ![.input (Fin.castAdd k ⟨m, h⟩), .input (Fin.natAdd k ⟨m, h⟩)]⟩

/-- The circuit inputs of `Masking.trivialB2A`: the bits of share zero, and then the bits of share
one. -/
def trivialB2ASrc (k : ℕ) : Fin (k + k) → ((Fin 1 × Fin k) × Fin 2) ⊕ Fin 0 :=
  Fin.addCases (fun b => .inl ((0, b), 0)) fun b => .inl ((0, b), 1)

private theorem trivialB2ASrc_left (b : Fin k) :
    trivialB2ASrc k (Fin.castAdd k b) = .inl ((0, b), 0) := Fin.addCases_left b

private theorem trivialB2ASrc_right (b : Fin k) :
    trivialB2ASrc k (Fin.natAdd k b) = .inl ((0, b), 1) := Fin.addCases_right b

/-- The conversion `A₁ = x₁ ⊕ x₂`, `A₂ = 0` from Boolean masking to arithmetic masking with two
shares. It has `k` XOR gates and one constant gate. It has no AND gate and no random bit.
It is correct, but it computes the secret on its wires. -/
def trivialB2A (k : ℕ) : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) 2 2 where
  inputCount := k + k
  randCount := 0
  size := k + 1
  program := trivialB2AProgram k k le_rfl
  src := trivialB2ASrc k
  out p j := some (.gate (if j = 0 then p.2.succ else 0))

/-- Each output share of the conversion is a wire of its program. -/
theorem trivialB2A_wellFormed (k : ℕ) : (trivialB2A k).WellFormed := fun _ _ => rfl

/-- The conversion has `k + 1` gates. -/
theorem trivialB2A_size (k : ℕ) : (trivialB2A k).size = k + 1 := rfl

/-- The conversion has no AND gate. -/
theorem trivialB2A_andCount (k : ℕ) : (trivialB2A k).andCount = 0 := by
  have h (m : ℕ) (hm : m ≤ k) : andGates (trivialB2AProgram k m hm) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [trivialB2AProgram, andGates_gate, ih]
      rfl
  exact h k le_rfl

private theorem trivialB2AProgram_eval (k m : ℕ) (hm : m ≤ k) (z : Fin (k + k) → Bool) :
    (trivialB2AProgram k m hm).eval boolInterp z 0 = false ∧
      ∀ b : Fin m, (trivialB2AProgram k m hm).eval boolInterp z b.succ =
        (z (Fin.castAdd k (b.castLE hm)) ^^ z (Fin.natAdd k (b.castLE hm))) := by
  induction m with
  | zero => exact ⟨Program.eval_gate_last .empty _ boolInterp z, fun b => b.elim0⟩
  | succ m ih =>
    obtain ⟨h₀, h⟩ := ih (Nat.le_of_succ_le hm)
    refine ⟨(Program.eval_gate_castSucc _ _ boolInterp z 0).trans h₀, fun b => ?_⟩
    induction b using Fin.lastCases with
    | last => exact Program.eval_gate_last _ _ boolInterp z
    | cast b => exact (Program.eval_gate_castSucc _ _ boolInterp z b.succ).trans (h b)

/-- The output shares are `x₁ ⊕ x₂` and zero. -/
theorem trivialB2A_output (k : ℕ) (x : Fin 1 × Fin k → Fin 2 → Bool)
    (r : Fin (trivialB2A k).randCount → Bool) (p : Fin 1 × Fin k) (j : Fin 2) :
    ((trivialB2A k).toGadget boolInterp).output x r p j =
      if j = 0 then x p 0 ^^ x p 1 else false := by
  have h := trivialB2AProgram_eval k k le_rfl ((trivialB2A k).inputVec x r)
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · obtain ⟨i, b⟩ := p
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have input (a : Fin (trivialB2A k).inputCount) (q : (Fin 1 × Fin k) × Fin 2)
        (ha : (trivialB2A k).src a = .inl q) : (trivialB2A k).inputVec x r a = x q.1 q.2 := by
      simp only [MaskedCircuit.inputVec, ha]
    have h₀ := input (Fin.castAdd k b) ((0, b), 0) (trivialB2ASrc_left b)
    have h₁ := input (Fin.natAdd k b) ((0, b), 1) (trivialB2ASrc_right b)
    exact (h.2 b).trans (congrArg₂ Bool.xor h₀ h₁)
  · exact h.1

/-- **Correctness alone gives no positive lower bound for the conversion from Boolean masking to
arithmetic masking.** The conversion `A₁ = x₁ ⊕ x₂`, `A₂ = 0` is correct for each word size, and it
has no AND gate (`Masking.trivialB2A_andCount`). -/
theorem trivialB2A_implements (k : ℕ) :
    Implements ((trivialB2A k).toGadget boolInterp).packWords (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) fun x => x := by
  intro x r q
  obtain rfl : q = 0 := Subsingleton.elim _ _
  let y := wordShares (((trivialB2A k).toGadget boolInterp).output (bitShares x) r) 0
  have h₀ : y 0 = x 0 0 ^^^ x 0 1 := by
    ext b hb
    refine (getElem_wordShares _ 0 0 b hb).trans
      ((trivialB2A_output k _ r (0, ⟨b, hb⟩) 0).trans ?_)
    exact (BitVec.getElem_xor hb).symm
  have h₁ : y 1 = 0 := by
    ext b hb
    refine (getElem_wordShares _ 0 1 b hb).trans
      ((trivialB2A_output k _ r (0, ⟨b, hb⟩) 1).trans ?_)
    simp
  change ∑ j, y j = xorSum (x 0)
  rw [Fin.sum_univ_two, h₀, h₁, xorSum_two]
  exact BitVec.add_zero _

/-- If two observations have the same distribution, then the second observation takes each value of
the first observation. -/
theorem SameDist.exists_apply_eq {R R' Ω : Type*} [Fintype R] [Fintype R'] [DecidableEq Ω]
    [Nonempty R'] {f : R → Ω} {g : R' → Ω} (h : SameDist f g) (r : R) : ∃ r', g r' = f r := by
  by_contra hg
  have hv := h (f r)
  rw [(count_eq_zero_iff g (f r)).mpr fun r' hr => hg ⟨r', hr⟩, Nat.zero_mul] at hv
  rcases Nat.mul_eq_zero.mp hv with hv | hv
  · exact (count_eq_zero_iff f (f r)).mp hv r rfl
  · exact Fintype.card_ne_zero hv

/-- For `k > 0`, the conversion is not first-order probing secure: a wire carries a bit of the
secret. Thus it is not a counterexample to a lower bound that uses first-order probing security. -/
theorem trivialB2A_not_isProbingSecure (hk : 0 < k) :
    ¬ IsProbingSecure ((trivialB2A k).toGadget boolInterp) (boolEncoding 2) 1 := by
  intro h
  let G := (trivialB2A k).toGadget boolInterp
  let p : Fin 1 × Fin k := (0, ⟨0, hk⟩)
  -- The probed wire carries the secret bit.
  have wire (s : Fin 1 × Fin k → Bool)
      (y : ((i : Fin 1 × Fin k) → (boolEncoding 2).Sharing (s i)) ×
        (Fin (trivialB2A k).randCount → Bool)) :
      G.wire (G.out p 0) (fun i => (y.1 i).1) y.2 = s p := by
    refine (trivialB2A_output k _ y.2 p 0).trans (Eq.trans ?_ (y.1 p).2)
    change ((y.1 p).1 0 ^^ (y.1 p).1 1) = ((y.1 p).1 0 ^^ ((y.1 p).1 1 ^^ false))
    rw [Bool.xor_false]
  -- With the secret one, the probe gives one. Security gives the same value for the secret zero.
  let y₁ : ((i : Fin 1 × Fin k) → (boolEncoding 2).Sharing true) ×
      (Fin (trivialB2A k).randCount → Bool) :=
    (fun _ => ⟨fun j => if j = 0 then true else false, rfl⟩, fun _ => false)
  have : Nonempty (((i : Fin 1 × Fin k) → (boolEncoding 2).Sharing false) ×
      (Fin (trivialB2A k).randCount → Bool)) := ⟨fun _ => ⟨fun _ => false, rfl⟩, fun _ => false⟩
  obtain ⟨y₀, hy⟩ := (h {G.out p 0} (Finset.card_singleton _).le (fun _ => true)
    fun _ => false).exists_apply_eq y₁
  have hy := congrFun hy ⟨G.out p 0, Finset.mem_singleton_self _⟩
  exact Bool.noConfusion ((wire (fun _ => false) y₀).symm.trans
    (hy.trans (wire (fun _ => true) y₁)))

/-- For each number of input shares and each positive number of output shares, a correct conversion
from Boolean masking to arithmetic masking with no AND gate exists. The statement has no security
property. -/
theorem exists_b2a_andCount_eq_zero (nI : ℕ) (hO : 0 < nO) (k : ℕ) :
    ∃ c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) nI nO,
      c.WellFormed ∧ c.andCount = 0 ∧
        Implements (c.toGadget boolInterp).packWords (xorEncoding nI k)
          (addEncoding nO (BitVec k)) fun x => x := by
  obtain ⟨c, hw, _, _, ha, ho⟩ := exists_maskedCircuit (nI := nI) (nO := nO)
    (Circuit.wiring boolSignature (id : Fin k → Fin k))
    (fun b => List.ofFn fun l => (((0, b) : Fin 1 × Fin k), l))
    (fun (p : Fin 1 × Fin k) j => if j = ⟨0, hO⟩ then some p.2 else none)
  refine ⟨c, hw, ha, fun x r q => ?_⟩
  obtain rfl : q = 0 := Subsingleton.elim _ _
  have word (j : Fin nO) : wordShares ((c.toGadget boolInterp).output (bitShares x) r) 0 j =
      if j = ⟨0, hO⟩ then xorSum (x 0) else 0 := by
    ext b hb
    refine (getElem_wordShares _ 0 j b hb).trans ((ho _ r (0, ⟨b, hb⟩) j).trans ?_)
    split
    · refine Eq.trans ?_ (getElem_xorSum (x 0) b hb).symm
      rw [Option.elim_some, Circuit.eval_wiring]
      simp only [Function.comp_apply, id_eq, List.map_ofFn]
      rfl
    · simp
  change ∑ j, wordShares ((c.toGadget boolInterp).output (bitShares x) r) 0 j = xorSum (x 0)
  simp only [word]
  rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]

/-! ### The number of ones of a tuple of bits -/

/-- The number of ones in a tuple of bits. -/
private def weight (a : Fin n → Bool) : ℕ := ∑ j, (a j).toNat

private theorem weight_pos {a : Fin n → Bool} (j : Fin n) (h : a j = true) : 0 < weight a :=
  Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ j, by simp [h]⟩

private theorem weight_true (n : ℕ) : weight (fun _ : Fin n => true) = n := by simp [weight]

/-- The number of positions at which three tuples have three given values. -/
private def region (u v w : Fin n → Bool) (a b c : Bool) : ℕ :=
  weight fun j => u j == a && v j == b && w j == c

/-- The number of ones of a combination of three tuples is a sum of region sizes. -/
private theorem weight_combine (φ : Bool → Bool → Bool → Bool) (u v w : Fin n → Bool) :
    weight (fun j => φ (u j) (v j) (w j)) =
      (φ false false false).toNat * region u v w false false false +
      (φ false false true).toNat * region u v w false false true +
      (φ false true false).toNat * region u v w false true false +
      (φ false true true).toNat * region u v w false true true +
      (φ true false false).toNat * region u v w true false false +
      (φ true false true).toNat * region u v w true false true +
      (φ true true false).toNat * region u v w true true false +
      (φ true true true).toNat * region u v w true true true := by
  simp only [region, weight, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases u j <;> cases v j <;> cases w j <;> simp

/-- The XOR of three tuples. -/
private def xor3 (x y z : Fin n → Bool) : Fin n → Bool := fun j => x j ^^ y j ^^ z j

/-- The numbers of ones of three tuples and of their XOR, and the length, as sums of region
sizes. -/
private theorem weight_regions (u v w : Fin n → Bool) :
    (weight u = region u v w true false false + region u v w true false true +
      region u v w true true false + region u v w true true true) ∧
    (weight v = region u v w false true false + region u v w false true true +
      region u v w true true false + region u v w true true true) ∧
    (weight w = region u v w false false true + region u v w false true true +
      region u v w true false true + region u v w true true true) ∧
    (weight (xor3 u v w) = region u v w false false true + region u v w false true false +
      region u v w true false false + region u v w true true true) ∧
    n = region u v w false false false + region u v w false false true +
      region u v w false true false + region u v w false true true +
      region u v w true false false + region u v w true false true +
      region u v w true true false + region u v w true true true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using weight_combine (fun a _ _ => a) u v w
  · simpa using weight_combine (fun _ b _ => b) u v w
  · simpa using weight_combine (fun _ _ c => c) u v w
  · refine (weight_combine (fun a b c => a ^^ b ^^ c) u v w).trans ?_
    simp
  · refine (weight_true n).symm.trans ((weight_combine (fun _ _ _ => true) u v w).trans ?_)
    simp

private theorem weight_xor3 (x y z : Fin n → Bool) :
    (weight x + weight y + weight z + weight (xor3 x y z)) % 2 = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := weight_regions x y z
  omega

/-- Let the numbers of ones of `x` and `z` be even. Let the second binary digit of the number of
ones be additive on `x`, `y`, `z`. Then the differences `x ⊕ y` and `x ⊕ z` have an even number of
common ones. -/
private theorem even_common {x y z : Fin n → Bool} (hx : weight x % 2 = 0) (hz : weight z % 2 = 0)
    (h : (weight x / 2 + weight y / 2 + weight z / 2 + weight (xor3 x y z) / 2) % 2 = 0) :
    weight (fun j => (x j ^^ y j) && (x j ^^ z j)) % 2 = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := weight_regions x y z
  have h₅ : weight (fun j => (x j ^^ y j) && (x j ^^ z j)) =
      region x y z false true true + region x y z true false false :=
    (weight_combine (fun a b c => (a ^^ b) && (a ^^ c)) x y z).trans (by simp)
  omega

/-- A tuple `t` has an odd number of ones, and the tuples `u`, `v` cover them. All numbers of ones
of `u`, `v` and all numbers of common ones are even. Then `n ≥ 6`. -/
private theorem six_le_of_cover {t u v : Fin n → Bool} (ht : weight t % 2 = 1)
    (hu : weight u % 2 = 0) (hv : weight v % 2 = 0) (htu : weight (fun j => t j && u j) % 2 = 0)
    (htv : weight (fun j => t j && v j) % 2 = 0) (huv : weight (fun j => u j && v j) % 2 = 0)
    (h : ∀ j, t j = true → u j = true ∨ v j = true) : 6 ≤ n := by
  have h₀ : region t u v true false false = 0 := by
    unfold region weight
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : t j = true
    · rcases h j hj with hj' | hj' <;> simp [hj']
    · simp [hj]
  obtain ⟨h₁, h₂, h₃, _, hn⟩ := weight_regions t u v
  have h₄ := weight_combine (fun a b _ => a && b) t u v
  have h₅ := weight_combine (fun a _ c => a && c) t u v
  have h₆ := weight_combine (fun _ b c => b && c) t u v
  simp only [Bool.toNat_true, Bool.toNat_false, Bool.and_false, Bool.and_true, Nat.one_mul,
    Nat.zero_mul] at h₄ h₅ h₆
  omega

/-- Three independent tuples with even numbers of ones and even numbers of common ones have
`n ≥ 6`. -/
private theorem six_le_of_independent {u v w : Fin n → Bool} (hu : weight u % 2 = 0)
    (hv : weight v % 2 = 0) (hw : weight w % 2 = 0) (huv : weight (fun j => u j && v j) % 2 = 0)
    (huw : weight (fun j => u j && w j) % 2 = 0) (hvw : weight (fun j => v j && w j) % 2 = 0)
    {a b c : Fin n} (ha : u a = true) (hb : v b = true) (hb' : u b = false) (hc : w c = true)
    (hc' : u c = false) (hc'' : v c = false) : 6 ≤ n := by
  have h₁ := weight_pos a ha
  have h₂ := weight_pos (a := fun j => v j && !u j) b (by simp [hb, hb'])
  have h₃ := weight_pos (a := fun j => w j && !u j && !v j) c (by simp [hc, hc', hc''])
  obtain ⟨e₁, e₂, e₃, _, hn⟩ := weight_regions u v w
  have e₄ := weight_combine (fun a b _ => a && b) u v w
  have e₅ := weight_combine (fun a _ c => a && c) u v w
  have e₆ := weight_combine (fun _ b c => b && c) u v w
  have e₇ := weight_combine (fun a b _ => b && !a) u v w
  have e₈ := weight_combine (fun a b c => c && !a && !b) u v w
  simp only [Bool.toNat_true, Bool.toNat_false, Bool.not_false, Bool.not_true, Bool.and_false,
    Bool.and_true, Nat.one_mul, Nat.zero_mul] at e₄ e₅ e₆ e₇ e₈
  omega

/-- The combinatorial core. The low bits `A z` of the `n` output shares are affine in the point `z`.
Their XOR is the secret bit `s z`. The second binary digit of their number of ones, which is the
carry into bit one, is additive also. No single low bit separates the secret one from the secret
zero. Then `n ≥ 6`. -/
private theorem six_le_of_affine_carry {Z : Type*} (A : Z → Fin n → Bool) (add : Z → Z → Z → Z)
    (s : Z → Bool) (hA : ∀ x y z, A (add x y z) = xor3 (A x) (A y) (A z))
    (hs : ∀ z, weight (A z) % 2 = (s z).toNat)
    (hq : ∀ x y z, (weight (A x) / 2 + weight (A y) / 2 + weight (A z) / 2 +
      weight (A (add x y z)) / 2) % 2 = 0)
    {z₀ z₁ : Z} (h₀ : s z₀ = false) (h₁ : s z₁ = true)
    (hsec : ∀ j, ∃ z, s z = false ∧ A z j = A z₁ j) : 6 ≤ n := by
  -- The difference of the low bits to the point `z₀`.
  let D (z : Z) (j : Fin n) : Bool := A z₀ j ^^ A z j
  have even {z} (hz : s z = false) : weight (A z) % 2 = 0 := by rw [hs, hz]; rfl
  have common (y) {z} (hz : s z = false) : weight (fun j => D y j && D z j) % 2 = 0 := by
    have h := hq z₀ y z
    rw [hA] at h
    exact even_common (even h₀) (even hz) h
  have self {z} (hz : s z = false) : weight (D z) % 2 = 0 := by
    have h := common z hz
    simpa only [Bool.and_self] using h
  have odd : weight (D z₁) % 2 = 1 := by
    have h := weight_xor3 (A z₀) (A z₁) fun _ => false
    have e : xor3 (A z₀) (A z₁) (fun _ => false) = D z₁ := by funext j; simp [xor3, D]
    have z : weight (fun _ : Fin n => false) = 0 := by simp [weight]
    have h₂ := hs z₁
    rw [h₁, Bool.toNat_true] at h₂
    have h₃ := even h₀
    rw [e, z] at h
    omega
  -- For each one of `D z₁`, a point with the secret zero has a difference at the same position.
  have point {j} (hj : D z₁ j = true) : ∃ z, s z = false ∧ D z j = true := by
    obtain ⟨z, hz, hz'⟩ := hsec j
    exact ⟨z, hz, by simpa only [D, hz'] using hj⟩
  by_contra hn
  have next {x y} (hx : s x = false) (hy : s y = false) :
      ∃ j, D z₁ j = true ∧ D x j = false ∧ D y j = false := by
    by_contra hj
    refine hn (six_le_of_cover odd (self hx) (self hy) (common z₁ hx) (common z₁ hy) (common x hy)
      fun j ht => ?_)
    by_contra hc
    rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at hc
    exact hj ⟨j, ht, hc⟩
  obtain ⟨a, ha, _, _⟩ := next h₀ h₀
  obtain ⟨x, hx, hxa⟩ := point ha
  obtain ⟨b, hb, hxb, _⟩ := next hx hx
  obtain ⟨y, hy, hyb⟩ := point hb
  obtain ⟨c, hc, hxc, hyc⟩ := next hx hy
  obtain ⟨z, hz, hzc⟩ := point hc
  exact hn (six_le_of_independent (self hx) (self hy) (self hz) (common x hy) (common x hz)
    (common y hz) hxa hyb hxb hzc hxc hyc)

/-! ### Circuits without AND gates are affine -/

/-- A program without AND gates computes affine functions of the input bits. -/
theorem trace_xor_of_andGates_eq_zero {g : ℕ} (p : Program boolSignature n g)
    (hp : andGates p = 0) (w : Wire n g) (x y z : Fin n → Bool) :
    p.trace boolInterp (fun i => x i ^^ y i ^^ z i) w =
      (p.trace boolInterp x w ^^ p.trace boolInterp y w ^^ p.trace boolInterp z w) := by
  have h := hasXorDegreeLE_wire p w
  rw [hp, Nat.zero_add, ← isXorAffine_iff_hasXorDegreeLE_one] at h
  let v (x : Fin n → Bool) : BitVec n := BitVec.ofFnLE x
  have hv (x) : bitFn (fun x => p.trace boolInterp x w) (v x) =
      BitVec.ofBool (p.trace boolInterp x w) := by simp [bitFn, v]
  have e : v (fun i => x i ^^ y i ^^ z i) = v x ^^^ v y ^^^ v z := by
    ext i hi
    simp [v]
  have h' := hv fun i => x i ^^ y i ^^ z i
  rw [e, h, h, hv, hv, hv] at h'
  generalize bitFn (fun x => p.trace boolInterp x w) 0 = c at h'
  have h'' := congrArg (fun b : BitVec 1 => b[0]) h'
  simp only [BitVec.getElem_xor, BitVec.getElem_ofBool_zero] at h''
  rw [← h'']
  cases c[0] <;> simp

/-- A masked circuit without AND gates computes affine functions of the shares and of the random
bits. -/
theorem MaskedCircuit.wire_xor_of_andCount_eq_zero {ι κ : Type*}
    (c : MaskedCircuit boolSignature ι κ nI nO) (hc : c.andCount = 0)
    (w : Option (Wire c.inputCount c.size)) (x y z : ι → Fin nI → Bool)
    (r s t : Fin c.randCount → Bool) :
    (c.toGadget boolInterp).wire w (fun i l => x i l ^^ y i l ^^ z i l)
        (fun q => r q ^^ s q ^^ t q) =
      ((c.toGadget boolInterp).wire w x r ^^ (c.toGadget boolInterp).wire w y s ^^
        (c.toGadget boolInterp).wire w z t) := by
  cases w with
  | none => rfl
  | some w =>
    have e : c.inputVec (fun i l => x i l ^^ y i l ^^ z i l) (fun q => r q ^^ s q ^^ t q) =
        fun a => c.inputVec x r a ^^ c.inputVec y s a ^^ c.inputVec z t a := by
      funext a
      unfold MaskedCircuit.inputVec
      cases c.src a <;> rfl
    simp only [MaskedCircuit.toGadget_wire_some, e]
    exact trace_xor_of_andGates_eq_zero c.program hc w _ _ _

/-- The decoding of Boolean shares is linear. -/
private theorem decode_xor (x y z : Fin n → Bool) :
    (boolEncoding n).decode (fun l => x l ^^ y l ^^ z l) =
      ((boolEncoding n).decode x ^^ (boolEncoding n).decode y ^^ (boolEncoding n).decode z) := by
  change (List.ofFn _).foldr Bool.xor false = ((List.ofFn x).foldr Bool.xor false ^^
    (List.ofFn y).foldr Bool.xor false ^^ (List.ofFn z).foldr Bool.xor false)
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.foldr_cons]
    rw [ih (fun l => x l.succ) (fun l => y l.succ) fun l => z l.succ]
    generalize (List.ofFn fun l => x l.succ).foldr Bool.xor false = a
    generalize (List.ofFn fun l => y l.succ).foldr Bool.xor false = b
    generalize (List.ofFn fun l => z l.succ).foldr Bool.xor false = c
    cases x 0 <;> cases y 0 <;> cases z 0 <;> cases a <;> cases b <;> cases c <;> rfl

/-- The two low bits of a sum of words. Bit zero is the parity of the low bits. The carry into bit
one is the second binary digit of the number of ones of the low bits. -/
private theorem low_bits_sum (hk : 2 ≤ k) (W : Fin n → BitVec k) :
    (∑ l, W l)[0].toNat = (weight fun l => (W l)[0]) % 2 ∧
      (∑ l, W l)[1].toNat = ((weight fun l => (W l)[0]) / 2 + weight fun l => (W l)[1]) % 2 := by
  have bit (w : BitVec k) (i : ℕ) (hi : i < k) : w[i].toNat = w.toNat / 2 ^ i % 2 := by
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.testBit_toNat, Nat.toNat_testBit]
  have split : ∑ l, (W l).toNat =
      4 * ∑ l, (W l).toNat / 4 + 2 * (weight fun l => (W l)[1]) + weight fun l => (W l)[0] := by
    simp only [weight, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [bit _ 1 (by omega), bit _ 0 (by omega)]
    omega
  obtain ⟨m, hm⟩ : 4 ∣ 2 ^ k := pow_dvd_pow 2 hk
  have hv := toNat_sum_words W
  have hd := Nat.div_add_mod (∑ l, (W l).toNat) (2 ^ k)
  rw [← hv, hm, Nat.mul_assoc] at hd
  generalize m * (∑ l, (W l).toNat / (4 * m)) = q at hd
  rw [bit _ 0 (by omega), bit _ 1 (by omega)]
  constructor <;> omega

/-! ### The bound from first-order probing security -/

/-- **First-order probing security and at most five output shares.** A bit-level circuit converts a
Boolean sharing with one or more shares into an arithmetic sharing modulo `2 ^ k` with at most five
shares, and `k ≥ 2`. If it is correct and first-order probing secure, then it has at least one AND
gate.

The security notion is the notion of the bit-level gadget. The proof uses it for the output wires
only. For six output shares and `k = 2` the conclusion is false: see `Masking.affineB2A`. For `k = 1`
the two encodings are equal, and no AND gate is necessary. -/
theorem one_le_andCount_of_b2a (hI : 0 < nI) (hO : nO ≤ 5) (hk : 2 ≤ k)
    (c : MaskedCircuit boolSignature (Fin 1 × Fin k) (Fin 1 × Fin k) nI nO)
    (h : Implements (c.toGadget boolInterp).packWords (xorEncoding nI k)
      (addEncoding nO (BitVec k)) fun x => x)
    (hs : IsProbingSecure (c.toGadget boolInterp) (boolEncoding nI) 1) : 1 ≤ c.andCount := by
  by_contra hc
  have hc : c.andCount = 0 := by omega
  let G := c.toGadget boolInterp
  -- A point: all input shares and all random bits.
  let Z := (Fin 1 × Fin k → Fin nI → Bool) × (Fin c.randCount → Bool)
  let bit (b : ℕ) (hb : b < k) (z : Z) (j : Fin nO) : Bool := G.output z.1 z.2 (0, ⟨b, hb⟩) j
  let secret (b : ℕ) (hb : b < k) (z : Z) : Bool := (boolEncoding nI).decode (z.1 (0, ⟨b, hb⟩))
  let add (x y z : Z) : Z :=
    (fun p l => x.1 p l ^^ y.1 p l ^^ z.1 p l, fun q => x.2 q ^^ y.2 q ^^ z.2 q)
  have hbit (b hb x y z) : bit b hb (add x y z) = xor3 (bit b hb x) (bit b hb y) (bit b hb z) :=
    funext fun j => c.wire_xor_of_andCount_eq_zero hc (c.out (0, ⟨b, hb⟩) j) _ _ _ _ _ _
  have hsecret (b hb x y z) : secret b hb (add x y z) =
      (secret b hb x ^^ secret b hb y ^^ secret b hb z) := decode_xor _ _ _
  have sum (z : Z) : ∑ j, wordShares (G.output z.1 z.2) 0 j = xorSum (wordShares z.1 0) := by
    have h := h (wordShares z.1) z.2 0
    change ∑ j, wordShares (G.output (bitShares (wordShares z.1)) z.2) 0 j = _ at h
    rwa [bitShares_wordShares] at h
  have low (z : Z) : weight (bit 0 (by omega) z) % 2 = (secret 0 (by omega) z).toNat ∧
      (weight (bit 0 (by omega) z) / 2 + weight (bit 1 (by omega) z)) % 2 =
        (secret 1 (by omega) z).toNat := by
    have hl := low_bits_sum hk (wordShares (G.output z.1 z.2) 0)
    simp only [sum, getElem_xorSum_wordShares, getElem_wordShares] at hl
    exact ⟨hl.1.symm, hl.2.symm⟩
  -- One point for each secret bit.
  let pt (b : Bool) : Z := (fun _ l => if l = ⟨0, hI⟩ then b else false, fun _ => false)
  have hpt (b : Bool) (p : Fin 1 × Fin k) : (boolEncoding nI).decode ((pt b).1 p) = b :=
    boolEncoding_decode_single ⟨0, hI⟩ b
  refine absurd (six_le_of_affine_carry (bit 0 (by omega)) add (secret 0 (by omega)) (hbit 0 _)
    (fun z => (low z).1) (fun x y z => ?_) (z₀ := pt false) (z₁ := pt true) (hpt false _)
    (hpt true _) fun j => ?_) (by omega)
  · have hx := (low x).2
    have hy := (low y).2
    have hz := (low z).2
    have ha := (low (add x y z)).2
    have hw := weight_xor3 (bit 1 (by omega) x) (bit 1 (by omega) y) (bit 1 (by omega) z)
    rw [← hbit 1] at hw
    rw [hsecret 1] at ha
    have e (a b c : Bool) : (a.toNat + b.toNat + c.toNat + (a ^^ b ^^ c).toNat) % 2 = 0 := by
      cases a <;> cases b <;> cases c <;> rfl
    have e := e (secret 1 (by omega) x) (secret 1 (by omega) y) (secret 1 (by omega) z)
    omega
  · -- First-order security: the output bit takes the same values for the two secrets.
    let w := G.out (0, ⟨0, by omega⟩) j
    have hd := hs {w} (Finset.card_singleton _).le (fun _ => true) (fun _ => false)
    have : Nonempty (((i : Fin 1 × Fin k) → (boolEncoding nI).Sharing false) ×
        (Fin c.randCount → Bool)) := ⟨fun p => ⟨(pt false).1 p, hpt false p⟩, fun _ => false⟩
    obtain ⟨y, hy⟩ := hd.exists_apply_eq (fun p => ⟨(pt true).1 p, hpt true p⟩, fun _ => false)
    exact ⟨(fun p => (y.1 p).1, y.2), (y.1 _).2,
      congrFun hy ⟨w, Finset.mem_singleton_self _⟩⟩

/-! ### Six output shares: a secure conversion without AND gates -/

/-- The program of `Masking.affineB2A`. Input zero is the low bit of the word. Input one is the high
bit. -/
def affineB2ABody : BuildM boolSignature (2 * 2 + 2) (List (List WireId)) := do
  let x₀ := shareId 2 0 0
  let x₁ := shareId 2 0 1
  let y₀ := shareId 2 1 0
  let y₁ := shareId 2 1 1
  let r ← freshRand (randId 2 2 0)
  let s ← freshRand (randId 2 2 0)
  let m ← Bit.xor r s
  let u₀ ← Bit.xor x₀ r
  let u₁ ← Bit.xor x₀ m
  let u₂ ← Bit.xor x₀ s
  let a₀ ← Bit.xor u₀ x₁
  let a₁ ← Bit.xor u₁ x₁
  let a₂ ← Bit.xor u₂ x₁
  let b₀ ← Bit.xor x₀ y₀
  let b₁ ← Bit.xor x₁ y₁
  let z ← Bit.const false
  pure [[a₀, r, a₁, m, a₂, s], [b₀, b₁, z, z, z, z]]

/-- A conversion of 2-bit words from two Boolean shares to six arithmetic shares. It has no AND
gate and two random bits `r`, `s`.

Let `x` be the low bit of the secret. The low bits of the output shares are `x ⊕ r`, `r`,
`x ⊕ r ⊕ s`, `r ⊕ s`, `x ⊕ s`, `s`. If `x = 0`, then the number of ones is zero or four. If `x = 1`,
then the number of ones is three. Thus the carry into bit one is `x`, which is an affine function.
The high bits of the output shares remove this carry. -/
def affineB2A : MaskedCircuit boolSignature (Fin 1 × Fin 2) (Fin 1 × Fin 2) 2 6 :=
  let c := MaskedCircuit.build 2 2 6 2 2 affineB2ABody
  { inputCount := c.inputCount
    randCount := c.randCount
    size := c.size
    program := c.program
    src := fun a => (c.src a).map (fun p => ((0, p.1), p.2)) id
    out := fun p j => c.out p.2 j }

/-- The conversion has no AND gate. -/
theorem affineB2A_andCount : affineB2A.andCount = 0 := rfl

/-- The conversion has ten gates. -/
theorem affineB2A_size : affineB2A.size = 10 := rfl

/-- Each output share of the conversion is a wire of its program. -/
theorem affineB2A_wellFormed : affineB2A.WellFormed := by
  rintro ⟨i, b⟩ j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  fin_cases b <;> fin_cases j <;> rfl

/-- The conversion is correct. -/
theorem affineB2A_implements :
    Implements (affineB2A.toGadget boolInterp).packWords (xorEncoding 2 2)
      (addEncoding 6 (BitVec 2)) fun x => x := by
  intro x r q
  obtain rfl : q = 0 := Subsingleton.elim _ _
  let G := affineB2A.toGadget boolInterp
  let X := bitShares x
  let r₀ : Bool := r (0 : Fin 2)
  let r₁ : Bool := r (1 : Fin 2)
  have h₀ : (fun j => G.output X r (0, 0) j) =
      ![X (0, 0) 0 ^^ r₀ ^^ X (0, 0) 1, r₀, X (0, 0) 0 ^^ (r₀ ^^ r₁) ^^ X (0, 0) 1, r₀ ^^ r₁,
        X (0, 0) 0 ^^ r₁ ^^ X (0, 0) 1, r₁] := by
    funext j
    fin_cases j <;> rfl
  have h₁ : (fun j => G.output X r (0, 1) j) =
      ![X (0, 0) 0 ^^ X (0, 1) 0, X (0, 0) 1 ^^ X (0, 1) 1, false, false, false, false] := by
    funext j
    fin_cases j <;> rfl
  have hl := low_bits_sum le_rfl (wordShares (G.output X r) 0)
  have e₀ : (fun l => (wordShares (G.output X r) 0 l)[0]) = fun j => G.output X r (0, 0) j :=
    funext fun l => getElem_wordShares _ 0 l 0 (by decide)
  have e₁ : (fun l => (wordShares (G.output X r) 0 l)[1]) = fun j => G.output X r (0, 1) j :=
    funext fun l => getElem_wordShares _ 0 l 1 (by decide)
  rw [e₀, e₁, h₀, h₁] at hl
  change ∑ j, wordShares (G.output X r) 0 j = xorSum (x 0)
  have hx : x = wordShares X := (wordShares_bitShares x).symm
  rw [hx]
  have e : ∀ a b c d r s : Bool,
      (weight ![a ^^ r ^^ b, r, a ^^ (r ^^ s) ^^ b, r ^^ s, a ^^ s ^^ b, s] % 2 =
        (a ^^ (b ^^ false)).toNat) ∧
      ((weight ![a ^^ r ^^ b, r, a ^^ (r ^^ s) ^^ b, r ^^ s, a ^^ s ^^ b, s] / 2 +
        weight ![a ^^ c, b ^^ d, false, false, false, false]) % 2 =
          (c ^^ (d ^^ false)).toNat) := by
    decide
  obtain ⟨e₀, e₁⟩ := e (X (0, 0) 0) (X (0, 0) 1) (X (0, 1) 0) (X (0, 1) 1) r₀ r₁
  have inj : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
  ext b hb
  rw [getElem_xorSum_wordShares]
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · exact inj _ _ (hl.1.trans e₀)
  · exact inj _ _ (hl.2.trans e₁)

/-- A set with at most one share of each input is sufficient for a simulation of `obs`. -/
private def OneShare (obs : (Fin 1 × Fin 2 → Fin 2 → Bool) → (Fin 2 → Bool) → Bool) : Prop :=
  ∃ S : Fin 1 × Fin 2 → Finset (Fin 2), (∀ i, (S i).card ≤ 1) ∧ Simulatable obs S

/-- An observation that uses one share index. -/
private theorem oneShare_share (i : Fin 2)
    (f : (Fin 1 × Fin 2 → Bool) → (Fin 2 → Bool) → Bool) :
    OneShare fun x r => f (fun p => x p i) r :=
  ⟨fun _ => {i}, fun _ => (Finset.card_singleton _).le, simulatable_of_pointwise fun _ _ hx r =>
    congrArg (f · r) (funext fun p => hx p i (Finset.mem_singleton_self i))⟩

/-- The low bit of the secret with a mask. -/
private theorem oneShare_masked (m : (Fin 2 → Bool) → Bool)
    (hm : ∀ a b : Bool, IsUniform fun r : Fin 2 → Bool => a ^^ m r ^^ b) :
    OneShare fun x r => x (0, 0) 0 ^^ m r ^^ x (0, 0) 1 :=
  ⟨fun _ => ∅, fun _ => Nat.zero_le _, simulatable_empty_of_isUniform fun _ => hm _ _⟩

private theorem affineB2A_input (i : Fin 6) :
    OneShare ((affineB2A.toGadget boolInterp).wire (some (.input i))) := by
  fin_cases i
  · exact oneShare_share 0 fun x _ => x (0, 0)
  · exact oneShare_share 1 fun x _ => x (0, 0)
  · exact oneShare_share 0 fun x _ => x (0, 1)
  · exact oneShare_share 1 fun x _ => x (0, 1)
  · exact oneShare_share 0 fun _ r => r 0
  · exact oneShare_share 0 fun _ r => r 1

private theorem affineB2A_masked₀ :
    OneShare ((affineB2A.toGadget boolInterp).wire (some (.gate (4 : Fin 10)))) :=
  oneShare_masked (fun r => r 0) (by decide)

private theorem affineB2A_masked₁ :
    OneShare ((affineB2A.toGadget boolInterp).wire (some (.gate (5 : Fin 10)))) :=
  oneShare_masked (fun r => r 0 ^^ r 1) (by decide)

private theorem affineB2A_masked₂ :
    OneShare ((affineB2A.toGadget boolInterp).wire (some (.gate (6 : Fin 10)))) :=
  oneShare_masked (fun r => r 1) (by decide)

private theorem affineB2A_gate (j : Fin 10) :
    OneShare ((affineB2A.toGadget boolInterp).wire (some (.gate j))) := by
  fin_cases j
  · exact oneShare_share 0 fun _ r => r 0 ^^ r 1
  · exact oneShare_share 0 fun x r => x (0, 0) ^^ r 0
  · exact oneShare_share 0 fun x r => x (0, 0) ^^ (r 0 ^^ r 1)
  · exact oneShare_share 0 fun x r => x (0, 0) ^^ r 1
  · exact affineB2A_masked₀
  · exact affineB2A_masked₁
  · exact affineB2A_masked₂
  · exact oneShare_share 0 fun x _ => x (0, 0) ^^ x (0, 1)
  · exact oneShare_share 1 fun x _ => x (0, 0) ^^ x (0, 1)
  · exact oneShare_share 0 fun _ _ => false

/-- **The conversion without AND gates is first-order probing secure.** Thus the conclusion of
`Masking.one_le_andCount_of_b2a` is false for six output shares and `k = 2`. -/
theorem affineB2A_isProbingSecure :
    IsProbingSecure (affineB2A.toGadget boolInterp) (boolEncoding 2) 1 := by
  apply isProbingSecure_one_of_wire
  intro w s s'
  have h : OneShare ((affineB2A.toGadget boolInterp).wire w) := by
    rcases w with _ | (i | j)
    · exact oneShare_share 0 fun _ _ => false
    · exact affineB2A_input i
    · exact affineB2A_gate j
  obtain ⟨S, hS, hw⟩ := h
  exact (hw.joint_sharing hS (boolEncoding_isPrivate 1) s s').comp Prod.snd

end Masking
