/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Security.Relations
public import Masking.Circuit.Basis
public import Masking.Circuit.Masked

/-!
# The randomness of a strongly non-interfering conversion

Let a correct gadget have `n + 1` output shares, and let it be `n`-SNI. Then each `n` output shares
of one output are uniform and independent, for each fixed input. Thus the number of the random values
is a multiple of `|V| ^ n`, if the random space is finite and uniform.

The gadget can be a refresh or a conversion between Boolean masking and arithmetic masking. The proof
uses the output encoding only through one property: the secret and all shares but one fix the last
share (`Masking.MixedPINI.FixesShare`).

For two shares of `k` bits the result is: `2 ^ k` divides the number of the random values. Thus such a
gadget needs at least `k` independent uniform random bits.

## The idea of the proof

Let `N x j y` be the number of random values for which the output shares agree with `y` at all indices
that are not `j`.

* `N x j y` does not depend on `x`, because the gadget is `n`-SNI.
* `N x j y` does not depend on the entry `y j`, by definition.
* If the input `x` gives the secret of `y`, then `N x j y` is the number of random values that give
  exactly the output sharing `y`. This number does not depend on `j`.

Each `y` has such an input. Thus `N x j y` does not depend on `j`, and then it does not depend on any
entry of `y`.

## Main statements

* `Masking.MixedPINI.isUniform_outputs_of_isSNI`: each `n` output shares are uniform.
* `Masking.MixedPINI.card_pow_dvd_card_of_isSNI`: `|V| ^ n` divides `|R|`.
* `Masking.MixedPINI.two_pow_dvd_card_of_isSNI_b2a`,
  `Masking.MixedPINI.two_pow_dvd_card_of_isSNI_a2b`: the conversions with `n + 1` output shares.
* `Masking.MixedPINI.le_bits_of_isSNI_b2a`, `Masking.MixedPINI.le_bits_of_isSNI_a2b`: such a
  conversion needs at least `k * n` random bits.
* `Masking.MixedPINI.le_randCount_of_isSNI_b2a`, `Masking.MixedPINI.le_randCount_of_isSNI_a2b`: such a
  circuit on `k`-bit words, `1 ≤ k`, has at least `n` random words.

The research note `docs/research/04-lower-bounds-and-complexity.md`, Section 2.2, has the same
argument for a refresh, on paper.
-/

@[expose] public section

namespace Masking

namespace MixedPINI

open Cslib.Circuits

/-! ### The property of the output encoding -/

/-- The secret and all shares but the share `j` fix the share `j`, for each `j`. -/
def FixesShare {n : ℕ} {V : Type*} (enc : Encoding n V) : Prop :=
  ∀ (j : Fin n) (y y' : Fin n → V), enc.decode y = enc.decode y' → (∀ i, i ≠ j → y i = y' i) →
    y = y'

/-- Arithmetic masking has the property. -/
theorem addEncoding_fixesShare (n : ℕ) (V : Type*) [AddCommGroup V] :
    FixesShare (addEncoding n V) := by
  intro j y y' h hy
  have hj : y j = y' j := by
    change ∑ i, y i = ∑ i, y' i at h
    rw [← Finset.add_sum_erase _ y (Finset.mem_univ j),
      ← Finset.add_sum_erase _ y' (Finset.mem_univ j),
      Finset.sum_congr rfl fun i hi => hy i (Finset.ne_of_mem_erase hi)] at h
    exact add_right_cancel h
  funext i
  by_cases hi : i = j
  · rw [hi, hj]
  · exact hy i hi

private theorem xorSum_eq_of_single {n k : ℕ} (j : Fin n) (y : Fin n → BitVec k)
    (hy : ∀ i, i ≠ j → y i = 0) : xorSum y = y j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    have zero (m : ℕ) : xorSum (fun _ : Fin m => (0 : BitVec k)) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [xorSum_succ, ih]; simp
    rw [xorSum_succ]
    cases j using Fin.cases with
    | zero =>
      rw [show (fun i : Fin n => y i.succ) = fun _ => 0 from
        funext fun i => hy _ (Fin.succ_ne_zero i), zero]
      simp
    | succ j =>
      rw [ih j (fun i => y i.succ) fun i hi => hy _ fun h => hi (Fin.succ_injective _ h),
        hy 0 (Fin.succ_ne_zero j).symm]
      simp

/-- Boolean masking has the property. -/
theorem xorEncoding_fixesShare (n k : ℕ) : FixesShare (xorEncoding n k) := by
  intro j y y' h hy
  have hj : y j ^^^ y' j = 0 := by
    rw [← xorSum_eq_of_single j (fun i => y i ^^^ y' i)
      (fun i hi => by rw [hy i hi]; exact BitVec.xor_self), xorSum_xor]
    change xorSum y = xorSum y' at h
    rw [h]
    exact BitVec.xor_self
  funext i
  by_cases hi : i = j
  · rw [hi]
    exact BitVec.xor_eq_zero_iff.mp hj
  · exact hy i hi

/-! ### The output shares are uniform -/

section

variable {ι κ : Type*} {nI n : ℕ} {V R W : Type*}
variable [Fintype R] [DecidableEq V]

/-- The number of random values for which the output shares agree with `y` at all indices that are
not `j`. -/
private def partCount (G : Gadget ι κ nI (n + 1) V R W) (l : κ) (x : ι → Fin nI → V)
    (j : Fin (n + 1)) (y : Fin (n + 1) → V) : ℕ :=
  count (fun r (i : {i // i ≠ j}) => G.output x r l i.1) fun i => y i.1

private theorem partCount_congr (G : Gadget ι κ nI (n + 1) V R W) (l : κ) (x : ι → Fin nI → V)
    (j : Fin (n + 1)) {y y' : Fin (n + 1) → V} (h : ∀ i, i ≠ j → y i = y' i) :
    partCount G l x j y = partCount G l x j y' := by
  unfold partCount
  rw [show (fun i : {i // i ≠ j} => y i.1) = fun i => y' i.1 from funext fun i => h i.1 i.2]

/-- By strong non-interference, the number does not depend on the input. -/
private theorem partCount_input [DecidableEq W] {G : Gadget ι κ nI (n + 1) V R W} (h : IsSNI G n)
    (l : κ) (x x' : ι → Fin nI → V) (j : Fin (n + 1)) (y : Fin (n + 1) → V) :
    partCount G l x j y = partCount G l x' j y := by
  let O : Finset (κ × Fin (n + 1)) :=
    (Finset.univ.erase j).map ⟨fun i => (l, i), fun _ _ h => (Prod.mk.inj h).2⟩
  have hO : O.card ≤ n := by simp [O]
  have mem (i : {i // i ≠ j}) : G.out l i.1 ∈ G.outWires O :=
    Finset.mem_image.mpr ⟨(l, i.1), Finset.mem_map.mpr
      ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩, rfl⟩
  have hs := (h.simulatable_outputs O hO).comp
    fun o (i : {i // i ≠ j}) => o ⟨G.out l i.1, mem i⟩
  exact (hs x x' fun _ _ hi => absurd hi (Finset.notMem_empty _)).count_eq _

/-- If the input gives the secret of `y`, the number counts the output sharing `y`. -/
private theorem partCount_full {G : Gadget ι κ nI (n + 1) V R W} {encI : Encoding nI V}
    {encO : Encoding (n + 1) V} {f : (ι → V) → κ → V} (hG : Implements G encI encO f)
    (henc : FixesShare encO) (l : κ) (x : ι → Fin nI → V) (j : Fin (n + 1)) (y : Fin (n + 1) → V)
    (hy : encO.decode y = f (fun i => encI.decode (x i)) l) :
    partCount G l x j y = count (fun r => G.output x r l) y := by
  unfold partCount count
  refine congrArg Finset.card (Finset.filter_congr fun r _ => ⟨fun h => ?_, fun h => ?_⟩)
  · exact henc j _ _ ((hG x r l).trans hy.symm) fun i hi => congrFun h ⟨i, hi⟩
  · exact funext fun i => congrFun h i.1

/-- The number does not depend on `y`. -/
private theorem partCount_const [DecidableEq W] {G : Gadget ι κ nI (n + 1) V R W}
    {encI : Encoding nI V} {encO : Encoding (n + 1) V} {f : (ι → V) → κ → V}
    (hG : Implements G encI encO f) (henc : FixesShare encO) (hI : encI.IsSurjective) {l : κ}
    (hf : Function.Surjective fun s => f s l) (h : IsSNI G n) (x : ι → Fin nI → V)
    (j : Fin (n + 1)) (y y' : Fin (n + 1) → V) : partCount G l x j y = partCount G l x j y' := by
  have swap (z : Fin (n + 1) → V) (j j' : Fin (n + 1)) :
      partCount G l x j z = partCount G l x j' z := by
    obtain ⟨s, hs⟩ := hf (encO.decode z)
    choose x₀ hx₀ using fun i => hI (s i)
    have hz : encO.decode z = f (fun i => encI.decode (x₀ i)) l := by
      rw [show (fun i => encI.decode (x₀ i)) = s from funext hx₀]
      exact hs.symm
    rw [partCount_input h l x x₀, partCount_input h l x x₀,
      partCount_full hG henc l x₀ j z hz, partCount_full hG henc l x₀ j' z hz]
  have step (z z' : Fin (n + 1) → V) (j' : Fin (n + 1)) (hz : ∀ i, i ≠ j' → z i = z' i) :
      partCount G l x j z = partCount G l x j z' :=
    (swap z j j').trans ((partCount_congr G l x j' hz).trans (swap z' j' j))
  have all (S : Finset (Fin (n + 1))) :
      partCount G l x j (S.piecewise y' y) = partCount G l x j y := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i S _ ih =>
      exact (step _ _ i fun m hm => Finset.piecewise_insert_of_ne _ _ _ hm).trans ih
  rw [← all Finset.univ, Finset.piecewise_univ]

/-- Let a correct gadget have `n + 1` output shares, and let it be `n`-SNI. Let the result `f s l` have
each value for some input secrets `s`. Then the output shares of the output `l` at all indices but `j`
are uniform and independent, for each fixed input. -/
theorem isUniform_outputs_of_isSNI [DecidableEq W] [Fintype V] [Nonempty V]
    {G : Gadget ι κ nI (n + 1) V R W} {encI : Encoding nI V} {encO : Encoding (n + 1) V}
    {f : (ι → V) → κ → V} (hG : Implements G encI encO f) (henc : FixesShare encO)
    (hI : encI.IsSurjective) {l : κ} (hf : Function.Surjective fun s => f s l) (h : IsSNI G n)
    (x : ι → Fin nI → V) (j : Fin (n + 1)) :
    IsUniform fun r (i : {i // i ≠ j}) => G.output x r l i.1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro v
  let ext (w : {i // i ≠ j} → V) (i : Fin (n + 1)) : V := if hi : i ≠ j then w ⟨i, hi⟩ else v₀
  have hext (w : {i // i ≠ j} → V) : (fun i : {i // i ≠ j} => ext w i.1) = w := by
    funext i
    exact dite_eq_left i.2
  have all (w : {i // i ≠ j} → V) :
      count (fun r (i : {i // i ≠ j}) => G.output x r l i.1) w =
        count (fun r (i : {i // i ≠ j}) => G.output x r l i.1) v := by
    have e := partCount_const hG henc hI hf h x j (ext w) (ext v)
    unfold partCount at e
    rwa [hext, hext] at e
  rw [← sum_count fun r (i : {i // i ≠ j}) => G.output x r l i.1,
    Finset.sum_congr rfl fun w _ => all w, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.mul_comm]

/-- Let a correct gadget have `n + 1` output shares, and let it be `n`-SNI. Then `|V| ^ n` divides the
number of the random values. -/
theorem card_pow_dvd_card_of_isSNI [DecidableEq W] [Fintype V] [Nonempty V]
    {G : Gadget ι κ nI (n + 1) V R W} {encI : Encoding nI V} {encO : Encoding (n + 1) V}
    {f : (ι → V) → κ → V} (hG : Implements G encI encO f) (henc : FixesShare encO)
    (hI : encI.IsSurjective) {l : κ} (hf : Function.Surjective fun s => f s l) (h : IsSNI G n) :
    Fintype.card V ^ n ∣ Fintype.card R := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty V := ⟨v₀⟩
  have hu := isUniform_outputs_of_isSNI hG henc hI hf h (fun _ _ => v₀) 0 fun _ => v₀
  rw [Fintype.card_fun, show Fintype.card {i : Fin (n + 1) // i ≠ 0} = n by
    simp [Fintype.card_subtype_compl]] at hu
  exact Dvd.intro_left _ hu

end

/-! ### Conversions -/

section Conversions

variable {n nI k : ℕ} {R W : Type*} [Fintype R] [DecidableEq W]

private theorem card_word (k : ℕ) : Fintype.card (BitVec k) = 2 ^ k := by
  rw [Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin]

/-- A correct Boolean to arithmetic conversion with `n + 1` output shares of `k` bits that is `n`-SNI:
the number of the random values is a multiple of `(2 ^ k) ^ n`. For two shares, `2 ^ k` divides this
number. -/
theorem two_pow_dvd_card_of_isSNI_b2a
    {G : Gadget (Fin 1) (Fin 1) (nI + 1) (n + 1) (BitVec k) R W}
    (hG : Implements G (xorEncoding (nI + 1) k) (addEncoding (n + 1) (BitVec k)) fun s => s)
    (h : IsSNI G n) : (2 ^ k) ^ n ∣ Fintype.card R := by
  rw [← card_word k]
  exact card_pow_dvd_card_of_isSNI hG (addEncoding_fixesShare _ _) (xorEncoding_isSurjective nI k)
    (l := 0) (fun v => ⟨fun _ => v, rfl⟩) h

/-- A correct arithmetic to Boolean conversion with `n + 1` output shares of `k` bits that is `n`-SNI:
the number of the random values is a multiple of `(2 ^ k) ^ n`. For two shares, `2 ^ k` divides this
number. -/
theorem two_pow_dvd_card_of_isSNI_a2b
    {G : Gadget (Fin 1) (Fin 1) (nI + 1) (n + 1) (BitVec k) R W}
    (hG : Implements G (addEncoding (nI + 1) (BitVec k)) (xorEncoding (n + 1) k) fun s => s)
    (h : IsSNI G n) : (2 ^ k) ^ n ∣ Fintype.card R := by
  rw [← card_word k]
  exact card_pow_dvd_card_of_isSNI hG (xorEncoding_fixesShare _ _)
    (addEncoding_isSurjective nI (BitVec k)) (l := 0) (fun v => ⟨fun _ => v, rfl⟩) h

private theorem le_of_dvd_bits {b : ℕ} (h : (2 ^ k) ^ n ∣ Fintype.card (Fin b → Bool)) :
    k * n ≤ b := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← Nat.pow_mul] at h
  exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp h

/-- A correct `n`-SNI Boolean to arithmetic conversion with `n + 1` output shares of `k` bits and `b`
random bits has `k * n ≤ b`. The bits are independent and uniform. -/
theorem le_bits_of_isSNI_b2a {b : ℕ}
    {G : Gadget (Fin 1) (Fin 1) (nI + 1) (n + 1) (BitVec k) (Fin b → Bool) W}
    (hG : Implements G (xorEncoding (nI + 1) k) (addEncoding (n + 1) (BitVec k)) fun s => s)
    (h : IsSNI G n) : k * n ≤ b :=
  le_of_dvd_bits (two_pow_dvd_card_of_isSNI_b2a hG h)

/-- A correct `n`-SNI arithmetic to Boolean conversion with `n + 1` output shares of `k` bits and `b`
random bits has `k * n ≤ b`. The bits are independent and uniform. -/
theorem le_bits_of_isSNI_a2b {b : ℕ}
    {G : Gadget (Fin 1) (Fin 1) (nI + 1) (n + 1) (BitVec k) (Fin b → Bool) W}
    (hG : Implements G (addEncoding (nI + 1) (BitVec k)) (xorEncoding (n + 1) k) fun s => s)
    (h : IsSNI G n) : k * n ≤ b :=
  le_of_dvd_bits (two_pow_dvd_card_of_isSNI_a2b hG h)

private theorem le_of_dvd_words {c : ℕ} (hk : 1 ≤ k)
    (h : (2 ^ k) ^ n ∣ Fintype.card (Fin c → BitVec k)) : n ≤ c := by
  rw [Fintype.card_fun, card_word, Fintype.card_fin] at h
  exact (Nat.pow_dvd_pow_iff_le_right (Nat.one_lt_two_pow (by omega))).mp h

/-- A circuit for the Boolean to arithmetic conversion with `n + 1` output shares that is `n`-SNI has
at least `n` random words, for one or more bits. -/
theorem le_randCount_of_isSNI_b2a (hk : 1 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (nI + 1) (n + 1))
    (hc : Implements (c.toGadget (wordInterp k)) (xorEncoding (nI + 1) k)
      (addEncoding (n + 1) (BitVec k)) fun s => s) (h : IsSNI (c.toGadget (wordInterp k)) n) :
    n ≤ c.randCount :=
  le_of_dvd_words hk (two_pow_dvd_card_of_isSNI_b2a hc h)

/-- A circuit for the arithmetic to Boolean conversion with `n + 1` output shares that is `n`-SNI has
at least `n` random words, for one or more bits. -/
theorem le_randCount_of_isSNI_a2b (hk : 1 ≤ k)
    (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) (nI + 1) (n + 1))
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding (nI + 1) (BitVec k))
      (xorEncoding (n + 1) k) fun s => s) (h : IsSNI (c.toGadget (wordInterp k)) n) :
    n ≤ c.randCount :=
  le_of_dvd_words hk (two_pow_dvd_card_of_isSNI_a2b hc h)

end Conversions

end MixedPINI

end Masking
