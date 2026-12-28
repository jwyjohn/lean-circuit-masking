/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.Refresh4.MulX

/-!
# The random words of the refresh gadget with three random words

The refresh gadget `Masking.wideRefresh` computes four masks from three random words `g`, `r`, `h`.
For words of `k ≥ 3` bits, this file proves the condition of the criterion for these masks
(`Masking.wide_masksIndependent`). For `k < 3` the condition is not proved here.

Each word is a combination of `g`, `r`, and `h` with polynomials in `X` as coefficients.
Thus each identity is an identity of polynomials over `GF(2)`. The kernel examines it with
`decide` on the lists of coefficients.

For a generic word `w`, the proof uses the identity `(X ^ 2 + 1) * w = ∑ i, A i * t i`:

| Word | `A 0` | `A 1` | `A 2` | `A 3` |
| --- | --- | --- | --- | --- |
| `g` | `0` | `X` | `1` | `X^2` |
| `h` | `0` | `X^2 + 1` | `X + 1` | `X^3 + X^2` |
| `u` | `X` | `X^2 + X` | `X + 1` | `X^3 + X^2` |
| `y` | `X^2` | `X^3 + X^2 + X` | `X^2 + X + 1` | `X^4 + X^3 + X^2` |
| `e` | `1` | `X^2` | `X` | `X^3` |

Each difference of two entries of one row is a product of `X`, `X + 1`, and `X ^ 2 + X + 1`. Thus the
multiplication by this difference is surjective for `k ≥ 3` (`Masking.polyX_surjective`). The other
four words `r`, `f`, `t2`, and `t3` are vertex words (`Masking.IsVertexWord`).
-/

@[expose] public section

namespace Masking

variable {k : ℕ}

/-- The names of the words that do not use the shares. Each other word of the gadget that does not
use the shares is a function of one of these words. -/
inductive WideWord where
  /-- The first random word. -/
  | g
  /-- The third random word. -/
  | h
  /-- `u = M r ⊕ g ⊕ M g`. -/
  | u
  /-- `y = M u ⊕ g`. -/
  | y
  /-- `e = M g ⊕ r`. -/
  | e
  /-- The second random word. -/
  | r
  /-- `f = g ⊕ M g ⊕ h`. -/
  | f
  /-- The mask of the output share 2. -/
  | t2
  /-- The mask of the output share 3. -/
  | t3

/-- The values of the words. -/
def wideWord : WideWord → (Fin 3 → BitVec k) → BitVec k
  | .g, r => r 0
  | .h, r => r 2
  | .u, r => mulX (r 1) ^^^ (r 0 ^^^ mulX (r 0))
  | .y, r => mulX (mulX (r 1) ^^^ (r 0 ^^^ mulX (r 0))) ^^^ r 0
  | .e, r => mulX (r 0) ^^^ r 1
  | .r, r => r 1
  | .f, r => (r 0 ^^^ mulX (r 0)) ^^^ r 2
  | .t2, r => (mulX (mulX (r 1) ^^^ (r 0 ^^^ mulX (r 0))) ^^^ r 0) ^^^ mulX (r 2)
  | .t3, r => (mulX (r 0) ^^^ r 1) ^^^ r 2

/-- The masks of the output shares. -/
def wideMask (i : Fin 4) (r : Fin 3 → BitVec k) : BitVec k :=
  match i with
  | 0 => r 1 ^^^ mulX (mulX (r 1))
  | 1 => wideWord .f r ^^^ mulX (wideWord .f r)
  | 2 => wideWord .t2 r
  | 3 => wideWord .t3 r

/-- The words are XOR-linear in the random words. -/
theorem wideWord_xor (a : WideWord) (r r' : Fin 3 → BitVec k) :
    wideWord a (fun q => r q ^^^ r' q) = wideWord a r ^^^ wideWord a r' := by
  cases a <;> simp only [wideWord, mulX_xor] <;> ac_rfl

/-- The masks are XOR-linear in the random words. -/
theorem wideMask_xor (i : Fin 4) (r r' : Fin 3 → BitVec k) :
    wideMask i (fun q => r q ^^^ r' q) = wideMask i r ^^^ wideMask i r' := by
  match i with
  | 0 => simp only [wideMask, mulX_xor]; ac_rfl
  | 1 => simp only [wideMask, wideWord_xor, mulX_xor]; ac_rfl
  | 2 => exact wideWord_xor .t2 r r'
  | 3 => exact wideWord_xor .t3 r r'

/-! ### The coefficients -/

/-- The polynomial `X ^ 2 + 1`. -/
private def denom : List Bool := [true, false, true, false, false]

/-- The coefficients of the masks for the random words `g`, `r`, `h`. -/
private def maskCoef : Fin 4 → Fin 3 → List Bool :=
  ![![[], [true, false, true], []],
    ![[true, false, true], [], [true, true]],
    ![[true, true, true], [false, false, true], [false, true]],
    ![[false, true], [true], [true]]]

private theorem mulX_zero' : mulX (0#k) = 0#k := mulX_zero

private theorem wideMask_eq (i : Fin 4) (r : Fin 3 → BitVec k) :
    wideMask i r = linX (maskCoef i) r := by
  match i with
  | 0 => simp [wideMask, linX, maskCoef, polyX, mulX_zero']
  | 1 =>
    simp [wideMask, wideWord, linX, maskCoef, polyX, mulX_zero', mulX_xor,
      BitVec.xor_assoc, BitVec.xor_comm, xorWord_left_comm, xorWord_cancel_left]
  | 2 =>
    simp [wideMask, wideWord, linX, maskCoef, polyX, mulX_zero', mulX_xor,
      BitVec.xor_assoc, BitVec.xor_comm]
  | 3 =>
    simp [wideMask, wideWord, linX, maskCoef, polyX, mulX_zero', BitVec.xor_assoc]

/-- The XOR of the four masks is zero. -/
theorem xorSum_wideMask (r : Fin 3 → BitVec k) : xorSum (fun i => wideMask i r) = 0 := by
  rw [xorSum_four]
  simp only [wideMask_eq, linX_add]
  exact linX_eq_zero (by decide) r

/-- The masks take each value with the XOR zero. -/
private theorem wideMask_surj (hk : 3 ≤ k) (d : Fin 4 → BitVec k) (hd : xorSum d = 0) :
    ∃ δ : Fin 3 → BitVec k, ∀ i, wideMask i δ = d i := by
  -- Three of the masks determine the random words.
  let φ : (Fin 3 → BitVec k) → Fin 3 → BitVec k :=
    fun r => ![wideMask 0 r, wideMask 1 r, wideMask 3 r]
  have unit {p : List Bool} (hp : p ∈ unitPolys) {v : BitVec k} (h : polyX p v = 0) : v = 0 :=
    polyX_eq_zero hk hp h
  have ker : ∀ r : Fin 3 → BitVec k, wideMask 0 r = 0 → wideMask 1 r = 0 → wideMask 3 r = 0 →
      ∀ q, r q = 0 := by
    intro r h0 h1 h3
    have e1 : r 1 = 0 := unit (p := [true, false, true, false, false]) (by decide) (by
      refine Eq.trans ?_ h0
      simp [polyX, wideMask, mulX_zero'])
    have ef : wideWord .f r = 0 := unit (p := [true, true, false, false, false]) (by decide) (by
      refine Eq.trans ?_ h1
      simp [polyX, wideMask, mulX_zero'])
    have h3 : (mulX (r 0) ^^^ r 1) ^^^ r 2 = 0 := h3
    have ef' : (r 0 ^^^ mulX (r 0)) ^^^ r 2 = 0 := ef
    have e0 : r 0 = 0 := by
      have : ((r 0 ^^^ mulX (r 0)) ^^^ r 2) ^^^ ((mulX (r 0) ^^^ r 1) ^^^ r 2) = r 0 ^^^ r 1 := by
        simp [BitVec.xor_assoc, BitVec.xor_comm, xorWord_left_comm, xorWord_cancel_left]
      rw [ef', h3, e1] at this
      simpa using this.symm
    have e2 : r 2 = 0 := by
      rw [e0, mulX_zero] at ef'
      simpa using ef'
    intro q
    match q with
    | 0 => exact e0
    | 1 => exact e1
    | 2 => exact e2
  have inj : Function.Injective φ := by
    intro r r' h
    have eq : ∀ i, wideMask i r = wideMask i r' →
        wideMask i (fun q => r q ^^^ r' q) = 0 := fun i e => by
      rw [wideMask_xor, e]
      exact BitVec.xor_self
    funext q
    exact BitVec.xor_eq_zero_iff.mp (ker (fun q => r q ^^^ r' q) (eq 0 (congrFun h 0))
      (eq 1 (congrFun h 1)) (eq 3 (congrFun h 2)) q)
  obtain ⟨δ, hδ⟩ := (Finite.injective_iff_surjective.mp inj) ![d 0, d 1, d 3]
  have h0 : wideMask 0 δ = d 0 := congrFun hδ 0
  have h1 : wideMask 1 δ = d 1 := congrFun hδ 1
  have h3 : wideMask 3 δ = d 3 := congrFun hδ 2
  have hs := (xorSum_wideMask δ).trans hd.symm
  rw [xorSum_four, xorSum_four, h0, h1, h3] at hs
  have h2 : wideMask 2 δ = d 2 :=
    (BitVec.xor_left_inj _).mp ((BitVec.xor_right_inj _).mp ((BitVec.xor_right_inj _).mp hs))
  exact ⟨δ, fun i => by
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3⟩

/-- A word is generic if the table `A` gives it from the masks. The word has the coefficients
`c`. -/
private theorem generic_of_coef (hk : 3 ≤ k) (l : (Fin 3 → BitVec k) → BitVec k)
    (c : Fin 3 → List Bool) (hl : ∀ r, l r = linX c r)
    (A : Fin 4 → List Bool) (hlen : ∀ p q, (A p).length = (A q).length)
    (hA : ∀ p q, p ≠ q → List.zipWith xor (A p) (A q) ∈ unitPolys)
    (h : ∀ j, (addP (mulP denom (c j)) (addP (mulP (A 0) (maskCoef 0 j))
      (addP (mulP (A 1) (maskCoef 1 j)) (addP (mulP (A 2) (maskCoef 2 j))
        (mulP (A 3) (maskCoef 3 j)))))).all (!·) = true) : IsGenericWord wideMask l := by
  refine ⟨polyX denom, fun i => polyX (A i), fun v hv => polyX_eq_zero hk (by decide) hv,
    fun i => polyX_xor (A i), fun p q hpq => ?_, fun r => ?_⟩
  · have e : (fun v : BitVec k => polyX (A p) v ^^^ polyX (A q) v) =
        polyX (List.zipWith xor (A p) (A q)) := funext fun v => polyX_add _ _ (hlen p q) v
    rw [e]
    exact polyX_surjective hk (hA p q hpq)
  · refine BitVec.xor_eq_zero_iff.mp ?_
    rw [xorSum_four]
    simp only [hl, wideMask_eq, polyX_linX, linX_add]
    exact linX_eq_zero h r

private theorem wideWord_type (hk : 3 ≤ k) (b : WideWord) :
    IsVertexWord (k := k) wideMask (wideWord b) ∨ IsGenericWord (k := k) wideMask (wideWord b) := by
  cases b with
  | g =>
    refine .inr (generic_of_coef hk _ ![[true], [], []] (fun r => ?_)
      ![[false, false, false, false, false], [false, true, false, false, false],
        [true, false, false, false, false], [false, false, true, false, false]]
      (by decide) (by decide) (by decide))
    simp [wideWord, linX, polyX, mulX_zero']
  | h =>
    refine .inr (generic_of_coef hk _ ![[], [], [true]] (fun r => ?_)
      ![[false, false, false, false, false], [true, false, true, false, false],
        [true, true, false, false, false], [false, false, true, true, false]]
      (by decide) (by decide) (by decide))
    simp [wideWord, linX, polyX, mulX_zero']
  | u =>
    refine .inr (generic_of_coef hk _ ![[true, true], [false, true], []] (fun r => ?_)
      ![[false, true, false, false, false], [false, true, true, false, false],
        [true, true, false, false, false], [false, false, true, true, false]]
      (by decide) (by decide) (by decide))
    simp [wideWord, linX, polyX, mulX_zero', BitVec.xor_comm]
  | y =>
    refine .inr (generic_of_coef hk _ ![[true, true, true], [false, false, true], []] (fun r => ?_)
      ![[false, false, true, false, false], [false, true, true, true, false],
        [true, true, true, false, false], [false, false, true, true, true]]
      (by decide) (by decide) (by decide))
    simp [wideWord, linX, polyX, mulX_zero', mulX_xor, BitVec.xor_assoc, BitVec.xor_comm]
  | e =>
    refine .inr (generic_of_coef hk _ ![[false, true], [true], []] (fun r => ?_)
      ![[true, false, false, false, false], [false, false, true, false, false],
        [false, true, false, false, false], [false, false, false, true, false]]
      (by decide) (by decide) (by decide))
    simp [wideWord, linX, polyX, mulX_zero']
  | r =>
    refine .inl ⟨0, fun δ h => ?_⟩
    refine polyX_eq_zero hk (p := [true, false, true, false, false]) (by decide) ?_
    refine Eq.trans ?_ h
    simp [polyX, wideMask, wideWord, mulX_zero']
  | f =>
    refine .inl ⟨1, fun δ h => ?_⟩
    refine polyX_eq_zero hk (p := [true, true, false, false, false]) (by decide) ?_
    refine Eq.trans ?_ h
    simp [polyX, wideMask, mulX_zero']
  | t2 => exact .inl ⟨2, fun _ h => h⟩
  | t3 => exact .inl ⟨3, fun _ h => h⟩

/-- **The words of the refresh gadget satisfy the criterion** for words of three or more bits. -/
theorem wide_masksIndependent (hk : 3 ≤ k) :
    MasksIndependent (k := k) wideMask wideWord 3 :=
  masksIndependent_four wideMask_xor wideWord_xor (wideMask_surj hk) (wideWord_type hk)

end Masking
