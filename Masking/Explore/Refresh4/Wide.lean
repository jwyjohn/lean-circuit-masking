/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.Refresh4.WideWords
public import Masking.Explore.Refresh4.Precompute
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# A variant that permits the computation of the masks before the shares

This file gives a second refresh gadget with 4 Boolean shares and 3 random words of `k` bits.
The gadget is 3-SNI for each word size `k ≥ 3` (`Masking.wideRefresh_isSNI`).

The gadget `Masking.fourRefresh` is smaller (18 gates, not 43), and it is 3-SNI for `k = 2` also.
In both gadgets the value of each mask is a function of the random words. The difference is the
computation of the last mask. In `Masking.fourRefresh` this computation uses the input shares 1
and 2. In the gadget of this file, all gates before the last four gates use the random words only
(`Masking.wideRefresh_precomputesMasks`). Thus a device can compute the masks before it gets the
shares. For `k = 2` no 3-SNI refresh with three random words permits this
(`Masking.not_isSNI_of_precomputesMasks`).

## The gadget

Let `M` be the multiplication by `X` (`Masking.mulX`). Let `g`, `r`, `h` be the random words.
The gadget computes these words in sequence:

* `t0 = r ⊕ M (M r)`;
* `s = g ⊕ M g`, `f = s ⊕ h`, `t1 = f ⊕ M f`;
* `u = M r ⊕ s`, `y = M u ⊕ g`, `t2 = y ⊕ M h`;
* `e = M g ⊕ r`, `t3 = e ⊕ h`.

Then `t0 ⊕ t1 ⊕ t2 ⊕ t3 = 0`, and the output share `i` is `x i ⊕ t i`.
Each multiplication by `X` uses 5 gates: two shifts to the left, one shift to the right, and two
XOR gates. The complete gadget has 43 gates. All gates are linear over `GF(2)`.

## The idea

Let `w` be a word that does not use the shares. Let `(X ^ 2 + 1) * w = ∑ i, a i * t i` with
polynomials `a i` in `X`. Let the multiplication by `a p - a q` be surjective for all `p ≠ q`. Then a
probe on `w` and two output shares together give no information about the input. This condition is
sufficient. It is not necessary: for example, a constant word gives no information, and all its
coefficients can be zero.

The table in `Masking/Explore/Refresh4/WideWords.lean` gives such coefficients for the words `g`,
`h`, `u`, `y`, and `e`. Each difference of two coefficients is a product of `X`, `X + 1`, and
`X ^ 2 + X + 1`. The multiplication by such a product is surjective for `k ≥ 3`. Each of the other
four words (`r`, `f`, `t2`, `t3`) is zero if one mask is zero. The proof treats these words
separately.

The coefficients are not unique. The addition of one common polynomial to all `a i` does not change
the sum, because the XOR of the masks is zero. Also, two different polynomials can give the same
map on words of `k` bits.

The gadget was found by this project. It is not from a paper.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- The five gates of the multiplication by `X` for the wire `w`. The first gate has the identifier
`id`. The result has the identifier `id + 4`. -/
def mulXGates (k : ℕ) (w id : WireId) : List (Netlist.Gate k) :=
  [(.shl 1, [w]), (.shr (k - 1), [w]), (.shl (mulExp k), [id + 1]), (.xor, [id, id + 1]),
    (.xor, [id + 3, id + 2])]

/-- The gates of the refresh gadget. The wires 0 to 3 are the input shares. The wires 4, 5, 6 are
the random words `g`, `r`, `h`. The wires 46 to 49 are the output shares. -/
def wideRefreshGates (k : ℕ) : List (Netlist.Gate k) :=
  mulXGates k 5 7 ++        -- 11: `M r`
  mulXGates k 11 12 ++      -- 16: `M (M r)`
  [(.xor, [5, 16])] ++      -- 17: `t0`
  mulXGates k 4 18 ++       -- 22: `M g`
  [(.xor, [4, 22]),         -- 23: `s`
    (.xor, [23, 6])] ++     -- 24: `f`
  mulXGates k 24 25 ++      -- 29: `M f`
  [(.xor, [24, 29]),        -- 30: `t1`
    (.xor, [11, 23])] ++    -- 31: `u`
  mulXGates k 31 32 ++      -- 36: `M u`
  [(.xor, [36, 4])] ++      -- 37: `y`
  mulXGates k 6 38 ++       -- 42: `M h`
  [(.xor, [37, 42]),        -- 43: `t2`
    (.xor, [22, 5]),        -- 44: `e`
    (.xor, [44, 6]),        -- 45: `t3`
    (.xor, [0, 17]), (.xor, [1, 30]), (.xor, [2, 43]), (.xor, [3, 45])]

/-- The refresh gadget with 4 shares and 3 random words. -/
def wideRefresh (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 4 4 :=
  Netlist.circuit 4 3 k (wideRefreshGates k) [46, 47, 48, 49]

section Proof

variable {k : ℕ}

/-! ### The wires of the circuit -/

/-- The first four gates of the multiplication by `X`. -/
private def m1 (w : BitVec k) : BitVec k := w <<< 1
private def m2 (w : BitVec k) : BitVec k := w >>> (k - 1)
private def m3 (w : BitVec k) : BitVec k := (w >>> (k - 1)) <<< mulExp k
private def m4 (w : BitVec k) : BitVec k := (w <<< 1) ^^^ (w >>> (k - 1))

/-- The values of the wires of the gadget. -/
private def wideTable (x : Fin 4 → BitVec k) (r : Fin 3 → BitVec k) (a : ℕ) : BitVec k :=
  [x 0, x 1, x 2, x 3, r 0, r 1, r 2,
    m1 (r 1), m2 (r 1), m3 (r 1), m4 (r 1), mulX (r 1),
    m1 (mulX (r 1)), m2 (mulX (r 1)), m3 (mulX (r 1)), m4 (mulX (r 1)), mulX (mulX (r 1)),
    wideMask 0 r,
    m1 (r 0), m2 (r 0), m3 (r 0), m4 (r 0), mulX (r 0),
    r 0 ^^^ mulX (r 0), wideWord .f r,
    m1 (wideWord .f r), m2 (wideWord .f r), m3 (wideWord .f r), m4 (wideWord .f r),
    mulX (wideWord .f r),
    wideMask 1 r, wideWord .u r,
    m1 (wideWord .u r), m2 (wideWord .u r), m3 (wideWord .u r), m4 (wideWord .u r),
    mulX (wideWord .u r),
    wideWord .y r,
    m1 (r 2), m2 (r 2), m3 (r 2), m4 (r 2), mulX (r 2),
    wideWord .t2 r, wideWord .e r, wideWord .t3 r,
    x 0 ^^^ wideMask 0 r, x 1 ^^^ wideMask 1 r, x 2 ^^^ wideMask 2 r,
    x 3 ^^^ wideMask 3 r].getD a 0

private theorem wide_out_lt (k : ℕ) :
    ∀ a ∈ [46, 47, 48, 49], a < 1 * 4 + 3 + (wideRefreshGates k).length := by
  change ∀ a ∈ [46, 47, 48, 49], a < 50
  decide

private theorem wide_ok (k : ℕ) : Netlist.Ok (1 * 4 + 3) (wideRefreshGates k) = true := by
  rfl

/-- The type of a wire in the criterion. -/
private abbrev Kind (k a : ℕ) : Prop :=
  (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, wideTable x r a = g (x i)) ∨
  (∃ i, ∃ g : BitVec k → BitVec k, ∀ x r, wideTable x r a = g (x i ^^^ wideMask i r)) ∨
  (∃ b, ∃ g : BitVec k → BitVec k, ∀ x r, wideTable x r a = g (wideWord b r))

private theorem wide_kind_1 (a : ℕ) (ha : a < 18) : Kind k a := by
  interval_cases a
  · exact .inl ⟨0, id, fun _ _ => rfl⟩
  · exact .inl ⟨1, id, fun _ _ => rfl⟩
  · exact .inl ⟨2, id, fun _ _ => rfl⟩
  · exact .inl ⟨3, id, fun _ _ => rfl⟩
  · exact .inr (.inr ⟨.g, id, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, id, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.h, id, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, m1, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, m2, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, m3, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, m4, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, mulX, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, fun w => m1 (mulX w), fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, fun w => m2 (mulX w), fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, fun w => m3 (mulX w), fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, fun w => m4 (mulX w), fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, fun w => mulX (mulX w), fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.r, fun w => w ^^^ mulX (mulX w), fun _ _ => rfl⟩)

private theorem wide_kind_2 (a : ℕ) (ha' : 18 ≤ a) (ha : a < 34) : Kind k a := by
  interval_cases a
  · exact .inr (.inr ⟨.g, m1, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.g, m2, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.g, m3, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.g, m4, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.g, mulX, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.g, fun w => w ^^^ mulX w, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.f, id, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.f, m1, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.f, m2, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.f, m3, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.f, m4, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.f, mulX, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.f, fun w => w ^^^ mulX w, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.u, id, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.u, m1, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.u, m2, fun _ _ => rfl⟩)

private theorem wide_kind_3 (a : ℕ) (ha' : 34 ≤ a) (ha : a < 50) : Kind k a := by
  interval_cases a
  · exact .inr (.inr ⟨.u, m3, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.u, m4, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.u, mulX, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.y, id, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.h, m1, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.h, m2, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.h, m3, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.h, m4, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.h, mulX, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.t2, id, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.e, id, fun _ _ => rfl⟩)
  · exact .inr (.inr ⟨.t3, id, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨0, id, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨1, id, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨2, id, fun _ _ => rfl⟩)
  · exact .inr (.inl ⟨3, id, fun _ _ => rfl⟩)

private theorem wide_kind (a : ℕ) (ha : a < 50) : Kind k a := by
  rcases Nat.lt_or_ge a 18 with h | h
  · exact wide_kind_1 a h
  rcases Nat.lt_or_ge a 34 with h' | h'
  · exact wide_kind_2 a h h'
  · exact wide_kind_3 a h' ha

private theorem wide_table (x : Fin 4 → BitVec k) (r : Fin 3 → BitVec k) :
    Netlist.Table (wideTable x r) (1 * 4 + 3) (wideRefreshGates k) := by
  repeat' first | exact trivial | refine And.intro rfl ?_

private theorem wide_form (k : ℕ) :
    IsMaskRefresh (n := 4) (m := 3) ((wideRefresh k).toGadget (wordInterp k)) wideMask wideWord := by
  refine Netlist.isMaskRefresh_of_table (wide_ok k) rfl (wide_out_lt k) wideTable ?_ ?_ wide_table
    _ _ ?_ wide_kind 0 wideMask_xor wideWord_xor
  · intro x r i
    fin_cases i <;> rfl
  · intro x r q
    fin_cases q <;> rfl
  · intro x r i
    fin_cases i <;> rfl

/-- The identifiers of the four masks. -/
private def wideMaskId : Fin 4 → ℕ := ![17, 30, 43, 45]

private theorem wide_mask_value (k : ℕ) (j : Fin 4)
    (w : Wire (1 * 4 + 3) (wideRefresh k).size) (hw : Wire.toId w = wideMaskId j)
    (x : Fin 1 → Fin 4 → BitVec k) (r : Fin 3 → BitVec k) :
    ((wideRefresh k).toGadget (wordInterp k)).wire (some w) x r = wideMask j r := by
  refine ((Netlist.wire_eq (outs := [46, 47, 48, 49]) (wide_ok k) x r (wideTable (x 0) r) ?_ ?_
    (wide_table (x 0) r)).1 w).trans ?_
  · intro i
    fin_cases i <;> rfl
  · intro q
    fin_cases q <;> rfl
  · refine (congrArg (wideTable (x 0) r) hw).trans ?_
    fin_cases j <;> rfl

end Proof

/-! ### Statements about the gadget -/

/-- The gates of the gadget are well-formed. -/
theorem wideRefresh_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 4 4 1 3
      (Netlist.body 4 3 k (wideRefreshGates k) [46, 47, 48, 49]) = true :=
  Netlist.buildOk (wide_ok k) rfl (wide_out_lt k)

/-- The gadget has 43 gates for each word size. -/
theorem wideRefresh_size (k : ℕ) : (wideRefresh k).size = 43 :=
  Netlist.size_eq (wide_ok k)

/-- The gadget uses 3 random words. -/
theorem wideRefresh_randCount (k : ℕ) : (wideRefresh k).randCount = 3 := rfl

/-- The gadget keeps the secret, for each word size. -/
theorem wideRefresh_implements (k : ℕ) :
    Implements ((wideRefresh k).toGadget (wordInterp k)) (xorEncoding 4 k) (xorEncoding 4 k)
      (fun s _ => s 0) := by
  intro x (r : Fin 3 → BitVec k) l
  obtain rfl : l = 0 := Subsingleton.elim _ _
  have h : ((wideRefresh k).toGadget (wordInterp k)).output x r 0 =
      fun i => x 0 i ^^^ wideMask i r := funext fun i => (wide_form k).output i x r
  change xorSum _ = xorSum _
  rw [h, xorSum_xor, xorSum_wideMask]
  exact BitVec.xor_zero

/-- **A 3-SNI refresh of 4 shares with 3 random words.** The statement holds for each word size
`k ≥ 3`. -/
theorem wideRefresh_isSNI (k : ℕ) (hk : 3 ≤ k) :
    IsSNI ((wideRefresh k).toGadget (wordInterp k)) 3 :=
  (wide_form k).isSNI (wide_masksIndependent hk)

/-- **The gadget computes the masks before it reads the shares.** The wires 4 to 45 do not use the
input shares. Each output share is an input share plus one of these wires. The statement holds for
each word size. -/
theorem wideRefresh_precomputesMasks (k : ℕ) :
    PrecomputesMasks (wideRefresh k) (wordInterp k) := by
  have ex : ∀ j, ∃ w : Wire (1 * 4 + 3) (wideRefresh k).size, Wire.toId w = wideMaskId j :=
    fun j => Netlist.exists_wire (wide_ok k) (by
      change wideMaskId j < 50
      revert j
      decide)
  choose m hm using ex
  refine ⟨m, fun j => ?_, fun x r j => ?_⟩
  · refine Netlist.usesShares_eq_false (fun a => decide (4 ≤ a ∧ a < 46)) (wide_ok k) rfl
      (by decide) (m j) ?_
    have range : ∀ j, decide (4 ≤ wideMaskId j ∧ wideMaskId j < 46) = true := by decide
    exact (congrArg (fun a => decide (4 ≤ a ∧ a < 46)) (hm j)).trans (range j)
  · exact ((wide_form k).output j x r).trans
      (congrArg (x 0 j ^^^ ·) (wide_mask_value k j (m j) (hm j) x r).symm)

end Masking
