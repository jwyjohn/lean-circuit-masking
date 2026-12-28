/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.Refresh4.Netlist
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The ring refresh with `n` random words for four shares and for five shares

The repository `opt-refresh` of Cassiers gives this refresh gadget for 4 and for 5 shares:

* `t i = r i ⊕ r (i - 1)`, where the index `i - 1` is modulo `n`;
* `y i = x i ⊕ t i`.

The circuit computes `t i` first, then `y i`. This sequence is important for 5 shares: an evaluation in
`MaskingTest/Explore/Refresh4/Gadgets.lean` finds an attack on the sequence `(x i ⊕ r i) ⊕ r (i - 1)`.
All statements of this file hold for each word size `k`, and the circuits have XOR gates only.

The files `ref_04.mv` and `ref_05.mv` of the repository describe it for the tool maskVerif.
The repository examines a stronger notion that includes glitches. This file does not model
glitches: it proves strong non-interference in the probing model of this library.

## Main definitions

* `Masking.ringRefresh n k`: the gadget with `n` shares, `n` random words, and `2 * n` gates.

## Main statements

* `Masking.ringRefresh_four_isSNI`: the gadget with 4 shares is 3-SNI for each word size.
* `Masking.ringRefresh_five_isSNI`: the gadget with 5 shares is 4-SNI for each word size.

## References

* G. Cassiers, the repository `opt-refresh`, <https://github.com/cassiersg/opt-refresh>.
* G. Cassiers, B. Grégoire, I. Levi, F.-X. Standaert, *Hardware Private Circuits: From Trivial
  Composition to Full Verification*, IEEE Transactions on Computers 2021.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

/-- The gates of the ring refresh. The wire `i` is the input share `i`. The wire `n + i` is the
random word `i`. The wire `2 * n + i` is the mask `t i`. The wire `3 * n + i` is the output
share `i`. -/
def ringRefreshGates (n k : ℕ) : List (Netlist.Gate k) :=
  (List.range n).map (fun i => (.xor, [n + i, n + (i + n - 1) % n])) ++
    (List.range n).map (fun i => (.xor, [i, 2 * n + i]))

/-- The ring refresh with `n` shares and `n` random words. -/
def ringRefresh (n k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n :=
  Netlist.circuit n n k (ringRefreshGates n k) ((List.range n).map (3 * n + ·))

section Proof

variable {k n : ℕ} [NeZero n]

/-- The mask of output share `i` of the ring refresh. -/
def ringMask (i : Fin n) (r : Fin n → BitVec k) : BitVec k := r i ^^^ r (i - 1)

/-- The words of the ring refresh that do not use the shares: the random words and the masks. -/
def ringWord : Fin n ⊕ Fin n → (Fin n → BitVec k) → BitVec k
  | .inl q, r => r q
  | .inr i, r => ringMask i r

private def ringBit : Fin n ⊕ Fin n → (Fin n → Bool) → Bool
  | .inl q, b => b q
  | .inr i, b => b i ^^ b (i - 1)

private def spread (v : BitVec k) (b : Fin n → Bool) (q : Fin n) : BitVec k :=
  if b q then v else 0

private theorem ringWord_spread (a : Fin n ⊕ Fin n) (b : Fin n → Bool) (v : BitVec k) :
    ringWord a (spread v b) = if ringBit a b then v else 0 := by
  cases a with
  | inl q => rfl
  | inr i =>
    simp only [ringWord, ringMask, ringBit, spread]
    by_cases h : b i = true <;> by_cases h' : b (i - 1) = true <;> simp [h, h']

private theorem ringWord_xor (a : Fin n ⊕ Fin n) (r r' : Fin n → BitVec k) :
    ringWord a (fun q => r q ^^^ r' q) = ringWord a r ^^^ ringWord a r' := by
  cases a with
  | inl q => rfl
  | inr i =>
    simp only [ringWord, ringMask]
    ac_rfl

/-- The finite condition on bits for the masks alone. -/
private def Cert0 (n : ℕ) [NeZero n] : Prop :=
  ∀ O : Finset (Fin n), O.card ≤ n - 1 → ∀ j ∈ O, ∃ b : Fin n → Bool,
    ∀ i ∈ O, ringBit (.inr i) b = decide (i = j)

/-- The finite condition on bits for the masks together with one word. -/
private def Cert1 (n : ℕ) [NeZero n] : Prop :=
  ∀ (a : Fin n ⊕ Fin n) (O : Finset (Fin n)), O.card ≤ n - 2 → ∀ j ∈ O, a ≠ .inr j →
    ∃ b : Fin n → Bool, ringBit a b = false ∧ ∀ i ∈ O, ringBit (.inr i) b = decide (i = j)

private theorem ring_masksIndependent (hn : n ≤ 5) (c0 : Cert0 n) (c1 : Cert1 n) :
    MasksIndependent (k := k) (ringMask (n := n)) ringWord (n - 1) := by
  apply masksIndependent_of_le_five hn (fun i => ringWord_xor (.inr i)) ringWord_xor
  · intro O hO d
    obtain ⟨δ, -, h⟩ := exists_shift_of_single (t := ringMask) (l := fun _ => (0 : BitVec k))
      (fun i => ringWord_xor (.inr i)) (fun _ _ => BitVec.xor_self.symm) O ∅ (by
        intro j hj _ v
        obtain ⟨b, hb⟩ := c0 O hO j hj
        refine ⟨spread v b, rfl, fun i hi => ?_⟩
        refine (ringWord_spread (.inr i) b v).trans ?_
        rw [hb i hi]
        simp) d (by simp)
    exact ⟨δ, h⟩
  · intro a O hO
    refine ⟨O.filter (fun j => a = .inr j), Finset.filter_subset _ _, ?_, fun d hd => ?_⟩
    · rw [Finset.card_le_one]
      intro i hi j hj
      have e := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
      exact Sum.inr_injective e
    · refine exists_shift_of_single (t := ringMask) (l := ringWord a)
        (fun i => ringWord_xor (.inr i)) (ringWord_xor a) O _ ?_ d hd
      intro j hj hjT v
      obtain ⟨b, ha, hb⟩ := c1 a O hO j hj (fun e => hjT (Finset.mem_filter.mpr ⟨hj, e⟩))
      refine ⟨spread v b, ?_, fun i hi => ?_⟩
      · rw [ringWord_spread, ha]
        rfl
      · refine (ringWord_spread (.inr i) b v).trans ?_
        rw [hb i hi]
        simp

private theorem cert0_four : Cert0 4 := by unfold Cert0; decide +kernel
private theorem cert1_four : Cert1 4 := by unfold Cert1; decide +kernel
private theorem cert0_five : Cert0 5 := by unfold Cert0; decide +kernel
private theorem cert1_five : Cert1 5 := by unfold Cert1; decide +kernel

private theorem out_lt4 (k : ℕ) : ∀ a ∈ (List.range 4).map (3 * 4 + ·),
    a < 1 * 4 + 4 + (ringRefreshGates 4 k).length := by
  change ∀ a ∈ (List.range 4).map (3 * 4 + ·), a < 16
  decide

private theorem out_lt5 (k : ℕ) : ∀ a ∈ (List.range 5).map (3 * 5 + ·),
    a < 1 * 5 + 5 + (ringRefreshGates 5 k).length := by
  change ∀ a ∈ (List.range 5).map (3 * 5 + ·), a < 20
  decide

/-- The values of the wires of the ring refresh with 4 shares. -/
private def table4 (x r : Fin 4 → BitVec k) (a : ℕ) : BitVec k :=
  [x 0, x 1, x 2, x 3, r 0, r 1, r 2, r 3,
    r 0 ^^^ r 3, r 1 ^^^ r 0, r 2 ^^^ r 1, r 3 ^^^ r 2,
    x 0 ^^^ (r 0 ^^^ r 3), x 1 ^^^ (r 1 ^^^ r 0), x 2 ^^^ (r 2 ^^^ r 1),
    x 3 ^^^ (r 3 ^^^ r 2)].getD a 0

private theorem ring_four_form (k : ℕ) :
    IsMaskRefresh (n := 4) (m := 4) ((ringRefresh 4 k).toGadget (wordInterp k))
      (ringMask (n := 4)) (ringWord (n := 4)) := by
  refine Netlist.isMaskRefresh_of_table (by rfl) (by rfl) (out_lt4 k) table4 ?_ ?_ ?_ _ _ ?_ ?_ 0
    (fun i => ringWord_xor (.inr i)) ringWord_xor
  · intro x r i
    fin_cases i <;> rfl
  · intro x r q
    fin_cases q <;> rfl
  · exact fun x r => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro x r i
    fin_cases i <;> rfl
  · intro a ha
    change a < 16 at ha
    interval_cases a
    · exact .inl ⟨0, id, fun _ _ => rfl⟩
    · exact .inl ⟨1, id, fun _ _ => rfl⟩
    · exact .inl ⟨2, id, fun _ _ => rfl⟩
    · exact .inl ⟨3, id, fun _ _ => rfl⟩
    · exact .inr (.inr ⟨.inl 0, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inl 1, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inl 2, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inl 3, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inr 0, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inr 1, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inr 2, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inr 3, id, fun _ _ => rfl⟩)
    · exact .inr (.inl ⟨0, id, fun _ _ => rfl⟩)
    · exact .inr (.inl ⟨1, id, fun _ _ => rfl⟩)
    · exact .inr (.inl ⟨2, id, fun _ _ => rfl⟩)
    · exact .inr (.inl ⟨3, id, fun _ _ => rfl⟩)

/-- The values of the wires of the ring refresh with 5 shares. -/
private def table5 (x r : Fin 5 → BitVec k) (a : ℕ) : BitVec k :=
  [x 0, x 1, x 2, x 3, x 4, r 0, r 1, r 2, r 3, r 4,
    r 0 ^^^ r 4, r 1 ^^^ r 0, r 2 ^^^ r 1, r 3 ^^^ r 2, r 4 ^^^ r 3,
    x 0 ^^^ (r 0 ^^^ r 4), x 1 ^^^ (r 1 ^^^ r 0), x 2 ^^^ (r 2 ^^^ r 1),
    x 3 ^^^ (r 3 ^^^ r 2), x 4 ^^^ (r 4 ^^^ r 3)].getD a 0

private theorem ring_five_form (k : ℕ) :
    IsMaskRefresh (n := 5) (m := 5) ((ringRefresh 5 k).toGadget (wordInterp k))
      (ringMask (n := 5)) (ringWord (n := 5)) := by
  refine Netlist.isMaskRefresh_of_table (by rfl) (by rfl) (out_lt5 k) table5 ?_ ?_ ?_ _ _ ?_ ?_ 0
    (fun i => ringWord_xor (.inr i)) ringWord_xor
  · intro x r i
    fin_cases i <;> rfl
  · intro x r q
    fin_cases q <;> rfl
  · exact fun x r => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro x r i
    fin_cases i <;> rfl
  · intro a ha
    change a < 20 at ha
    interval_cases a
    · exact .inl ⟨0, id, fun _ _ => rfl⟩
    · exact .inl ⟨1, id, fun _ _ => rfl⟩
    · exact .inl ⟨2, id, fun _ _ => rfl⟩
    · exact .inl ⟨3, id, fun _ _ => rfl⟩
    · exact .inl ⟨4, id, fun _ _ => rfl⟩
    · exact .inr (.inr ⟨.inl 0, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inl 1, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inl 2, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inl 3, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inl 4, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inr 0, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inr 1, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inr 2, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inr 3, id, fun _ _ => rfl⟩)
    · exact .inr (.inr ⟨.inr 4, id, fun _ _ => rfl⟩)
    · exact .inr (.inl ⟨0, id, fun _ _ => rfl⟩)
    · exact .inr (.inl ⟨1, id, fun _ _ => rfl⟩)
    · exact .inr (.inl ⟨2, id, fun _ _ => rfl⟩)
    · exact .inr (.inl ⟨3, id, fun _ _ => rfl⟩)
    · exact .inr (.inl ⟨4, id, fun _ _ => rfl⟩)

end Proof

/-! ### Four shares -/

/-- The gates of the ring refresh with 4 shares are well-formed. -/
theorem ringRefresh_four_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 4 4 1 4
      (Netlist.body 4 4 k (ringRefreshGates 4 k) ((List.range 4).map (3 * 4 + ·))) = true :=
  Netlist.buildOk (by rfl) (by rfl) (out_lt4 k)

/-- The ring refresh with 4 shares has 8 gates. -/
theorem ringRefresh_four_size (k : ℕ) : (ringRefresh 4 k).size = 8 :=
  Netlist.size_eq (by rfl)

/-- The ring refresh with 4 shares keeps the secret. -/
theorem ringRefresh_four_implements (k : ℕ) :
    Implements ((ringRefresh 4 k).toGadget (wordInterp k)) (xorEncoding 4 k) (xorEncoding 4 k)
      (fun s _ => s 0) := by
  intro x (r : Fin 4 → BitVec k) l
  obtain rfl : l = 0 := Subsingleton.elim _ _
  have h : ((ringRefresh 4 k).toGadget (wordInterp k)).output x r 0 =
      fun i => x 0 i ^^^ ringMask (n := 4) i r := funext fun i => (ring_four_form k).output i x r
  change xorSum _ = xorSum _
  rw [h, xorSum_xor]
  have z : xorSum (fun i : Fin 4 => ringMask i r) = 0 := by
    simp only [xorSum_succ, xorSum_zero, ringMask]
    change (r 0 ^^^ r 3) ^^^ ((r 1 ^^^ r 0) ^^^ ((r 2 ^^^ r 1) ^^^ ((r 3 ^^^ r 2) ^^^ 0#k))) = 0#k
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases (r 0).getLsbD i <;> cases (r 1).getLsbD i <;> cases (r 2).getLsbD i <;>
      cases (r 3).getLsbD i <;> rfl
  rw [z]
  exact BitVec.xor_zero

/-- **The ring refresh with 4 shares and 4 random words is 3-SNI** for each word size. -/
theorem ringRefresh_four_isSNI (k : ℕ) :
    IsSNI ((ringRefresh 4 k).toGadget (wordInterp k)) 3 :=
  (ring_four_form k).isSNI (ring_masksIndependent (by decide) cert0_four cert1_four)

/-! ### Five shares -/

/-- The gates of the ring refresh with 5 shares are well-formed. -/
theorem ringRefresh_five_buildOk (k : ℕ) :
    MaskedCircuit.buildOk 1 5 5 1 5
      (Netlist.body 5 5 k (ringRefreshGates 5 k) ((List.range 5).map (3 * 5 + ·))) = true :=
  Netlist.buildOk (by rfl) (by rfl) (out_lt5 k)

/-- The ring refresh with 5 shares has 10 gates. -/
theorem ringRefresh_five_size (k : ℕ) : (ringRefresh 5 k).size = 10 :=
  Netlist.size_eq (by rfl)

/-- The ring refresh with 5 shares keeps the secret. -/
theorem ringRefresh_five_implements (k : ℕ) :
    Implements ((ringRefresh 5 k).toGadget (wordInterp k)) (xorEncoding 5 k) (xorEncoding 5 k)
      (fun s _ => s 0) := by
  intro x (r : Fin 5 → BitVec k) l
  obtain rfl : l = 0 := Subsingleton.elim _ _
  have h : ((ringRefresh 5 k).toGadget (wordInterp k)).output x r 0 =
      fun i => x 0 i ^^^ ringMask (n := 5) i r := funext fun i => (ring_five_form k).output i x r
  change xorSum _ = xorSum _
  rw [h, xorSum_xor]
  have z : xorSum (fun i : Fin 5 => ringMask i r) = 0 := by
    simp only [xorSum_succ, xorSum_zero, ringMask]
    change (r 0 ^^^ r 4) ^^^ ((r 1 ^^^ r 0) ^^^ ((r 2 ^^^ r 1) ^^^ ((r 3 ^^^ r 2) ^^^
      ((r 4 ^^^ r 3) ^^^ 0#k)))) = 0#k
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases (r 0).getLsbD i <;> cases (r 1).getLsbD i <;> cases (r 2).getLsbD i <;>
      cases (r 3).getLsbD i <;> cases (r 4).getLsbD i <;> rfl
  rw [z]
  exact BitVec.xor_zero

/-- **The ring refresh with 5 shares and 5 random words is 4-SNI** for each word size. -/
theorem ringRefresh_five_isSNI (k : ℕ) :
    IsSNI ((ringRefresh 5 k).toGadget (wordInterp k)) 4 :=
  (ring_five_form k).isSNI (ring_masksIndependent (by decide) cert0_five cert1_five)

end Masking
