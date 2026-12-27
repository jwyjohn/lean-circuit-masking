/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# The notion with share domains, and the second case of Lemma 7: checks by evaluation

The checks with `#guard` use the decision procedures of `Masking.IsPINIOn` and `Masking.SimulatableDec`
on very small gadgets. The procedures are exhaustive. The file has also three small theorems about
examples.
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-! ### Identity labels and the canonical injections -/

-- The AND gadget with domain-oriented masking is 1-SNI, but it is not 1-PINI.
#guard !decide (IsPINIOn (domAnd.toGadget boolInterp) id id 1)
-- The gadget has two inputs. Thus SNI does not give the notion for `Sum.inl` and `Sum.inr`: a probe can
-- use the share 0 of one input and the share 1 of the other input. These are two domains.
#guard decide (IsSNI (domAnd.toGadget boolInterp) 1)
#guard !decide (IsPINIOn (domAnd.toGadget boolInterp) (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) Sum.inr 1)
#guard decide (IsPINIOn (gadget 1 (xorGadget 2 1)) id id 1)
-- For one input and one output, SNI and the notion for `Sum.inl` and `Sum.inr` are equivalent.
#guard decide (IsPINIOn (gadget 1 (refreshMasks 2 1)) (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) Sum.inr 1)
#guard decide (IsSNI (gadget 1 (refreshMasks 2 1)) 1)

/-- The same result for `domAnd` as a theorem: the condition "one input" in
`Masking.isSNI_iff_isPINIOn_disjoint` is necessary. If the notion were true for `Sum.inl` and `Sum.inr`,
a change of the labels would give `Masking.IsPINI`. -/
theorem domAnd_isSNI_and_not_isPINIOn :
    IsSNI (domAnd.toGadget boolInterp) 1 ∧
      ¬ IsPINIOn (domAnd.toGadget boolInterp) (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) Sum.inr 1 := by
  refine ⟨domAnd_isSNI, fun h => domAnd_not_isPINI (isPINIOn_id_iff.mp ?_)⟩
  refine h.relabel (Sum.elim id id) ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact congrArg Sum.inr hij

/-! ### Labels without a common value are not sufficient for the relation to SNI

The gadgets have one input and one output. In each example no input label is an output label. -/

-- The two output shares have the same label. The gadget is 1-SNI, but it does not have the notion: one
-- request gives the two output shares, and they fix the secret.
#guard decide (IsSNI (gadget 1 (addRefreshTwo 1)) 1)
#guard !decide (IsPINIOn (gadget 1 (addRefreshTwo 1)) (Fin.castSucc : Fin 2 → Fin 3)
  (fun _ => Fin.last 2) 1)

/-- A gadget without randomness. The wire `false` is the output, and it is zero. The wire `true` is an
internal wire, and it is the sum of the two input shares. -/
def innerSum : Gadget (Fin 1) (Fin 1) 2 1 (BitVec 1) Unit Bool where
  wire w x _ := if w then x 0 0 + x 0 1 else 0
  out _ _ := false

-- The two input shares have the same label. The gadget has the notion, but it is not 1-SNI: the internal
-- wire needs the two input shares.
#guard decide (IsPINIOn innerSum (fun _ => false) (fun _ => true) 1)
#guard !decide (IsSNI innerSum 1)

/-! ### Two gadgets that change the number of shares -/

#guard decide (IsPINIOn (foldTwo (BitVec 1)) (fun _ => ()) (fun _ => ()) 1)
#guard !decide (IsNI (foldTwo (BitVec 1)) 1)
-- If each input share has its own domain, the gadget does not have the notion.
#guard !decide (IsPINIOn (foldTwo (BitVec 1)) id Fin.castSucc 1)
#guard decide (IsPINIOn (appendZero (BitVec 1) 2) Fin.castSucc id 3)

/-! ### The gadget `C 2` with three input shares and two output shares

The word size is one bit. The checks examine all sets of at most two wires. -/

/-- The gadget `C 2` for one bit. -/
def c2 := gadget 1 (bczCore 2 1)

/-- The wires of `C 2`. -/
def c2Wires : List (Option (Wire (bczCore 2 1).inputCount (bczCore 2 1).size)) :=
  none :: ((List.finRange _).map fun i => some (.input i)) ++
    (List.finRange _).map fun i => some (.gate i)

/-- The observations of `P` are simulatable from at most `m` input shares. -/
def bySharesC2 (P : Finset (Option (Wire (bczCore 2 1).inputCount (bczCore 2 1).size)))
    (m : Nat) : Bool :=
  decide (∃ S : Finset (Fin 3), S.card ≤ m ∧ Simulatable (c2.obs P) fun _ => S)

/-- The observations of `P` are simulatable from the decoded secret only. -/
def bySecretC2 (P : Finset (Option (Wire (bczCore 2 1).inputCount (bczCore 2 1).size))) : Bool :=
  decide (SimulatableDec (c2.obs P) (xorEncoding 3 1) fun _ => ∅)

#guard MaskedCircuit.buildOk 1 3 2 1 (bczRand 2) (bczCoreBody 2 1)
#guard decide (Implements c2 (xorEncoding 3 1) (addEncoding 2 (BitVec 1)) fun s => s)

-- The list has all the wires. The sets with zero, one, and two wires are examined below.
#guard decide (c2Wires.toFinset = Finset.univ)
#guard bySharesC2 ∅ 0

-- The first case: one probe needs at most one input share, and one output share needs none.
#guard c2Wires.all fun w => bySharesC2 {w} 1
#guard (List.finRange 2).all fun j => bySharesC2 (c2.outWires {(0, j)}) 0

-- The second case: the two output shares need the secret. Two input shares are not sufficient.
#guard bySecretC2 (c2.outWires Finset.univ)
#guard !bySharesC2 (c2.outWires Finset.univ) 2

-- Each pair of wires is in one of the two cases.
#guard c2Wires.all fun v => c2Wires.all fun w => bySharesC2 {v, w} 2 || bySecretC2 {v, w}

/-- An example with labels that are not injective and with security content. The input labels are
`0, 0, 1`, the output labels are `id`, and the order is one. One domain has at most two of the three
input shares, and the Boolean encoding is private for two shares. -/
theorem c2_isProbingSecure (k : ℕ) :
    IsProbingSecure (gadget k (bczCore 2 k)) (xorEncoding 3 k) 1 :=
  (bczCore_isPINIOn 2 k (by decide) ![0, 0, 1] Function.injective_id).isProbingSecure (m := 2)
    (by decide) (xorEncoding_isPrivate 2 k)

/-- Two labels are not sufficient for the notion. Here all input shares have the label `false`, and all
output shares have the label `true`. One request gives all output shares. -/
theorem c2_not_isPINIOn (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsPINIOn (gadget k (bczCore 2 k)) (fun _ => false) (fun _ => true) 1 := by
  rw [bczCore_isPINIOn_iff 2 k (by decide) hk]
  decide

end MaskingTest
