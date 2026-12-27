/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# The notion with share domains, and the second case of Lemma 7: checks by evaluation

The checks use the decision procedures of `Masking.IsPINIOn` and `Masking.SimulatableDec` on very
small gadgets. The procedures are exhaustive.
-/

namespace MaskingTest

open Masking Cslib.Circuits

/-! ### Identity labels and disjoint labels -/

-- The AND gadget with domain-oriented masking is 1-SNI, but it is not 1-PINI.
#guard !decide (IsPINIOn (domAnd.toGadget boolInterp) id id 1)
-- The gadget has two inputs. Thus SNI does not give the notion with disjoint labels: a probe can use
-- the share 0 of one input and the share 1 of the other input. These are two domains.
#guard decide (IsSNI (domAnd.toGadget boolInterp) 1)
#guard !decide (IsPINIOn (domAnd.toGadget boolInterp) (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) Sum.inr 1)
#guard decide (IsPINIOn (gadget 1 (xorGadget 2 1)) id id 1)
-- For one input, SNI and the notion with disjoint labels are equivalent.
#guard decide (IsPINIOn (gadget 1 (refreshMasks 2 1)) (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) Sum.inr 1)
#guard decide (IsSNI (gadget 1 (refreshMasks 2 1)) 1)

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

-- The first case: one probe needs at most one input share, and one output share needs none.
#guard c2Wires.all fun w => bySharesC2 {w} 1
#guard (List.finRange 2).all fun j => bySharesC2 (c2.outWires {(0, j)}) 0

-- The second case: the two output shares need the secret. Two input shares are not sufficient.
#guard bySecretC2 (c2.outWires Finset.univ)
#guard !bySharesC2 (c2.outWires Finset.univ) 2

-- Each pair of wires is in one of the two cases.
#guard c2Wires.all fun v => c2Wires.all fun w => bySharesC2 {v, w} 2 || bySecretC2 {v, w}

end MaskingTest
