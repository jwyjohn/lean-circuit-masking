/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Typed
public import Masking.Explore.PINIMixed.Sharewise
public import Masking.Composition.Instances
public import Masking.Security.MixedPINI.OneRand
public import Masking.Security.MixedPINI.Conversions
public import Masking.Gadgets.Coron17.HighOrder
public import Masking.Gadgets.CGV14.Conversion

/-!
# A cell family for mixed Boolean and arithmetic circuits

Each cell of this file is a typed cell (`Masking.PINIMixed.MCell`) for `n` shares of `k`-bit
words. Each cell has three statements: PINI, correctness with the encodings of its domains, and
the cost.

## Boolean domain

* `xorCell`: share-wise XOR. `xorConstCell c`: XOR with a constant (on share 0).
  `notCell`: complement (of share 0). `shlBoolCell s`, `shrCell s`: shifts by a constant.
  `rotlCell a`, `rotrCell a`: rotations by a constant.
* `andCell`: the PINI AND cell `Masking.piniMulCell` (ISW multiplication after a full refresh).

## Arithmetic domain

* `addCell`, `subCell`, `negCell`: share-wise addition, subtraction, negation.
  `addConstCell c`: addition of a constant (on share 0).
  `shlArithCell s`: multiplication by `2 ^ s` (a left shift of each share). `WordOp` has no
  multiplication. Thus this file has no cell for the multiplication by an arbitrary constant.

## Conversions

* `Conv n k`: an arbitrary gadget with one input sharing and one output sharing, with a declared
  cost. `Conv.b2aCell` and `Conv.a2bCell` are its typed cells. The properties `Conv.IsB2A` and
  `Conv.IsA2B` are the interface forms of the conversion theorems of the library.
* Instances include `Conv.coron n k` and `Conv.bcz n k` (Boolean to arithmetic),
  `Conv.cgv n k` (arithmetic to Boolean, each share count), `Conv.goubinB2A k` and
  `Conv.goubinA2B k` (two shares, one random word).

The share-wise cells and the conversions are PINI for each order. The correctness and PINI
theorems for `Conv.bcz` require `1 ≤ n`. The theorem for `andCell` gives order `n - 1`.
`Masking.IsPINI.each_order` extends that result to each order.
-/

@[expose] public section

namespace Masking

namespace PINIMixed

open Encoding

variable {n k : ℕ}

/-! ### Lemmas on the two decodings -/

/-- The XOR sum commutes with each function that is linear for XOR. -/
theorem xorSum_map (f : BitVec k → BitVec k) (h0 : f 0 = 0)
    (hx : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (x : Fin n → BitVec k) :
    xorSum (fun j => f (x j)) = f (xorSum x) := by
  induction n with
  | zero => rw [xorSum_zero, xorSum_zero, h0]
  | succ n ih => rw [xorSum_succ, xorSum_succ x, hx, ih fun j => x j.succ]

/-- A left rotation of the zero word is zero. -/
theorem rotateLeft_zero_word (k a : ℕ) : (0#k).rotateLeft a = 0#k := by
  ext i hi
  simp [BitVec.getElem_rotateLeft]

/-- A right rotation of the zero word is zero. -/
theorem rotateRight_zero_word (k a : ℕ) : (0#k).rotateRight a = 0#k := by
  ext i hi
  simp [BitVec.getElem_rotateRight]

/-- The XOR sum of a tuple that is zero outside the index `0`. -/
theorem xorSum_single (c : BitVec k) :
    xorSum (fun j : Fin (n + 1) => if j.val = 0 then c else 0) = c := by
  have h : (fun j : Fin n => if j.succ.val = 0 then c else (0 : BitVec k)) = fun _ => 0 :=
    funext fun j => by simp
  have hz : xorSum (fun _ : Fin n => (0 : BitVec k)) = 0 :=
    xorSum_map (n := n) (fun _ : BitVec k => 0) rfl (by simp) fun _ => 0
  rw [xorSum_succ, h, hz]
  simp

/-- A change of share 0 by XOR with `c` changes the XOR sum by `c`. -/
theorem xorSum_xor_first (c : BitVec k) (x : Fin (n + 1) → BitVec k) :
    xorSum (fun j => if j.val = 0 then x j ^^^ c else x j) = xorSum x ^^^ c := by
  have h : (fun j : Fin (n + 1) => if j.val = 0 then x j ^^^ c else x j) =
      fun j => x j ^^^ (if j.val = 0 then c else 0) := funext fun j => by split <;> simp
  rw [h, xorSum_xor, xorSum_single]

/-- A left rotation is linear for XOR. -/
theorem rotateLeft_xor (a b : BitVec k) (r : ℕ) :
    (a ^^^ b).rotateLeft r = a.rotateLeft r ^^^ b.rotateLeft r := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  split <;> rfl

/-- A right rotation is linear for XOR. -/
theorem rotateRight_xor (a b : BitVec k) (r : ℕ) :
    (a ^^^ b).rotateRight r = a.rotateRight r ^^^ b.rotateRight r := by
  ext i hi
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_xor]
  split <;> rfl

/-! ### Share-wise cells -/

/-- The typed cell of a share-wise circuit. -/
abbrev swCell {m : ℕ} (E : Fin n → SExpr k m) (dIn : Fin m → Dom) (dO : Dom)
    (fn : (Fin m → BitVec k) → BitVec k) : MCell n k :=
  .ofCircuit (sharewise m n k E) dIn (fun _ => dO) fun s _ => fn s

/-- Each share-wise cell is PINI for each order. -/
theorem swCell_isPINI {m : ℕ} (E : Fin n → SExpr k m) (dIn : Fin m → Dom) (dO : Dom)
    (fn : (Fin m → BitVec k) → BitVec k) (t : ℕ) : (swCell E dIn dO fn).IsPINI t :=
  sharewise_isPINI E t

/-- A share-wise cell uses no random word. -/
theorem swCell_rands {m : ℕ} (E : Fin n → SExpr k m) (dIn : Fin m → Dom) (dO : Dom)
    (fn : (Fin m → BitVec k) → BitVec k) : (swCell E dIn dO fn).rands = 0 := rfl

/-- The correctness of a share-wise cell follows from one equation on the decodings. -/
theorem swCell_correct {m : ℕ} (E : Fin n → SExpr k m) (dIn : Fin m → Dom) (dO : Dom)
    (fn : (Fin m → BitVec k) → BitVec k)
    (h : ∀ x : Fin m → Fin n → BitVec k,
      (dO.enc n k).decode (fun j => (E j).eval fun i => x i j) =
        fn fun i => ((dIn i).enc n k).decode (x i)) :
    (swCell E dIn dO fn).Correct := by
  intro x ρ b
  have ho : ((sharewise m n k E).toGadget (wordInterp k)).output x ρ b =
      fun j => (E j).eval fun i => x i j := funext fun j => sharewise_output E x ρ b j
  exact (congrArg (dO.enc n k).decode ho).trans (h x)

/-! #### Boolean domain -/

/-- Share-wise XOR of two Boolean sharings (the circuit `Masking.xorGadget`). -/
abbrev xorCell (n k : ℕ) : MCell n k :=
  .ofCircuit (xorGadget n k) (fun _ => .bool) (fun _ => .bool) fun s _ => s 0 ^^^ s 1

theorem xorCell_isPINI (n k t : ℕ) : (xorCell n k).IsPINI t := xorGadget_isPINI n k t

theorem xorCell_correct (n k : ℕ) : (xorCell n k).Correct := xorGadget_implements n k

theorem xorCell_gates (n k : ℕ) : (xorCell n k).gates = n := xorGadget_size n k

theorem xorCell_rands (n k : ℕ) : (xorCell n k).rands = 0 := rfl

/-- XOR of a Boolean sharing with the constant `c`: share 0 gets the constant. -/
abbrev xorConstCell (n k : ℕ) (c : BitVec k) : MCell n k :=
  swCell (m := 1) (fun j => if j.val = 0 then .bin .xor (.inp 0) (.const c) else .inp 0)
    (fun _ => .bool) .bool fun s => s 0 ^^^ c

theorem xorConstCell_correct (n k : ℕ) (hn : 1 ≤ n) (c : BitVec k) :
    (xorConstCell n k c).Correct := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine swCell_correct _ _ _ _ fun x => ?_
  refine Eq.trans (congrArg xorSum (funext fun j => ?_)) (xorSum_xor_first c (x 0))
  split <;> rfl

theorem xorConstCell_gates (n k : ℕ) (hn : 1 ≤ n) (c : BitVec k) :
    (xorConstCell n k c).gates = 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (sharewise 1 (n + 1) k _).size = 2
  rw [sharewise_size, Fin.sum_univ_succ]
  simp [SExpr.size]

/-- Complement of a Boolean sharing: the complement of share 0. -/
abbrev notCell (n k : ℕ) : MCell n k :=
  swCell (m := 1) (fun j => if j.val = 0 then .un .not (.inp 0) else .inp 0)
    (fun _ => .bool) .bool fun s => ~~~(s 0)

theorem notCell_correct (n k : ℕ) (hn : 1 ≤ n) : (notCell n k).Correct := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine swCell_correct _ _ _ _ fun x => ?_
  refine Eq.trans (congrArg xorSum (funext fun j => ?_))
    ((xorSum_xor_first (BitVec.allOnes k) (x 0)).trans BitVec.xor_allOnes)
  split
  · exact BitVec.xor_allOnes.symm
  · rfl

theorem notCell_gates (n k : ℕ) (hn : 1 ≤ n) : (notCell n k).gates = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (sharewise 1 (n + 1) k _).size = 1
  rw [sharewise_size, Fin.sum_univ_succ]
  simp [SExpr.size]

/-- Left shift of a Boolean sharing by the constant `s`. -/
abbrev shlBoolCell (n k s : ℕ) : MCell n k :=
  swCell (m := 1) (fun _ => .un (.shl s) (.inp 0)) (fun _ => .bool) .bool fun v => v 0 <<< s

theorem shlBoolCell_correct (n k s : ℕ) : (shlBoolCell n k s).Correct :=
  swCell_correct _ _ _ _ fun x =>
    xorSum_map (· <<< s) (by simp) (fun _ _ => BitVec.shiftLeft_xor_distrib ..) (x 0)

theorem shlBoolCell_gates (n k s : ℕ) : (shlBoolCell n k s).gates = n := by
  change (sharewise 1 n k _).size = n
  rw [sharewise_size_const]
  simp [SExpr.size]

/-- Logical right shift of a Boolean sharing by the constant `s`. -/
abbrev shrCell (n k s : ℕ) : MCell n k :=
  swCell (m := 1) (fun _ => .un (.shr s) (.inp 0)) (fun _ => .bool) .bool fun v => v 0 >>> s

theorem shrCell_correct (n k s : ℕ) : (shrCell n k s).Correct :=
  swCell_correct _ _ _ _ fun x =>
    xorSum_map (· >>> s) (by simp) (fun _ _ => BitVec.ushiftRight_xor_distrib ..) (x 0)

theorem shrCell_gates (n k s : ℕ) : (shrCell n k s).gates = n := by
  change (sharewise 1 n k _).size = n
  rw [sharewise_size_const]
  simp [SExpr.size]

/-- The expression of a left rotation by `a`: two shifts and one OR. -/
def rotlExpr (k a : ℕ) : SExpr k 1 :=
  .bin .or (.un (.shl (a % k)) (.inp 0)) (.un (.shr (k - a % k)) (.inp 0))

/-- The expression of a right rotation by `a`: two shifts and one OR. -/
def rotrExpr (k a : ℕ) : SExpr k 1 :=
  .bin .or (.un (.shr (a % k)) (.inp 0)) (.un (.shl (k - a % k)) (.inp 0))

theorem rotlExpr_eval (k a : ℕ) (v : Fin 1 → BitVec k) :
    (rotlExpr k a).eval v = (v 0).rotateLeft a :=
  BitVec.rotateLeft_def.symm

theorem rotrExpr_eval (k a : ℕ) (v : Fin 1 → BitVec k) :
    (rotrExpr k a).eval v = (v 0).rotateRight a :=
  BitVec.rotateRight_def.symm

/-- Left rotation of a Boolean sharing by the constant `a`. Each share costs three gates. -/
abbrev rotlCell (n k a : ℕ) : MCell n k :=
  swCell (m := 1) (fun _ => rotlExpr k a) (fun _ => .bool) .bool fun v => (v 0).rotateLeft a

theorem rotlCell_correct (n k a : ℕ) : (rotlCell n k a).Correct :=
  swCell_correct _ _ _ _ fun x => by
    simp only [rotlExpr_eval]
    exact xorSum_map (·.rotateLeft a) (rotateLeft_zero_word k a) (fun _ _ => rotateLeft_xor ..)
      (x 0)

theorem rotlCell_gates (n k a : ℕ) : (rotlCell n k a).gates = 3 * n := by
  change (sharewise 1 n k _).size = 3 * n
  rw [sharewise_size_const]
  simp [rotlExpr, SExpr.size, Nat.mul_comm]

/-- Right rotation of a Boolean sharing by the constant `a`. Each share costs three gates. -/
abbrev rotrCell (n k a : ℕ) : MCell n k :=
  swCell (m := 1) (fun _ => rotrExpr k a) (fun _ => .bool) .bool fun v => (v 0).rotateRight a

theorem rotrCell_correct (n k a : ℕ) : (rotrCell n k a).Correct :=
  swCell_correct _ _ _ _ fun x => by
    simp only [rotrExpr_eval]
    exact xorSum_map (·.rotateRight a) (rotateRight_zero_word k a)
      (fun _ _ => rotateRight_xor ..) (x 0)

theorem rotrCell_gates (n k a : ℕ) : (rotrCell n k a).gates = 3 * n := by
  change (sharewise 1 n k _).size = 3 * n
  rw [sharewise_size_const]
  simp [rotrExpr, SExpr.size, Nat.mul_comm]

/-- The PINI AND of two Boolean sharings: `Masking.piniMulCell`. The declared cost is the cost of
the full refresh and of the ISW multiplication. -/
abbrev andCell (n k : ℕ) : MCell n k :=
  ⟨piniMulCell n k, fun _ => .bool, fun _ => .bool, fun s _ => s 0 &&& s 1,
    (fullRefresh n k).size + (iswMul n k).size, n * (n - 1) / 2 + n * (n - 1) / 2⟩

theorem andCell_isPINI (n k : ℕ) : (andCell n k).IsPINI (n - 1) := piniMulCell_isPINI n k

theorem andCell_correct (n k : ℕ) : (andCell n k).Correct := piniMulCell_implements n k

/-- The gate count of the AND cell is `4 * n * n - 3 * n`. -/
theorem andCell_gates (n k : ℕ) : (andCell n k).gates + 3 * n = 4 * n * n := by
  have h₁ := fullRefresh_size n k
  have h₂ := iswMul_size n k
  change (fullRefresh n k).size + (iswMul n k).size + 3 * n = 4 * n * n
  rw [h₁]
  cases n with
  | zero => simpa using h₂
  | succ n =>
    simp only [Nat.add_sub_cancel] at *
    nlinarith

theorem andCell_randOk (n k : ℕ) : (andCell n k).RandOk := by
  change Fintype.card ((PUnit × (Fin (n * (n - 1) / 2) → BitVec k)) ×
    (Fin (n * (n - 1) / 2) → BitVec k)) = _
  simp only [Fintype.card_prod, Fintype.card_punit, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, one_mul, pow_add]

/-! #### Arithmetic domain -/

/-- Share-wise addition of two arithmetic sharings (the circuit `Masking.addGadget`). -/
abbrev addCell (n k : ℕ) : MCell n k :=
  .ofCircuit (addGadget n k) (fun _ => .arith) (fun _ => .arith) fun s _ => s 0 + s 1

theorem addCell_isPINI (n k t : ℕ) : (addCell n k).IsPINI t := addGadget_isPINI n k t

theorem addCell_correct (n k : ℕ) : (addCell n k).Correct := addGadget_implements n k

theorem addCell_gates (n k : ℕ) : (addCell n k).gates = n := addGadget_size n k

theorem addCell_rands (n k : ℕ) : (addCell n k).rands = 0 := rfl

/-- Share-wise subtraction of two arithmetic sharings. -/
abbrev subCell (n k : ℕ) : MCell n k :=
  swCell (m := 2) (fun _ => .bin .sub (.inp 0) (.inp 1)) (fun _ => .arith) .arith
    fun s => s 0 - s 1

theorem subCell_correct (n k : ℕ) : (subCell n k).Correct :=
  swCell_correct _ _ _ _ fun x => by
    change (∑ j, (x 0 j - x 1 j)) = (∑ j, x 0 j) - ∑ j, x 1 j
    exact Finset.sum_sub_distrib ..

theorem subCell_gates (n k : ℕ) : (subCell n k).gates = n := by
  change (sharewise 2 n k _).size = n
  rw [sharewise_size_const]
  simp [SExpr.size]

/-- Share-wise negation of an arithmetic sharing. -/
abbrev negCell (n k : ℕ) : MCell n k :=
  swCell (m := 1) (fun _ => .un .neg (.inp 0)) (fun _ => .arith) .arith fun s => -(s 0)

theorem negCell_correct (n k : ℕ) : (negCell n k).Correct :=
  swCell_correct _ _ _ _ fun x => by
    change (∑ j, -(x 0 j)) = -∑ j, x 0 j
    exact Finset.sum_neg_distrib ..

theorem negCell_gates (n k : ℕ) : (negCell n k).gates = n := by
  change (sharewise 1 n k _).size = n
  rw [sharewise_size_const]
  simp [SExpr.size]

/-- Addition of the constant `c` to an arithmetic sharing: share 0 gets the constant. -/
abbrev addConstCell (n k : ℕ) (c : BitVec k) : MCell n k :=
  swCell (m := 1) (fun j => if j.val = 0 then .bin .add (.inp 0) (.const c) else .inp 0)
    (fun _ => .arith) .arith fun s => s 0 + c

theorem addConstCell_correct (n k : ℕ) (hn : 1 ≤ n) (c : BitVec k) :
    (addConstCell n k c).Correct := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine swCell_correct _ _ _ _ fun x => ?_
  change (∑ j : Fin (n + 1), _) = (∑ j, x 0 j) + c
  have h (j : Fin (n + 1)) :
      (if j.val = 0 then SExpr.bin Bin.add (.inp 0) (.const c) else SExpr.inp 0).eval
        (fun i => x i j) = x 0 j + if j = 0 then c else 0 := by
    by_cases hj : j = 0
    · subst hj
      rfl
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hv, hj, SExpr.eval]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem addConstCell_gates (n k : ℕ) (hn : 1 ≤ n) (c : BitVec k) :
    (addConstCell n k c).gates = 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (sharewise 1 (n + 1) k _).size = 2
  rw [sharewise_size, Fin.sum_univ_succ]
  simp [SExpr.size]

/-- Multiplication of an arithmetic sharing by `2 ^ s`: a left shift of each share. -/
abbrev shlArithCell (n k s : ℕ) : MCell n k :=
  swCell (m := 1) (fun _ => .un (.shl s) (.inp 0)) (fun _ => .arith) .arith fun v => v 0 <<< s

theorem shlArithCell_correct (n k s : ℕ) : (shlArithCell n k s).Correct :=
  swCell_correct _ _ _ _ fun x => by
    change (∑ j, x 0 j <<< s) = (∑ j, x 0 j) <<< s
    simp only [BitVec.shiftLeft_eq_mul_twoPow]
    exact (Finset.sum_mul ..).symm

theorem shlArithCell_gates (n k s : ℕ) : (shlArithCell n k s).gates = n := by
  change (sharewise 1 n k _).size = n
  rw [sharewise_size_const]
  simp [SExpr.size]

/-- A left shift by `s` is the multiplication by `2 ^ s` modulo `2 ^ k`. -/
theorem shl_eq_mul (x : BitVec k) (s : ℕ) : x <<< s = x * BitVec.twoPow k s :=
  BitVec.shiftLeft_eq_mul_twoPow x s

/-! ### Conversion cells -/

/-- A candidate conversion: a gadget with one input sharing and one output sharing of `n` shares,
with a declared cost. The typed networks of this directory take arbitrary values of this type.
The security and the function are hypotheses of the theorems. -/
structure Conv (n k : ℕ) where
  /-- The type of the randomness. -/
  Rand : Type
  /-- The index type of the wires. -/
  Wire : Type
  [fintypeRand : Fintype Rand]
  [fintypeWire : Fintype Wire]
  [decidableEqWire : DecidableEq Wire]
  /-- The gadget. -/
  gadget : Gadget (Fin 1) (Fin 1) n n (BitVec k) Rand Wire
  /-- The declared number of gates. -/
  gates : ℕ
  /-- The declared number of random words. -/
  rands : ℕ

namespace Conv

attribute [instance] fintypeRand fintypeWire decidableEqWire

/-- The gadget converts a Boolean sharing to an arithmetic sharing of the same secret. -/
def IsB2A (X : Conv n k) : Prop :=
  Implements X.gadget (xorEncoding n k) (addEncoding n (BitVec k)) fun s => s

/-- The gadget converts an arithmetic sharing to a Boolean sharing of the same secret. -/
def IsA2B (X : Conv n k) : Prop :=
  Implements X.gadget (addEncoding n (BitVec k)) (xorEncoding n k) fun s => s

/-- The declared number of random words is correct. -/
def RandOk (X : Conv n k) : Prop := Fintype.card X.Rand = (2 ^ k) ^ X.rands

instance (X : Conv n k) : Decidable X.IsB2A :=
  inferInstanceAs (Decidable (Implements _ _ _ _))

instance (X : Conv n k) : Decidable X.IsA2B :=
  inferInstanceAs (Decidable (Implements _ _ _ _))

/-- The conversion of a circuit. The declared cost is the cost of the circuit. -/
abbrev ofCircuit (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) : Conv n k :=
  ⟨Fin c.randCount → BitVec k, Option (Cslib.Circuits.Wire c.inputCount c.size),
    c.toGadget (wordInterp k), c.size, c.randCount⟩

theorem ofCircuit_randOk (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n) :
    (ofCircuit c).RandOk := by
  change Fintype.card (Fin c.randCount → BitVec k) = _
  rw [Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr (BitVec.equivFin (m := k)).toEquiv, Fintype.card_fin]

/-- The typed cell of a conversion with the input domain `dI` and the output domain `dO`. -/
abbrev cell (X : Conv n k) (dI dO : Dom) : MCell n k :=
  ⟨⟨Fin 1, Fin 1, X.Rand, X.Wire, X.gadget⟩, fun _ => dI, fun _ => dO, fun s => s, X.gates,
    X.rands⟩

/-- The typed cell of a Boolean to arithmetic conversion. -/
abbrev b2aCell (X : Conv n k) : MCell n k := X.cell .bool .arith

/-- The typed cell of an arithmetic to Boolean conversion. -/
abbrev a2bCell (X : Conv n k) : MCell n k := X.cell .arith .bool

theorem b2aCell_correct {X : Conv n k} (h : X.IsB2A) : X.b2aCell.Correct := h

theorem a2bCell_correct {X : Conv n k} (h : X.IsA2B) : X.a2bCell.Correct := h

theorem cell_isPINI {X : Conv n k} {t : ℕ} (h : IsPINI X.gadget t) (dI dO : Dom) :
    (X.cell dI dO).IsPINI t := h

theorem cell_randOk {X : Conv n k} (h : X.RandOk) (dI dO : Dom) : (X.cell dI dO).RandOk := h

/-! #### The conversions of the library -/

/-- Coron's Boolean to arithmetic conversion, for each share count. -/
abbrev coron (n k : ℕ) : Conv n k := ofCircuit (coronB2A n k)

theorem coron_isB2A (n k : ℕ) : (coron n k).IsB2A := coronB2A_implements n k

theorem coron_isPINI (n k t : ℕ) : IsPINI (coron n k).gadget t :=
  IsSNI.isPINI_each_order (coronB2A_isSNI n k) t

theorem coron_gates (n k : ℕ) : (coron n k).gates = coronGates n + 1 := coronB2A_size n k

theorem coron_rands (n k : ℕ) : (coron n k).rands = coronRand n := rfl

/-- The Boolean to arithmetic conversion of Bettale, Coron, and Zeitoun, for each share count
`n ≥ 1`. -/
abbrev bcz (n k : ℕ) : Conv n k := ofCircuit (bczB2A n k)

theorem bcz_isB2A (n k : ℕ) (hn : 1 ≤ n) : (bcz n k).IsB2A := bczB2A_implements n k hn

theorem bcz_isPINI (n k : ℕ) (hn : 1 ≤ n) (t : ℕ) : IsPINI (bcz n k).gadget t :=
  bczB2A_isPINI n k hn t

theorem bcz_gates (n k : ℕ) : (bcz n k).gates = bczGates n + 1 := bczB2A_size n k

theorem bcz_rands (n k : ℕ) : (bcz n k).rands = bczRand n := rfl

/-- The arithmetic to Boolean conversion of Coron, Großschädl, and Vadnala, for each share
count. -/
abbrev cgv (n k : ℕ) : Conv n k := ofCircuit (cgvA2B n k)

theorem cgv_isA2B (n k : ℕ) : (cgv n k).IsA2B := cgvA2B_implements n k

theorem cgv_isPINI (n k t : ℕ) : IsPINI (cgv n k).gadget t :=
  IsSNI.isPINI_each_order (cgvA2B_isSNI n k) t

theorem cgv_gates (n k : ℕ) : (cgv n k).gates = cgvA2BGates n k + 1 := cgvA2B_size n k

theorem cgv_rands (n k : ℕ) : (cgv n k).rands = cgvA2BRand n k := rfl

/-- The two-share Boolean to arithmetic conversion with one random word. -/
abbrev goubinB2A (k : ℕ) : Conv 2 k := ofCircuit (goubinB2AOneRand k)

theorem goubinB2A_isB2A (k : ℕ) : (goubinB2A k).IsB2A := goubinB2AOneRand_implements k

theorem goubinB2A_isPINI (k t : ℕ) : IsPINI (goubinB2A k).gadget t :=
  goubinB2AOneRand_isPINI k t

theorem goubinB2A_gates (k : ℕ) : (goubinB2A k).gates = 7 := goubinB2AOneRand_size k

theorem goubinB2A_rands (k : ℕ) : (goubinB2A k).rands = 1 := goubinB2AOneRand_randCount k

/-- The two-share arithmetic to Boolean conversion with one random word. -/
abbrev goubinA2B (k : ℕ) : Conv 2 k := ofCircuit (goubinA2BOneRand k)

theorem goubinA2B_isA2B (k : ℕ) : (goubinA2B k).IsA2B := goubinA2BOneRand_implements k

theorem goubinA2B_isPINI (k t : ℕ) : IsPINI (goubinA2B k).gadget t :=
  goubinA2BOneRand_isPINI k t

theorem goubinA2B_gates (k : ℕ) (hk : 1 ≤ k) : (goubinA2B k).gates = 5 * k + 5 :=
  goubinA2BOneRand_size k hk

theorem goubinA2B_rands (k : ℕ) : (goubinA2B k).rands = 1 := goubinA2BOneRand_randCount k

end Conv

end PINIMixed

end Masking
