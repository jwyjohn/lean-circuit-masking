/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Support
public import Masking.Explore.A2BCost.Induction
public import Masking.Explore.PINILimits.Parity

/-!
# A width bound from the rows of arithmetic gates

Choose a tape for each value of the second share. Fix a bit on an arithmetic
gate. For each first share, this bit gives a row indexed by the second share.
Suppose B Boolean functions of the first share determine the row. Then each
arithmetic gate adds at most B functions to the information needed at one bit
position. A shift can double the number of functions. The most significant
bit of the decoded sum needs at least k functions.
-/

@[expose] public section

namespace Masking.PINILimits

open Cslib.Circuits A2BCostAlt

variable {k n g : ℕ}

/-- Agreement on the answers to a finite set of Boolean questions. -/
def SameAnswers (S : Finset (BitVec k → Bool)) (a a' : BitVec k) : Prop :=
  ∀ f ∈ S, f a = f a'

/-- At each arithmetic gate and bit position, at most B Boolean questions
about the first share determine that bit for all second shares. -/
def RowBudget (B : ℕ) (x : BitVec k → BitVec k → Fin n → BitVec k) :
    {g : ℕ} → Program (wordSignature k) n g → Prop
  | _, .empty => True
  | _, .gate p l => RowBudget B x p ∧ (arithmetic l.op = true →
      ∀ i : ℕ, ∃ S : Finset (BitVec k → Bool), S.card ≤ B ∧
        ∀ a a' b, SameAnswers S a a' →
          ((p.gate l).trace (wordInterp k) (x a b) (.gate (Fin.last _))).getLsbD i =
          ((p.gate l).trace (wordInterp k) (x a' b) (.gate (Fin.last _))).getLsbD i)

/-- The tape may depend on the second share. In particular a fixed tape suffices. -/
def HasRowBudget (c : A2BCircuit k) (B : ℕ) : Prop :=
  ∃ r : BitVec k → Fin c.randCount → BitVec k,
    RowBudget B (fun a b => c.inputVec (fun _ => ![a,b]) (r b)) c.program

private theorem rows_injective {a a' : BitVec k}
    (h : ∀ b, (a + b).msb = (a' + b).msb) : a = a' := by
  have h₁ : (a - a').msb = false := by simpa [sub_eq_add_neg] using h (-a')
  have h₂ : (-(a - a')).msb = false := by simpa [sub_eq_add_neg] using (h (-a)).symm
  apply sub_eq_zero.mp
  by_cases hp : 0 < (a - a').toNat
  · rw [BitVec.msb_eq_false_iff_two_mul_lt] at h₁ h₂
    rw [BitVec.toNat_neg_of_pos (show 0#k < a - a' from hp)] at h₂
    omega
  · exact BitVec.toNat_inj.mp (Nat.eq_zero_of_not_pos hp)

/-- The rows of the high bit of addition distinguish all first shares. -/
theorem width_le_card_of_sum_rows (S : Finset (BitVec k → Bool))
    (h : ∀ a a' b, SameAnswers S a a' → (a + b).msb = (a' + b).msb) : k ≤ S.card := by
  let f (a : BitVec k) (j : S) := j.val a
  have hf : Function.Injective f := by
    intro a a' e
    exact rows_injective fun b => h a a' b fun j hj => congrFun e ⟨j, hj⟩
  have he := Fintype.card_le_of_injective f hf
  rw [card_word, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

private def srcBit (i : ℕ) : WordOp k → ℕ
  | .shl d => i - d
  | .shr d => d + i
  | _ => i

private theorem read_bit (i : ℕ) (o : WordOp k) (ha : arithmetic o = false)
    (x y : Fin ((wordSignature k).Arity o) → BitVec k)
    (h : ∀ j, (x j).getLsbD (srcBit i o) = (y j).getLsbD (srcBit i o)) :
    (wordInterp k o x).getLsbD i = (wordInterp k o y).getLsbD i := by
  cases o <;> simp only [arithmetic, Bool.true_eq_false, srcBit] at ha h
  all_goals simp only [wordInterp, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, h]

private theorem questions (p : Program (wordSignature k) n g)
    (x : BitVec k → BitVec k → Fin n → BitVec k) {B : ℕ}
    (hx : ∀ i (a a' b : BitVec k), a.getLsbD i = a'.getLsbD i →
      ∀ j, (x a b j).getLsbD i = (x a' b j).getLsbD i)
    (h : RowBudget B x p) (i : ℕ) :
    ∃ S : Finset (BitVec k → Bool), S.card ≤
      (1 + B * countOps p arithmetic) * 2 ^ countOps p shift ∧
      ∀ a a' b, SameAnswers S a a' → ∀ w, (p.trace (wordInterp k) (x a b) w).getLsbD i =
        (p.trace (wordInterp k) (x a' b) w).getLsbD i := by
  classical
  induction p generalizing i with
  | empty =>
    refine ⟨{fun a => a.getLsbD i}, by simp, fun a a' b ha w => ?_⟩
    cases w with
    | input j => exact hx i a a' b (ha _ (Finset.mem_singleton_self _)) j
    | gate j => exact j.elim0
  | @gate g p l ih =>
    rw [RowBudget] at h
    obtain ⟨S, hs, es⟩ := ih h.1 i
    rw [countOps_gate, countOps_gate]
    cases ha : arithmetic l.op with
    | true =>
      have hn : shift l.op = false := by
        generalize l.op = o at ha ⊢
        cases o <;> simp [arithmetic, shift] at ha ⊢
      obtain ⟨T, ht, et⟩ := h.2 ha i
      refine ⟨S ∪ T, (Finset.card_union_le _ _).trans ((Nat.add_le_add hs ht).trans ?_),
        fun a a' b he w => ?_⟩
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mul_add, mul_one,
          ← Nat.add_assoc, add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) _
      · induction w using Wire.lastCases with
        | castSucc w =>
          rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
          exact es a a' b (fun f hf => he f (Finset.mem_union_left _ hf)) w
        | last => exact et a a' b (fun f hf => he f (Finset.mem_union_right _ hf))
    | false =>
      obtain ⟨T, ht, et⟩ := ih h.1 (srcBit i l.op)
      let U := if shift l.op then S ∪ T else S
      refine ⟨U, ?_, fun a a' b he w => ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, U]
        split
        · rw [pow_succ, ← mul_assoc, Nat.mul_two]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)
        · exact hs
      have e : SameAnswers S a a' := fun f hf => he f (by unfold U; split <;> simp [hf])
      induction w using Wire.lastCases with
      | castSucc w =>
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
        exact es a a' b e w
      | last =>
        change ((p.gate l).eval (wordInterp k) (x a b) (Fin.last g)).getLsbD i =
          ((p.gate l).eval (wordInterp k) (x a' b) (Fin.last g)).getLsbD i
        rw [Program.eval_gate_last, Program.eval_gate_last]
        unfold Line.eval
        apply read_bit i l.op ha
        intro j
        cases hsh : shift l.op with
        | true => exact et a a' b (fun f hf => he f (by simp [U, hsh, hf])) (l.wires j)
        | false =>
          have eq : srcBit i l.op = i := by
            generalize l.op = o at hsh ⊢
            cases o <;> simp [shift, srcBit] at hsh ⊢
          rw [eq]
          exact es a a' b e (l.wires j)

/-- With B Boolean questions for each arithmetic bit, any correct A2B
needs enough shifts and arithmetic gates to distinguish all rows. -/
theorem width_le_of_rowBudget {B : ℕ} (c : A2BCircuit k) (h : HasRowBudget c B)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) : k ≤ (1 + B * c.countOps arithmetic) * 2 ^ c.countOps shift := by
  obtain ⟨r, hr⟩ := h
  let X (a b : BitVec k) := c.inputVec (fun _ => ![a,b]) (r b)
  have hx (i) (a a' b : BitVec k) (ha : a.getLsbD i = a'.getLsbD i) (j) :
      (X a b j).getLsbD i = (X a' b j).getLsbD i := by
    unfold X MaskedCircuit.inputVec
    cases c.src j with
    | inr q => rfl
    | inl p =>
      obtain ⟨l, u⟩ := p
      fin_cases u
      · exact ha
      · rfl
  obtain ⟨S, hS, e⟩ := questions c.program X hx hr (k - 1)
  refine (width_le_card_of_sum_rows S ?_).trans hS
  intro a a' b h
  have he (w) :
      ((c.toGadget (wordInterp k)).wire w (fun _ => ![a,b]) (r b)).getLsbD (k - 1) =
      ((c.toGadget (wordInterp k)).wire w (fun _ => ![a',b]) (r b)).getLsbD (k - 1) := by
    cases w with
    | none => rfl
    | some w => exact e a a' b h w
  have eq (z) := A2BCircuit.out_xor_out hc (fun _ => ![z,b]) (r b)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at eq
  rw [← eq a, ← eq a', BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_xor, BitVec.getLsbD_xor, he, he]

/-- When each arithmetic bit needs one Boolean question, shifts and arithmetic
gates together cost at least the ceiling logarithm of the width. -/
theorem clog_le_of_rowBudget (c : A2BCircuit k) (h : HasRowBudget c 1)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) : Nat.clog 2 k ≤ c.countOps arithmetic + c.countOps shift := by
  apply Nat.clog_le_of_le_pow
  refine (width_le_of_rowBudget c h hc).trans ?_
  rw [pow_add, one_mul, add_comm 1]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)

/-- The bitwise operations with two arguments. -/
def bitwisePair : WordOp k → Bool
  | .xor | .and | .or => true
  | _ => false

private theorem questions_one (p : Program (wordSignature k) n g)
    (x : BitVec k → BitVec k → Fin n → BitVec k)
    (hx : ∀ i (a a' b : BitVec k), a.getLsbD i = a'.getLsbD i →
      ∀ j, (x a b j).getLsbD i = (x a' b j).getLsbD i)
    (h : RowBudget 1 x p) (i : ℕ) (w : Wire n g) :
    ∃ S : Finset (BitVec k → Bool), S.card ≤ 2 ^ countOps p bitwisePair ∧
      ∀ a a' b, SameAnswers S a a' → (p.trace (wordInterp k) (x a b) w).getLsbD i =
        (p.trace (wordInterp k) (x a' b) w).getLsbD i := by
  classical
  induction p generalizing i with
  | empty =>
    cases w with
    | input j =>
      exact ⟨{fun a => a.getLsbD i}, by simp, fun a a' b ha =>
        hx i a a' b (ha _ (Finset.mem_singleton_self _)) j⟩
    | gate j => exact j.elim0
  | @gate g p l ih =>
    rw [RowBudget] at h
    rw [countOps_gate]
    induction w using Wire.lastCases with
    | castSucc w =>
      obtain ⟨S,hs,es⟩ := ih h.1 i w
      refine ⟨S, hs.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)), ?_⟩
      simpa only [Program.trace_gate_castSucc] using es
    | last =>
      cases ha : arithmetic l.op with
      | true =>
        obtain ⟨S,hs,es⟩ := h.2 ha i
        exact ⟨S, hs.trans (Nat.pow_pos (by decide)), es⟩
      | false =>
        choose S hs es using fun j => ih h.1 (srcBit i l.op) (l.wires j)
        refine ⟨Finset.univ.biUnion S, ?_, fun a a' b he => ?_⟩
        · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun j _ => hs j)).trans ?_)
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, pow_add,
            Nat.mul_comm]
          apply Nat.mul_le_mul_left
          generalize l.op = o at ha ⊢
          cases o <;> simp [arithmetic, bitwisePair] at ha ⊢
        · change ((p.gate l).eval (wordInterp k) (x a b) (Fin.last g)).getLsbD i =
            ((p.gate l).eval (wordInterp k) (x a' b) (Fin.last g)).getLsbD i
          rw [Program.eval_gate_last, Program.eval_gate_last]
          unfold Line.eval
          apply read_bit i l.op ha
          exact fun j => es j a a' b fun f hf =>
            he f (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hf⟩)

/-- A single output bit can combine two sets of answers only at a binary
bitwise gate. The final XOR of the shares costs one extra combination. -/
theorem clog_le_bitwise_of_rowBudget (c : A2BCircuit k) (h : HasRowBudget c 1)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) : Nat.clog 2 k ≤ c.countOps bitwisePair + 1 := by
  classical
  obtain ⟨r, hr⟩ := h
  let X (a b : BitVec k) := c.inputVec (fun _ => ![a,b]) (r b)
  have hx (i) (a a' b : BitVec k) (ha : a.getLsbD i = a'.getLsbD i) (j) :
      (X a b j).getLsbD i = (X a' b j).getLsbD i := by
    unfold X MaskedCircuit.inputVec
    cases c.src j with
    | inr q => rfl
    | inl p =>
      obtain ⟨l, u⟩ := p
      fin_cases u
      · exact ha
      · rfl
  have port (j : Fin 2) : ∃ S : Finset (BitVec k → Bool), S.card ≤ 2 ^ c.countOps bitwisePair ∧
      ∀ a a' b, SameAnswers S a a' →
        ((c.toGadget (wordInterp k)).wire (c.out 0 j) (fun _ => ![a,b]) (r b)).getLsbD (k - 1) =
        ((c.toGadget (wordInterp k)).wire (c.out 0 j) (fun _ => ![a',b]) (r b)).getLsbD (k - 1) := by
    cases c.out 0 j with
    | none => exact ⟨∅, by simp, fun _ _ _ _ => rfl⟩
    | some w => exact questions_one c.program X hx hr (k-1) w
  obtain ⟨S,hs,es⟩ := port 0
  obtain ⟨T,ht,et⟩ := port 1
  apply Nat.clog_le_of_le_pow
  rw [pow_succ, Nat.mul_two]
  refine (width_le_card_of_sum_rows (S ∪ T) ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht))
  intro a a' b h
  have eq (z) := A2BCircuit.out_xor_out hc (fun _ => ![z,b]) (r b)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at eq
  rw [← eq a, ← eq a', BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    es a a' b (fun f hf => h f (Finset.mem_union_left _ hf)),
    et a a' b (fun f hf => h f (Finset.mem_union_right _ hf))]

private theorem count_three (p : Program (wordSignature k) n g) :
    countOps p arithmetic + countOps p shift + countOps p bitwisePair ≤ g := by
  induction p with
  | empty => exact le_rfl
  | gate p l ih =>
    rw [countOps_gate, countOps_gate, countOps_gate]
    generalize l.op = o
    cases o <;> simp only [arithmetic, shift, bitwisePair, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- The two logarithmic costs use disjoint kinds of gates. -/
theorem two_clog_le_of_rowBudget (c : A2BCircuit k) (h : HasRowBudget c 1)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) : 2 * Nat.clog 2 k ≤ c.size + 1 := by
  have ha := clog_le_of_rowBudget c h hc
  have hb := clog_le_bitwise_of_rowBudget c h hc
  have ht : c.countOps arithmetic + c.countOps shift + c.countOps bitwisePair ≤ c.size :=
    count_three c.program
  omega

private theorem questions_many (p : Program (wordSignature k) n g)
    (x : BitVec k → BitVec k → Fin n → BitVec k)
    (hx : ∀ i (a a' b : BitVec k), a.getLsbD i = a'.getLsbD i →
      ∀ j, (x a b j).getLsbD i = (x a' b j).getLsbD i)
    {B : ℕ} (h : RowBudget B x p) (i : ℕ) (w : Wire n g) :
    ∃ S : Finset (BitVec k → Bool), S.card ≤ max 1 B * 2 ^ countOps p bitwisePair ∧
      ∀ a a' b, SameAnswers S a a' → (p.trace (wordInterp k) (x a b) w).getLsbD i =
        (p.trace (wordInterp k) (x a' b) w).getLsbD i := by
  classical
  induction p generalizing i with
  | empty =>
    cases w with
    | input j =>
      exact ⟨{fun a => a.getLsbD i}, by simp, fun a a' b ha =>
        hx i a a' b (ha _ (Finset.mem_singleton_self _)) j⟩
    | gate j => exact j.elim0
  | @gate g p l ih =>
    rw [RowBudget] at h
    rw [countOps_gate]
    induction w using Wire.lastCases with
    | castSucc w =>
      obtain ⟨S,hs,es⟩ := ih h.1 i w
      refine ⟨S, hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_add_right ..))), ?_⟩
      simpa only [Program.trace_gate_castSucc] using es
    | last =>
      cases ha : arithmetic l.op with
      | true =>
        obtain ⟨S,hs,es⟩ := h.2 ha i
        exact ⟨S, hs.trans ((le_max_right 1 B).trans (Nat.le_mul_of_pos_right _
          (Nat.pow_pos (by decide)))), es⟩
      | false =>
        choose S hs es using fun j => ih h.1 (srcBit i l.op) (l.wires j)
        refine ⟨Finset.univ.biUnion S, ?_, fun a a' b he => ?_⟩
        · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun j _ => hs j)).trans ?_)
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, pow_add,
            Nat.mul_comm, ← Nat.mul_assoc (max 1 B)]
          apply Nat.mul_le_mul_left
          generalize l.op = o at ha ⊢
          cases o <;> simp [arithmetic, bitwisePair] at ha ⊢
        · change ((p.gate l).eval (wordInterp k) (x a b) (Fin.last g)).getLsbD i =
            ((p.gate l).eval (wordInterp k) (x a' b) (Fin.last g)).getLsbD i
          rw [Program.eval_gate_last, Program.eval_gate_last]
          unfold Line.eval
          apply read_bit i l.op ha
          exact fun j => es j a a' b fun f hf =>
            he f (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hf⟩)

/-- In a correct A2B with budget B, each leaf of the binary bitwise
expression uses at most max 1 B questions. An arithmetic bit has at most
2^B distinct rows. The final decoding XOR adds one level. -/
theorem width_le_bitwise_of_budget {B : ℕ} (c : A2BCircuit k) (h : HasRowBudget c B)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) : k ≤ max 1 B * 2 ^ (c.countOps bitwisePair + 1) := by
  classical
  obtain ⟨r, hr⟩ := h
  let X (a b : BitVec k) := c.inputVec (fun _ => ![a,b]) (r b)
  have hx (i) (a a' b : BitVec k) (ha : a.getLsbD i = a'.getLsbD i) (j) :
      (X a b j).getLsbD i = (X a' b j).getLsbD i := by
    unfold X MaskedCircuit.inputVec
    cases c.src j with
    | inr q => rfl
    | inl p =>
      obtain ⟨l, u⟩ := p
      fin_cases u
      · exact ha
      · rfl
  have port (j : Fin 2) : ∃ S : Finset (BitVec k → Bool),
      S.card ≤ max 1 B * 2 ^ c.countOps bitwisePair ∧ ∀ a a' b, SameAnswers S a a' →
        ((c.toGadget (wordInterp k)).wire (c.out 0 j) (fun _ => ![a,b]) (r b)).getLsbD (k - 1) =
        ((c.toGadget (wordInterp k)).wire (c.out 0 j) (fun _ => ![a',b]) (r b)).getLsbD (k - 1) := by
    cases c.out 0 j with
    | none => exact ⟨∅, by simp, fun _ _ _ _ => rfl⟩
    | some w => exact questions_many c.program X hx hr (k-1) w
  obtain ⟨S,hs,es⟩ := port 0
  obtain ⟨T,ht,et⟩ := port 1
  rw [pow_succ, ← mul_assoc, Nat.mul_two]
  refine (width_le_card_of_sum_rows (S ∪ T) ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht))
  intro a a' b h
  have eq (z) := A2BCircuit.out_xor_out hc (fun _ => ![z,b]) (r b)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at eq
  rw [← eq a, ← eq a', BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    es a a' b (fun f hf => h f (Finset.mem_union_left _ hf)),
    et a a' b (fun f hf => h f (Finset.mem_union_right _ hf))]

/-- Shifts and arithmetic operations can double the initial question budget
at most once per gate. -/
theorem width_le_arithmetic_of_budget {B : ℕ} (c : A2BCircuit k) (h : HasRowBudget c B)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) : k ≤ max 1 B * 2 ^ (c.countOps arithmetic + c.countOps shift) := by
  refine (width_le_of_rowBudget c h hc).trans ?_
  rw [pow_add, ← mul_assoc]
  apply Nat.mul_le_mul_right
  refine le_trans ?_ (Nat.mul_le_mul_left (max 1 B) (Nat.lt_two_pow_self (n := c.countOps arithmetic)))
  rw [Nat.mul_succ, add_comm _ (max 1 B)]
  exact Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_right _ (le_max_right ..))

/-- Each of two disjoint gate counts must cover the width divided by the
question budget. Rounding occurs after the division. -/
theorem two_clog_le_of_budget {B : ℕ} (c : A2BCircuit k) (h : HasRowBudget c B)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) : 2 * Nat.clog 2 ((k + (max 1 B - 1)) / max 1 B) ≤ c.size + 1 := by
  have bound (m : ℕ) (hm : k ≤ max 1 B * 2 ^ m) :
      Nat.clog 2 ((k + (max 1 B - 1)) / max 1 B) ≤ m := by
    apply Nat.clog_le_of_le_pow
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, mul_comm]
    omega
  have ha := bound _ (width_le_arithmetic_of_budget c h hc)
  have hb := bound _ (width_le_bitwise_of_budget c h hc)
  have ht : c.countOps arithmetic + c.countOps shift + c.countOps bitwisePair ≤ c.size :=
    count_three c.program
  omega

/-- A correct two-share A2B with at most g gates and row budget B has
width at most `max 1 B * 2 ^ ((g + 1) / 2)`. -/
theorem width_le_of_gate_limit {B g : ℕ} (c : A2BCircuit k) (h : HasRowBudget c B)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) (hg : c.size ≤ g) : k ≤ max 1 B * 2 ^ ((g + 1) / 2) := by
  have ht : c.countOps arithmetic + c.countOps shift + c.countOps bitwisePair ≤ c.size :=
    count_three c.program
  by_cases ha : c.countOps arithmetic + c.countOps shift ≤ (g + 1) / 2
  · exact (width_le_arithmetic_of_budget c h hc).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha))
  · exact (width_le_bitwise_of_budget c h hc).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

end Masking.PINILimits
