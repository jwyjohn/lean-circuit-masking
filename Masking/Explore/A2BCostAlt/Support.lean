/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.A2BCostAlt.Structure

/-!
# Bit positions read by word circuits

Negation alone permits an arbitrarily long borrow chain on a secure wire.
For a program without arithmetic gates, the input positions that determine one
position on every wire form a set of size at most two to the number of shifts.
-/

@[expose] public section

namespace Masking.A2BCostAlt

open Cslib.Circuits

variable {k n g : ℕ}

/-- A single arithmetic negation of the second share is secure. -/
theorem neg_secure (k : ℕ) : Secure (k := k) (fun _ r (_ : BitVec k) => -r) :=
  secure_second (fun r _ => -r)

/-- Setting bit `j` in the zero word changes every bit from `j` up in its negation. -/
theorem neg_depends {i j : ℕ} (hji : j ≤ i) (hi : i < k) :
    (-(BitVec.twoPow k j)).getLsbD i ≠ (-(0 : BitVec k)).getLsbD i := by
  rw [BitVec.neg_eq_neg_one_mul, BitVec.neg_one_eq_allOnes, ← BitVec.shiftLeft_eq_mul_twoPow]
  simp [hi, Nat.not_lt.mpr hji]

/-- Both the sum of the masks and the sum with the first share are secure. -/
theorem masked_sum_secure (k : ℕ) :
    Secure (k := k) (fun _ r γ => r + γ) ∧ Secure (k := k) (fun a r γ => a + (r + γ)) := by
  refine ⟨secure_second (· + ·), ?_⟩
  apply secure_pair (fun _ r => r) (fun a r γ => a + (r + γ))
    (fun _ => Function.bijective_id) _ (fun _ b => b)
  intro a r
  exact ⟨fun _ _ h => add_left_cancel (add_left_cancel h),
    fun y => ⟨-r + (-a + y), by simp⟩⟩

/-- For some `r, γ`, changing bit `j` of `a` changes bit `i ≥ j` of the second addition.
The proof takes the fresh word to be zero. -/
theorem masked_sum_depends {i j : ℕ} (hji : j ≤ i) (hi : i < k) :
    ∃ r γ : BitVec k, ((0 : BitVec k) + (r + γ)).getLsbD i ≠
      (BitVec.twoPow k j + (r + γ)).getLsbD i := by
  refine ⟨-BitVec.twoPow k j, 0, ?_⟩
  simpa using neg_depends hji hi

/-- The three operations that can propagate a carry or a borrow. -/
def arithmetic : WordOp k → Bool
  | .neg | .add | .sub => true
  | _ => false

/-- Count both directions of shift. -/
def shift : WordOp k → Bool
  | .shl _ | .shr _ => true
  | _ => false

private def source (i : ℕ) : WordOp k → ℕ
  | .shl d => i - d
  | .shr d => d + i
  | _ => i

private theorem source_eq (i : ℕ) (op : WordOp k) (h : shift op = false) :
    source i op = i := by
  cases op <;> simp [shift, source] at h ⊢

private theorem pointwise (i : ℕ) (op : WordOp k) (ha : arithmetic op = false)
    (x y : Fin ((wordSignature k).Arity op) → BitVec k)
    (h : ∀ j, (x j).getLsbD (source i op) = (y j).getLsbD (source i op)) :
    (wordInterp k op x).getLsbD i = (wordInterp k op y).getLsbD i := by
  cases op <;> simp only [arithmetic, Bool.true_eq_false, source] at ha h
  all_goals simp only [wordInterp, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_or, h]

/-- Input agreement on a set of bit positions, for every input word. -/
def Agree (S : Finset ℕ) (x y : Fin n → BitVec k) : Prop :=
  ∀ a j, j ∈ S → (x a).getLsbD j = (y a).getLsbD j

/-- A single set of at most `2 ^ s` bit positions suffices for all wires at position
`i` in a program with `s` shifts and no arithmetic gates. Each shift doubles the
uniform upper bound by taking the union for the current and source positions. -/
theorem bit_support (p : Program (wordSignature k) n g) (ha : countOps p arithmetic = 0)
    (i : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ 2 ^ countOps p shift ∧ ∀ x y, Agree S x y →
      ∀ w, (p.trace (wordInterp k) x w).getLsbD i =
           (p.trace (wordInterp k) y w).getLsbD i := by
  induction p generalizing i with
  | empty =>
    refine ⟨{i}, by simp, fun x y h w => ?_⟩
    cases w with
    | input a => exact h a i (by simp)
    | gate a => exact Fin.elim0 a
  | @gate g p line ih =>
    rw [countOps_gate, Nat.add_eq_zero_iff] at ha
    have hl : arithmetic line.op = false := by
      cases h : arithmetic line.op <;> simp [h] at ha ⊢
    obtain ⟨S, hS, eS⟩ := ih ha.1 i
    obtain ⟨T, hT, eT⟩ := ih ha.1 (source i line.op)
    let U := if shift line.op then S ∪ T else S
    refine ⟨U, ?_, fun x y h w => ?_⟩
    · rw [countOps_gate]
      unfold U
      split
      · rw [pow_succ, Nat.mul_two]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hS hT)
      · exact hS
    have hs : Agree S x y := fun a j hj => h a j (by unfold U; split <;> simp [hj])
    induction w using Wire.lastCases with
    | castSucc w =>
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact eS x y hs w
    | last =>
      change ((p.gate line).eval (wordInterp k) x (Fin.last g)).getLsbD i =
        ((p.gate line).eval (wordInterp k) y (Fin.last g)).getLsbD i
      rw [Program.eval_gate_last, Program.eval_gate_last]
      unfold Line.eval
      apply pointwise i line.op hl
      intro j
      cases hsh : shift line.op with
      | true =>
        have ht : Agree T x y := fun a l hl => h a l (by simp [U, hsh, hl])
        exact eT x y ht (line.wires j)
      | false =>
        rw [source_eq i _ hsh]
        exact eS x y hs (line.wires j)

private theorem sum_support (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (ha : c.countOps arithmetic = 0) (γ : Fin c.randCount → BitVec k)
    (hc : ∀ x : Fin 1 → Fin 2 → BitVec k, (xorEncoding 2 k).decode
      ((c.toGadget (wordInterp k)).output x γ 0) = (addEncoding 2 (BitVec k)).decode (x 0))
    (i : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ 2 ^ c.countOps shift ∧
      ∀ a b r : BitVec k, (∀ j ∈ S, a.getLsbD j = b.getLsbD j) →
        (a + r).getLsbD i = (b + r).getLsbD i := by
  obtain ⟨S, hS, he⟩ := bit_support c.program ha i
  refine ⟨S, hS, fun a b r h => ?_⟩
  let input (x : BitVec k) := fun _ : Fin 1 => ![x,r]
  have hag : Agree S (c.inputVec (input a) γ) (c.inputVec (input b) γ) := by
    intro u j hj
    simp only [MaskedCircuit.inputVec]
    cases c.src u with
    | inr q => rfl
    | inl p =>
      have hp : p.2 = 0 ∨ p.2 = 1 := by omega
      rcases hp with hp | hp
      · simp only [input, hp, Matrix.cons_val_zero]
        exact h j hj
      · simp [input, hp]
  let out (x : BitVec k) := (c.toGadget (wordInterp k)).output (input x) γ 0
  have same (l : Fin 2) : (out a l).getLsbD i = (out b l).getLsbD i := by
    change (c.wireValue (wordInterp k) (input a) γ (c.out 0 l)).getLsbD i =
      (c.wireValue (wordInterp k) (input b) γ (c.out 0 l)).getLsbD i
    cases c.out 0 l with
    | none => rfl
    | some w => exact he _ _ hag w
  have eq (x : BitVec k) : out x 0 ^^^ out x 1 = x + r := by
    simpa only [out, input, addEncoding, xorEncoding, Fin.sum_univ_two, xorSum_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hc (input x)
  rw [← eq a, ← eq b, BitVec.getLsbD_xor, BitVec.getLsbD_xor, same 0, same 1]

/-- Correctness for one fixed vector of auxiliary words suffices for the bound.
This includes any valid realization of input independent precomputation. -/
theorem fixed_auxiliary_bound (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (ha : c.countOps arithmetic = 0) (γ : Fin c.randCount → BitVec k)
    (hc : ∀ x : Fin 1 → Fin 2 → BitVec k, (xorEncoding 2 k).decode
      ((c.toGadget (wordInterp k)).output x γ 0) = (addEncoding 2 (BitVec k)).decode (x 0)) :
    k ≤ 2 ^ c.countOps shift := by
  obtain ⟨S, hS, he⟩ := sum_support c ha γ hc (k-1)
  have hsub : Finset.range k ⊆ S := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    by_contra hn
    let t := BitVec.twoPow k j
    have eq := he 0 t (-t) (by
      intro l hl
      have hne : j ≠ l := fun e => hn (e.symm ▸ hl)
      simp [t, BitVec.getLsbD_twoPow, hne])
    apply neg_depends (i := k-1) (j := j) (k := k) (by omega) (by omega)
    simpa only [zero_add, add_neg_cancel, neg_zero] using eq
  exact (Finset.card_range k).symm.le.trans ((Finset.card_le_card hsub).trans hS)

/-- For arithmetic to Boolean conversion without arithmetic gates, `s` shifts
require `k ≤ 2 ^ s`. This bound uses only functional correctness. -/
theorem shift_lower_bound (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (ha : c.countOps arithmetic = 0)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s)) : k ≤ 2 ^ c.countOps shift :=
  fixed_auxiliary_bound c ha (fun _ => 0) (fun x => hc x _ 0)

/-- The bound on the number of shifts also bounds the number of gates. -/
theorem size_lower_bound (c : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2)
    (ha : c.countOps arithmetic = 0)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      (fun s => s)) : k ≤ 2 ^ c.size :=
  (shift_lower_bound c ha hc).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (c.countOps_le_size shift))

end Masking.A2BCostAlt
