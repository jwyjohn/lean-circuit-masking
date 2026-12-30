/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.SeparateArithmetic
public import Masking.Explore.PINILimits.ThirteenRows

/-!
# Distinct rows of one arithmetic bit

A row gives the bit for all second shares at a fixed first share.
For a correct two-share A2B with at most g gates, width above
`max 1 B * 2 ^ ((g + 1) / 2)` forces more than 2^B distinct rows
at an arithmetic bit. The bit can depend on the choice of tape.
-/

@[expose] public section

namespace Masking.PINILimits

open Cslib.Circuits A2BCostAlt PINIConv
open scoped Classical

variable {k n g B : ℕ}

/-- A function produced at one bit of an addition, subtraction or negation. -/
def ArithmeticRow (x : BitVec k → BitVec k → Fin n → BitVec k)
    (f : BitVec k → BitVec k → Bool) : {g : ℕ} → Program (wordSignature k) n g → Prop
  | _, .empty => False
  | _, .gate p l => ArithmeticRow x f p ∨ (arithmetic l.op = true ∧ ∃ i : Fin k,
      f = fun a b => ((p.gate l).trace (wordInterp k) (x a b)
        (.gate (Fin.last _))).getLsbD i)

/-- The number of distinct functions of the second share as the first share varies. -/
noncomputable def rowCount (f : BitVec k → BitVec k → Bool) : ℕ :=
  (Finset.univ.image f).card

private theorem encode_rows (f : BitVec k → BitVec k → Bool) (h : rowCount f ≤ 2 ^ B) :
    ∃ S : Finset (BitVec k → Bool), S.card ≤ B ∧
      ∀ a a' b, SameAnswers S a a' → f a b = f a' b := by
  let T := Finset.univ.image f
  have ht : Fintype.card T ≤ Fintype.card (Fin B → Bool) := by
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ht
  let r (a : BitVec k) : T := ⟨f a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  let q (j : Fin B) (a : BitVec k) := e (r a) j
  refine ⟨Finset.univ.image q, Finset.card_image_le.trans (by simp), fun a a' b he => ?_⟩
  have hr : r a = r a' := e.injective (funext fun j =>
    he (q j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  exact congrFun (congrArg Subtype.val hr) b

private theorem decode_rows {f : BitVec k → BitVec k → Bool} {S : Finset (BitVec k → Bool)}
    (hs : S.card ≤ B) (he : ∀ a a' b, SameAnswers S a a' → f a b = f a' b) :
    rowCount f ≤ 2 ^ B := by
  let code (a : BitVec k) (j : S) := j.val a
  let T := Finset.univ.image f
  have h (r : T) : ∃ a, f a = r.val := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp r.property
    exact ⟨a,ha⟩
  choose rep hr using h
  have hi : Function.Injective (fun r => code (rep r)) := by
    intro r s eq
    apply Subtype.ext
    rw [← hr, ← hr]
    exact funext fun b => he _ _ b fun j hj => congrFun eq ⟨j,hj⟩
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) hs)

/-- The minimum number of Boolean questions is the ceiling logarithm of
the largest row count over arithmetic bits. -/
theorem rowBudget_iff_count (x : BitVec k → BitVec k → Fin n → BitVec k)
    (p : Program (wordSignature k) n g) :
    RowBudget B x p ↔ ∀ f, ArithmeticRow x f p → rowCount f ≤ 2 ^ B := by
  induction p with
  | empty => simp [RowBudget, ArithmeticRow]
  | gate p l ih =>
    rw [RowBudget, ih]
    constructor
    · rintro ⟨hp,hl⟩ f (hf | ⟨ha,i,rfl⟩)
      · exact hp f hf
      · obtain ⟨S,hs,he⟩ := hl ha i
        exact decode_rows hs he
    · intro h
      refine ⟨fun f hf => h f (Or.inl hf), fun ha i => ?_⟩
      by_cases hi : i < k
      · exact encode_rows _ (h _ (Or.inr ⟨ha,⟨i,hi⟩,rfl⟩))
      · refine ⟨∅,by simp,fun a a' b _ => ?_⟩
        simp only [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hi)]

/-- Each larger question budget preserves all valid witnesses. -/
theorem HasRowBudget.mono {c : A2BCircuit k} {D : ℕ} (h : HasRowBudget c B) (hd : B ≤ D) :
    HasRowBudget c D := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r, (rowBudget_iff_count _ _).mpr fun f hf => ?_⟩
  exact ((rowBudget_iff_count _ _).mp hr f hf).trans (Nat.pow_le_pow_right (by decide) hd)

/-- Two questions include all separate arithmetic and also a mixed 1-PINI conversion. -/
theorem two_questions_strict :
    (∀ {k : ℕ} {c : A2BCircuit k}, SeparateArithmetic c → HasRowBudget c 2) ∧
    (IsPINIA2B thirteen ∧ HasRowBudget thirteen 2 ∧ ¬ SeparateArithmetic thirteen) :=
  ⟨fun h => h.rows.mono (by decide), thirteen_isPINIA2B, (thirteen_budget_iff 2).mpr le_rfl,
    fun h => (by decide : ¬ 2 ≤ 1) ((thirteen_budget_iff 1).mp h.rows)⟩

/-- A correct two-share A2B at width above `max 1 B * 2 ^ ((g + 1) / 2)`
with at most g gates needs more than 2^B rows at some arithmetic bit
for every choice of tape as a function of the second share. -/
theorem many_rows_of_gate_limit (c : A2BCircuit k)
    (hc : Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
      fun s => s) (hg : c.size ≤ g) (hw : max 1 B * 2 ^ ((g + 1) / 2) < k)
    (r : BitVec k → Fin c.randCount → BitVec k) :
    ∃ f, ArithmeticRow (fun a b => c.inputVec (fun _ => ![a,b]) (r b)) f c.program ∧
      2 ^ B < rowCount f := by
  by_contra! h
  exact hw.not_ge (width_le_of_gate_limit c ⟨r,(rowBudget_iff_count _ _).mpr h⟩ hc hg)

/-- A positive answer to the constant cost question requires a family of
1-PINI circuits with the same exponential row obstruction. -/
theorem many_rows_of_constant_cost (h : A2BConstantCostQuestion) :
    ∃ g : ℕ, ∀ k, ∃ c : A2BCircuit k, IsPINIA2B c ∧ c.size ≤ g ∧
      ∀ B : ℕ, max 1 B * 2 ^ ((g + 1) / 2) < k →
      ∀ r : BitVec k → Fin c.randCount → BitVec k,
      ∃ f, ArithmeticRow (fun a b => c.inputVec (fun _ => ![a,b]) (r b)) f c.program ∧
        2 ^ B < rowCount f := by
  obtain ⟨C,hC⟩ := a2bConstantCostQuestion_iff.mp h
  refine ⟨C + 2,fun k => ?_⟩
  obtain ⟨c,hc,hs⟩ := hC k
  obtain ⟨d,hd,he,_⟩ := exists_pini_of_secure_a2b hc
  have hg : d.size ≤ C + 2 := he.le.trans (Nat.add_le_add_right hs _)
  exact ⟨d,hd,hg,fun _ => many_rows_of_gate_limit d hd.2.1 hg⟩

end Masking.PINILimits
