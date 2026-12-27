/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution
public import Masking.Explore.RandomFreeB2A.Execution
public import Masking.Explore.RandomFreeB2A.WordValues

/-!
# The circuit of the word-level conversion and its wire values

The file `Masking.Explore.RandomFreeB2A.Word` describes the construction and gives the results.
This file gives the circuit and connects each wire with its function.

## Main definitions

* `Masking.RandomFreeB2A.clearLowM`, `Masking.RandomFreeB2A.shiftedGoubinM`,
  `Masking.RandomFreeB2A.selectLowM`: the three steps of the program.
* `Masking.RandomFreeB2A.wordB2A k`: the circuit.
* `Masking.RandomFreeB2A.wordFns k`: the list of the functions that the wires compute.

## Main statements

* `Masking.RandomFreeB2A.wordB2A_run`: the wires of the circuit have the values of `wordFns`.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

open Cslib.Circuits

variable {k : ℕ}

/-! ### The circuit -/

section Program

variable {N : ℕ}

/-- Step 1: the two shares with bit 0 set to 0. This step has 3 gates. -/
def clearLowM (a r : WireId) : BuildM (wordSignature k) N (WireId × WireId) := do
  let c ← Word.const (~~~1#k)
  let a' ← Word.and a c
  let r' ← Word.and r c
  pure (a', r')

/-- Step 2: the steps of Goubin's conversion for the shares `a'` and `r'` with the mask `γ = a <<< 1`
in place of a random word. The XOR after the first subtraction uses the original share `a` and
not `a'`. Thus the result has bit 0 of `a`. This step has 8 gates. -/
def shiftedGoubinM (a a' r' : WireId) : BuildM (wordSignature k) N WireId := do
  let γ ← Word.shl a 1
  let t ← Word.xor a' γ
  let t ← Word.sub t γ
  let t ← Word.xor t a
  let g ← Word.xor γ r'
  let u ← Word.xor a' g
  let u ← Word.sub u g
  Word.xor u t

/-- Step 3: the correction for bit 0. The result is `w - 2 * r_0` if bit 0 of `a` is 1, and `w`
if bit 0 of `a` is 0. This step has 9 gates. -/
def selectLowM (a r a' r' w : WireId) : BuildM (wordSignature k) N WireId := do
  let a₀ ← Word.xor a a'
  let m ← Word.neg a₀
  let r₀ ← Word.xor r r'
  let d ← Word.shl r₀ 1
  let v ← Word.sub w d
  let p ← Word.and v m
  let n ← Word.not m
  let q ← Word.and w n
  Word.xor p q

end Program

/-- The program of the word-level conversion without randomness.
The inputs are the Boolean shares `a` and `r`. The outputs are the arithmetic shares `A` and
`r`. -/
def wordB2ABody (k : ℕ) : BuildM (wordSignature k) (1 * 2 + 0) (List (List WireId)) := do
  let a := shareId 2 0 0
  let r := shareId 2 0 1
  let p ← clearLowM a r
  let w ← shiftedGoubinM a p.1 p.2
  let b ← selectLowM a r p.1 p.2 w
  pure [[b, r]]

/-- The word-level conversion from Boolean masking to arithmetic masking modulo `2 ^ k` without
randomness. -/
def wordB2A (k : ℕ) : MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 0 (wordB2ABody k)

/-! ### One gate -/

/-- The wires of the state have the values `vs`, in the sequence of the identifiers. -/
structure Values {n : ℕ} (s : BuildState (wordSignature k) n) (x : Fin n → BitVec k)
    (vs : List (BitVec k)) : Prop where
  len : vs.length = n + s.size
  get : ∀ i v, vs[i]? = some v → val (wordInterp k) s x i = v

namespace Values

variable {n : ℕ} {s : BuildState (wordSignature k) n} {x : Fin n → BitVec k}
  {vs : List (BitVec k)}

/-- The effect of one gate. The number `m` is the identifier of the new wire. The list `us` has
the values of the arguments. -/
theorem gate (h : Values s x vs) (m : ℕ) (o : WordOp k) (args : List WireId)
    (us : List (BitVec k)) (hm : vs.length = m) (ha : args.length = (wordSignature k).Arity o)
    (hu : args.map (vs[·]?) = us.map some) :
    ∃ t, emitL o args s = (m, t) ∧
      Values t x (vs ++ [wordInterp k o fun i => us.getD i.val 0]) := by
  have hl : args.length = us.length := by simpa using congrArg List.length hu
  have hg (i : ℕ) (hi : i < args.length) : vs[args[i]]? = some (us[i]'(hl ▸ hi)) := by
    have e := congrArg (·[i]?) hu
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi : i < us.length)] using e
  have hb : ∀ a ∈ args, a < n + s.size := by
    intro a ham
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ham
    rw [← h.len]
    exact (List.getElem?_eq_some_iff.mp (hg i hi)).1
  obtain ⟨t, et, ht, vt⟩ := run_emitL (wordInterp k) (fun _ => true) s o args ha hb
  refine ⟨t, by rw [et, ← hm, h.len], by simp [h.len, ht.size, Nat.add_assoc], ?_⟩
  intro i v hv
  by_cases hi : i < vs.length
  · rw [List.getElem?_append_left hi] at hv
    rw [ht.old x i (h.len ▸ hi)]
    exact h.get i v hv
  · have hi' : i = vs.length := by
      have hlt := (List.getElem?_eq_some_iff.mp hv).1
      rw [List.length_append, List.length_singleton] at hlt
      exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.le_of_not_lt hi)
    subst hi'
    rw [List.getElem?_append_right (Nat.le_refl vs.length), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hv
    rw [← hv, h.len, vt]
    congr 1
    funext j
    have hj : j.val < args.length := ha.symm ▸ j.isLt
    rw [← List.getElem_eq_getD (h := hj), h.get _ _ (hg j.val hj),
      ← List.getElem_eq_getD (h := (hl ▸ hj : j.val < us.length))]

variable {u v : BitVec k}

theorem xor (h : Values s x vs) (m i j : ℕ) (hm : vs.length = m) (hi : vs[i]? = some u)
    (hj : vs[j]? = some v) :
    ∃ t, Word.xor i j s = (m, t) ∧ Values t x (vs ++ [u ^^^ v]) :=
  h.gate m .xor [i, j] [u, v] hm rfl (by simp only [List.map_cons, List.map_nil, hi, hj])

theorem and (h : Values s x vs) (m i j : ℕ) (hm : vs.length = m) (hi : vs[i]? = some u)
    (hj : vs[j]? = some v) :
    ∃ t, Word.and i j s = (m, t) ∧ Values t x (vs ++ [u &&& v]) :=
  h.gate m .and [i, j] [u, v] hm rfl (by simp only [List.map_cons, List.map_nil, hi, hj])

theorem or (h : Values s x vs) (m i j : ℕ) (hm : vs.length = m) (hi : vs[i]? = some u)
    (hj : vs[j]? = some v) :
    ∃ t, Word.or i j s = (m, t) ∧ Values t x (vs ++ [u ||| v]) :=
  h.gate m .or [i, j] [u, v] hm rfl (by simp only [List.map_cons, List.map_nil, hi, hj])

theorem sub (h : Values s x vs) (m i j : ℕ) (hm : vs.length = m) (hi : vs[i]? = some u)
    (hj : vs[j]? = some v) :
    ∃ t, Word.sub i j s = (m, t) ∧ Values t x (vs ++ [u - v]) :=
  h.gate m .sub [i, j] [u, v] hm rfl (by simp only [List.map_cons, List.map_nil, hi, hj])

theorem not (h : Values s x vs) (m i : ℕ) (hm : vs.length = m) (hi : vs[i]? = some u) :
    ∃ t, Word.not i s = (m, t) ∧ Values t x (vs ++ [~~~u]) :=
  h.gate m .not [i] [u] hm rfl (by simp only [List.map_cons, List.map_nil, hi])

theorem neg (h : Values s x vs) (m i : ℕ) (hm : vs.length = m) (hi : vs[i]? = some u) :
    ∃ t, Word.neg i s = (m, t) ∧ Values t x (vs ++ [-u]) :=
  h.gate m .neg [i] [u] hm rfl (by simp only [List.map_cons, List.map_nil, hi])

theorem shl (h : Values s x vs) (m i l : ℕ) (hm : vs.length = m) (hi : vs[i]? = some u) :
    ∃ t, Word.shl i l s = (m, t) ∧ Values t x (vs ++ [u <<< l]) :=
  h.gate m (.shl l) [i] [u] hm rfl (by simp only [List.map_cons, List.map_nil, hi])

theorem const (h : Values s x vs) (m : ℕ) (c : BitVec k) (hm : vs.length = m) :
    ∃ t, Word.const c s = (m, t) ∧ Values t x (vs ++ [c]) :=
  h.gate m (.const c) [] [] hm rfl rfl

end Values

/-! ### The three steps

Each lemma has variables for the values of the earlier wires. -/

section Steps

variable {n : ℕ} {s : BuildState (wordSignature k) n} {x : Fin n → BitVec k}

theorem run_clearLowM {a r : BitVec k} (h : Values s x [a, r]) :
    ∃ t, clearLowM 0 1 s = ((3, 4), t) ∧
      Values t x ([a, r] ++ [~~~1#k, clearLow a, clearLow r]) := by
  obtain ⟨_, e₁, h⟩ := h.const 2 (~~~1#k) rfl
  obtain ⟨_, e₂, h⟩ := h.and 3 0 2 rfl rfl rfl
  obtain ⟨t, e₃, h⟩ := h.and 4 1 2 rfl rfl rfl
  exact ⟨t, by simp only [clearLowM, BuildM.bind_apply, BuildM.pure_apply, e₁, e₂, e₃], h⟩

theorem run_shiftedGoubinM {a r c a' r' : BitVec k} (h : Values s x [a, r, c, a', r']) :
    ∃ t, shiftedGoubinM 0 3 4 s = (12, t) ∧
      Values t x ([a, r, c, a', r'] ++ [a <<< 1, a' ^^^ a <<< 1, goubinPhi a' (a <<< 1),
        goubinPhi a' (a <<< 1) ^^^ a, a <<< 1 ^^^ r', a' ^^^ (a <<< 1 ^^^ r'),
        goubinPhi a' (a <<< 1 ^^^ r'),
        goubinPhi a' (a <<< 1 ^^^ r') ^^^ (goubinPhi a' (a <<< 1) ^^^ a)]) := by
  obtain ⟨_, e₁, h⟩ := h.shl 5 0 1 rfl rfl
  obtain ⟨_, e₂, h⟩ := h.xor 6 3 5 rfl rfl rfl
  obtain ⟨_, e₃, h⟩ := h.sub 7 6 5 rfl rfl rfl
  obtain ⟨_, e₄, h⟩ := h.xor 8 7 0 rfl rfl rfl
  obtain ⟨_, e₅, h⟩ := h.xor 9 5 4 rfl rfl rfl
  obtain ⟨_, e₆, h⟩ := h.xor 10 3 9 rfl rfl rfl
  obtain ⟨_, e₇, h⟩ := h.sub 11 10 9 rfl rfl rfl
  obtain ⟨t, e₈, h⟩ := h.xor 12 11 8 rfl rfl rfl
  exact ⟨t, by simp only [shiftedGoubinM, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈], h⟩

theorem run_selectLowM {a r c a' r' v₅ v₆ v₇ v₈ v₉ v₁₀ v₁₁ w : BitVec k}
    (h : Values s x [a, r, c, a', r', v₅, v₆, v₇, v₈, v₉, v₁₀, v₁₁, w]) :
    ∃ t, selectLowM 0 1 3 4 12 s = (21, t) ∧
      Values t x ([a, r, c, a', r', v₅, v₆, v₇, v₈, v₉, v₁₀, v₁₁, w] ++
        [a ^^^ a', -(a ^^^ a'), r ^^^ r', (r ^^^ r') <<< 1, w - (r ^^^ r') <<< 1,
          (w - (r ^^^ r') <<< 1) &&& -(a ^^^ a'), ~~~(-(a ^^^ a')), w &&& ~~~(-(a ^^^ a')),
          ((w - (r ^^^ r') <<< 1) &&& -(a ^^^ a')) ^^^ (w &&& ~~~(-(a ^^^ a')))]) := by
  obtain ⟨_, e₁, h⟩ := h.xor 13 0 3 rfl rfl rfl
  obtain ⟨_, e₂, h⟩ := h.neg 14 13 rfl rfl
  obtain ⟨_, e₃, h⟩ := h.xor 15 1 4 rfl rfl rfl
  obtain ⟨_, e₄, h⟩ := h.shl 16 15 1 rfl rfl
  obtain ⟨_, e₅, h⟩ := h.sub 17 12 16 rfl rfl rfl
  obtain ⟨_, e₆, h⟩ := h.and 18 17 14 rfl rfl rfl
  obtain ⟨_, e₇, h⟩ := h.not 19 14 rfl rfl
  obtain ⟨_, e₈, h⟩ := h.and 20 12 19 rfl rfl rfl
  obtain ⟨t, e₉, h⟩ := h.xor 21 18 20 rfl rfl rfl
  exact ⟨t, by simp only [selectLowM, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉], h⟩

end Steps

/-! ### The complete circuit -/

/-- The input vector of the circuit for the sharing `x`. -/
abbrev wordInputs (x : Fin 1 → Fin 2 → BitVec k) : Fin (1 * 2 + 0) → BitVec k :=
  stdInputs x (Fin.elim0 : Fin 0 → BitVec k)

/-- The functions that the wires compute, in the sequence of the identifiers. -/
def wordFns (k : ℕ) : List (BitVec k → BitVec k → BitVec k) :=
  [fun a _ => a,
   fun _ r => r,
   fun _ _ => ~~~1#k,
   fun a _ => clearLow a,
   fun _ r => clearLow r,
   fun a _ => a <<< 1,
   fun a _ => clearLow a ^^^ a <<< 1,
   fun a _ => goubinPhi (clearLow a) (a <<< 1),
   fun a _ => goubinPhi (clearLow a) (a <<< 1) ^^^ a,
   fun a r => a <<< 1 ^^^ clearLow r,
   fun a r => clearLow a ^^^ (a <<< 1 ^^^ clearLow r),
   fun a r => goubinPhi (clearLow a) (a <<< 1 ^^^ clearLow r),
   fun a r => wordW a r,
   fun a _ => lowBit a,
   fun a _ => -lowBit a,
   fun _ r => lowBit r,
   fun _ r => lowBit r <<< 1,
   fun a r => wordV a r,
   fun a r => wordV a r &&& -lowBit a,
   fun a _ => ~~~(-lowBit a),
   fun a r => wordW a r &&& ~~~(-lowBit a),
   goubinPhi]

theorem wordB2A_init (x : Fin 1 → Fin 2 → BitVec k) :
    Values (BuildState.empty (wordSignature k) (1 * 2 + 0)) (wordInputs x) [x 0 0, x 0 1] := by
  refine ⟨rfl, fun i v hv => ?_⟩
  match i with
  | 0 => exact (val_share (wordInterp k) _ x _ 0 0).trans (Option.some.inj hv)
  | 1 => exact (val_share (wordInterp k) _ x _ 0 1).trans (Option.some.inj hv)
  | i + 2 => simp at hv

/-- The run of the program: the wires of the output shares and the value of each wire. -/
theorem wordB2A_run (x : Fin 1 → Fin 2 → BitVec k) :
    ∃ t, (wordB2ABody k).run' = ([[21, 1]], t) ∧
      Values t (wordInputs x) ((wordFns k).map fun f => f (x 0 0) (x 0 1)) := by
  obtain ⟨_, e₁, h⟩ := run_clearLowM (wordB2A_init x)
  obtain ⟨_, e₂, h⟩ := run_shiftedGoubinM h
  rw [wordW_eq] at h
  obtain ⟨t, e₃, h⟩ := run_selectLowM h
  have hb := select_eq (x 0 0) (x 0 1)
  simp only [wordV, lowBit] at hb
  rw [hb] at h
  refine ⟨t, ?_, h⟩
  have i₀ : shareId 2 0 0 = 0 := rfl
  have i₁ : shareId 2 0 1 = 1 := rfl
  simp only [BuildM.run', wordB2ABody, BuildM.bind_apply, BuildM.pure_apply, i₀, i₁, e₁, e₂, e₃]

/-- The value of each wire. -/
theorem wordB2A_values (x : Fin 1 → Fin 2 → BitVec k) :
    Values (wordB2ABody k).run'.2 (wordInputs x)
      ((wordFns k).map fun f => f (x 0 0) (x 0 1)) := by
  obtain ⟨t, e, h⟩ := wordB2A_run x
  rw [e]
  exact h

end Masking.RandomFreeB2A
