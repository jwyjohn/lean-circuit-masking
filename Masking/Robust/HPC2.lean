/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution
public import Masking.Robust.ConeTrace
public import Masking.Robust.HPC2Coupling
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# The gadget HPC2 with `n` shares

This file defines the AND gadget HPC2 on bits for each number `n` of shares. It proves that the
gadget computes the AND of the secrets and that it is glitch-robust PINI for each order.

The source of the program is Algorithm 1 of Cassiers and Standaert. There is one random bit
`r {i, j}` for each unordered pair of different indices. For each index `i`:

* `u i j = ¬ a_i ∧ Reg[r {i, j}]` and `v i j = b_j ⊕ r {i, j}`, for each `j ≠ i`;
* `c_i = Reg[a_i ∧ Reg[b_i]] ⊕ ⨁_{j ≠ i} (Reg[u i j] ⊕ Reg[a_i ∧ Reg[v i j]])`.

The program computes each register separately. It adds the terms for the indices `j` one after
the other. For `n = 2` the circuit is `Masking.hpc2` (`Masking.hpc2Shares_two`).

## Main definitions

* `Masking.hpc2Shares n`: the circuit with registers.

## Main statements

* `Masking.hpc2Shares_buildOk`, `Masking.hpc2Shares_size`, `Masking.hpc2Shares_regCount`: the build
  is correct, and the circuit has `4 n + 9 n (n - 1)` gates. The number of registers is
  `2 n + 4 n (n - 1)`.
* `Masking.hpc2Shares_implements`: the gadget computes the AND of the secrets.
* `Masking.hpc2Shares_isRobustPINI`: the gadget is glitch-robust PINI for each order.
* `Masking.hpc2Shares_isRobustProbingSecure`: with `n + 1` shares, the gadget is glitch-robust
  `n`-probing secure.
* `Masking.hpc2Shares_two`: for two shares, the circuit is `Masking.hpc2`.

## Method

The proof follows the program with the statements of `Masking.Robust.ConeTrace`. For each wire it
finds a label of `Masking.HPC2.Label` such that the glitch-extended probe on this wire observes
functions of the labelled bits only. Then `Masking.HPC2.exists_shift` gives the simulation.

## References

* G. Cassiers, F.-X. Standaert, *Provably Secure Hardware Masking in the Transition- and
  Glitch-Robust Probing Model: Better Safe than Sorry*, TCHES 2021 (2), Algorithm 1.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

namespace HPC2

/-! ### The program -/

/-- The term for one pair `(i, j)`, and its addition to the partial sum `c`. The arguments are the
wires of `a_i`, `¬ a_i`, `b_j`, `r {i, j}`, and `c`. -/
def crossM {inputCount : ℕ} (ai na bj r c : WireId) :
    BuildM (regSignature boolSignature) inputCount WireId := do
  let r' ← RegBit.reg r
  let u ← RegBit.and na r'
  let u' ← RegBit.reg u
  let v ← RegBit.xor bj r
  let v' ← RegBit.reg v
  let w ← RegBit.and ai v'
  let w' ← RegBit.reg w
  let s ← RegBit.xor u' w'
  RegBit.xor c s

/-- The output share with the index `i`. -/
def rowM {inputCount : ℕ} (n i : ℕ) : BuildM (regSignature boolSignature) inputCount WireId := do
  let bi' ← RegBit.reg (shareId n 1 i)
  let p ← RegBit.and (shareId n 0 i) bi'
  let p' ← RegBit.reg p
  let na ← RegBit.not (shareId n 0 i)
  ((List.range n).filter (· ≠ i)).foldlM
    (fun c j => crossM (shareId n 0 i) na (shareId n 1 j) (randId 2 n (pairId i j)) c) p'

/-- The program of the gadget HPC2 with `n` shares. -/
def body (n : ℕ) :
    BuildM (regSignature boolSignature) (2 * n + n * (n - 1) / 2) (List (List WireId)) := do
  let _ ← freshRands (randId 2 n 0) (n * (n - 1) / 2)
  let cs ← (List.range n).mapM (rowM n)
  pure [cs]

end HPC2

/-- The gadget HPC2 with `n` shares on bits. -/
def hpc2Shares (n : ℕ) : RegisterCircuit (regSignature boolSignature) (Fin 2) (Fin 1) n n :=
  (MaskedCircuit.build 2 n n 1 (n * (n - 1) / 2) (HPC2.body n)).withRegs

namespace HPC2

open ConeTrace

/-! ### The values -/

variable {n R : ℕ}

/-- The circuit input with the identifier `a`. -/
def inp (a : ℕ) : Fun (2 * n + R) := fun y => if h : a < 2 * n + R then y ⟨a, h⟩ else false

/-- The share `a_i`. -/
def inA (i : ℕ) : Fun (2 * n + R) := inp (shareId n 0 i)

/-- The share `b_i`. -/
def inB (i : ℕ) : Fun (2 * n + R) := inp (shareId n 1 i)

/-- The random bit of the pair `{i, j}`. -/
def inR (i j : ℕ) : Fun (2 * n + R) := inp (randId 2 n (pairId i j))

/-- The term for the pair `(i, j)`. -/
def term (i j : ℕ) : Fun (2 * n + R) := fun y =>
  (!inA i y && inR i j y) ^^ (inA i y && (inB j y ^^ inR i j y))

/-- The value of the output share `i`. -/
def row (i : ℕ) : Fun (2 * n + R) := fun y =>
  ((List.range n).filter (· ≠ i)).foldl (fun c j => c ^^ term i j y) (inA i y && inB i y)

/-- The input vectors `y` and `y'` have the same labelled bits. -/
def Same : Label n → (Fin (2 * n + R) → Bool) → (Fin (2 * n + R) → Bool) → Prop
  | .out i, y, y' => inA i y = inA i y' ∧ inB i y = inB i y' ∧ ∀ j : Fin n, i ≠ j →
      (inR i j y ^^ (inA i y && inB j y)) = (inR i j y' ^^ (inA i y' && inB j y'))
  | .cross i j _ t, y, y' => inA i y = inA i y' ∧ inB i y = inB i y' ∧
      (inR i j y ^^ (t && inB j y)) = (inR i j y' ^^ (t && inB j y'))

/-- The functions of the labelled bits. -/
def seen (l : Label n) : Set (Fun (2 * n + R)) := {f | ∀ y y', Same l y y' → f y = f y'}

/-- The sets of functions that have one label. -/
def labelled : Set (Set (Fun (2 * n + R))) := {S | ∃ l : Label n, S ⊆ seen l}

/-- A set of functions of the bits with the label `l` has a label. -/
theorem labelled_of {S : Set (Fun (2 * n + R))} (l : Label n) (h : S ⊆ seen l) :
    S ∈ (labelled : Set (Set (Fun (2 * n + R)))) := ⟨l, h⟩

/-- The label `out i` includes the share `a_i`. -/
theorem seen_inA (i : Fin n) : (inA i : Fun (2 * n + R)) ∈ seen (.out i) := fun _ _ h => h.1

/-- The label `out i` includes the share `b_i`. -/
theorem seen_inB (i : Fin n) : (inB i : Fun (2 * n + R)) ∈ seen (.out i) := fun _ _ h => h.2.1

/-- The label `cross i j` includes the share `a_i`. -/
theorem seen_cross_inA (i j : Fin n) (h : i ≠ j) (t : Bool) :
    (inA i : Fun (2 * n + R)) ∈ seen (.cross i j h t) := fun _ _ h => h.1

/-- The label `cross i j` includes the share `b_i`. -/
theorem seen_cross_inB (i j : Fin n) (h : i ≠ j) (t : Bool) :
    (inB i : Fun (2 * n + R)) ∈ seen (.cross i j h t) := fun _ _ h => h.2.1

/-- The random bit of a pair does not depend on the order of the pair. -/
theorem inR_comm (i j : ℕ) : (inR i j : Fun (2 * n + R)) = inR j i := by
  rw [inR, inR, pairId_comm]

/-- The label `cross i j` with the value `false` includes the random bit of the pair. -/
theorem seen_cross_inR (i j : Fin n) (h : i ≠ j) :
    (inR i j : Fun (2 * n + R)) ∈ seen (.cross i j h false) := fun _ _ h => by
  simpa using h.2.2

/-- The label `cross i j` with the value `true` includes the masked share `b_j ⊕ r {i, j}`. -/
theorem seen_cross_masked (i j : Fin n) (h : i ≠ j) :
    (fun y => inB j y ^^ inR i j y : Fun (2 * n + R)) ∈ seen (.cross i j h true) :=
  fun y y' h => by
    have e : (inR i j y ^^ inB j y) = (inR i j y' ^^ inB j y') := by simpa using h.2.2
    simpa only [Bool.xor_comm] using e

private theorem seen_out_left (i j : Fin n) (h : i ≠ j) :
    (fun y => !inA i y && inR i j y : Fun (2 * n + R)) ∈ seen (.out i) := fun y y' hs => by
  have h₁ := hs.1
  have h₂ := hs.2.2 j h
  simp only [h₁] at h₂ ⊢
  cases h₃ : inA i.val y' <;> simp [h₃] at h₂ ⊢
  exact h₂

private theorem seen_out_right (i j : Fin n) (h : i ≠ j) :
    (fun y => inA i y && (inB j y ^^ inR i j y) : Fun (2 * n + R)) ∈ seen (.out i) :=
  fun y y' hs => by
    have h₁ := hs.1
    have h₂ := hs.2.2 j h
    simp only [h₁] at h₂ ⊢
    cases h₃ : inA i.val y' <;> simp [h₃] at h₂ ⊢
    simpa only [Bool.xor_comm] using h₂

/-! ### The trace of the program -/

/-- The identifier of a share is the identifier of a circuit input. -/
theorem shareId_lt (u : Fin 2) (i : Fin n) : (shareId n u i : ℕ) < 2 * n + R := by
  have hi := i.isLt
  have hu : u.val = 0 ∨ u.val = 1 := by omega
  change n * u.val + i.val < 2 * n + R
  rcases hu with hu | hu <;> rw [hu] <;> omega

/-- The identifier of a random bit is the identifier of a circuit input. -/
theorem randId_lt {p : ℕ} (h : p < R) : (randId 2 n p : ℕ) < 2 * n + R :=
  Nat.add_lt_add_left h _

/-- The value and the glitch cone of a circuit input. -/
theorem has_inp (s : State (2 * n + R)) {a : ℕ} (ha : a < 2 * n + R) :
    Has s a (inp a) {inp a} := by
  have h := has_input s a ha
  rwa [show (fun y => y ⟨a, ha⟩ : Fun (2 * n + R)) = inp a from
    funext fun y => by simp [inp, ha]] at h

/-- The trace of the term for one pair. -/
theorem run_cross {s : State (2 * n + R)} (hs : Covered labelled s) (hR : n * (n - 1) / 2 ≤ R)
    (i j : Fin n) (hij : i ≠ j) {na c : ℕ} {f : Fun (2 * n + R)}
    (hna : Has s na (fun y => !inA i y) {inA i}) (hc : Has s c f (seen (.out i))) :
    ∃ t c', crossM (shareId n 0 i) na (shareId n 1 j) (randId 2 n (pairId i j)) c s = (c', t) ∧
      Grows s t 9 4 ∧ Covered labelled t ∧
      Has t c' (fun y => f y ^^ term i j y) (seen (.out i)) := by
  have hr : (randId 2 n (pairId i j) : ℕ) < 2 * n + R := randId_lt
    ((pairId_lt i.isLt j.isLt fun h => hij (Fin.ext h)).trans_le hR)
  have cr (s : State (2 * n + R)) : Has s (randId 2 n (pairId i j)) (inR i j) {inR i j} :=
    has_inp s hr
  have cb (s : State (2 * n + R)) : Has s (shareId n 1 j) (inB j) {inB j} :=
    has_inp s (shareId_lt 1 j)
  have ca (s : State (2 * n + R)) : Has s (shareId n 0 i) (inA i) {inA i} :=
    has_inp s (shareId_lt 0 i)
  obtain ⟨s₁, r', e₁, g₁, c₁, h₁⟩ := run_reg hs (cr s)
    (labelled_of (.cross i j hij false) (by simpa using seen_cross_inR i j hij))
  obtain ⟨s₂, u, e₂, g₂, c₂, h₂⟩ := run_and c₁ (hna.keep g₁) h₁
    (labelled_of (.cross i j hij false) (Set.union_subset
      (by simpa using seen_cross_inA i j hij false) (by simpa using seen_cross_inR i j hij)))
  obtain ⟨s₃, u', e₃, g₃, c₃, h₃⟩ := run_reg c₂ h₂
    (labelled_of (.out i) (by simpa using seen_out_left i j hij))
  obtain ⟨s₄, v, e₄, g₄, c₄, h₄⟩ := run_xor c₃ (cb s₃) (cr s₃)
    (labelled_of (.cross j i hij.symm false) (Set.union_subset
      (by simpa using seen_cross_inB j i hij.symm false)
      (by simpa [inR_comm i.val j.val] using seen_cross_inR j i hij.symm)))
  obtain ⟨s₅, v', e₅, g₅, c₅, h₅⟩ := run_reg c₄ h₄
    (labelled_of (.cross i j hij true) (by simpa using seen_cross_masked i j hij))
  obtain ⟨s₆, w, e₆, g₆, c₆, h₆⟩ := run_and c₅ (ca s₅) h₅
    (labelled_of (.cross i j hij true) (Set.union_subset
      (by simpa using seen_cross_inA i j hij true) (by simpa using seen_cross_masked i j hij)))
  obtain ⟨s₇, w', e₇, g₇, c₇, h₇⟩ := run_reg c₆ h₆
    (labelled_of (.out i) (by simpa using seen_out_right i j hij))
  have k₃ := (((h₃.keep g₄).keep g₅).keep g₆).keep g₇
  obtain ⟨s₈, z, e₈, g₈, c₈, h₈⟩ := run_xor c₇ k₃ h₇
    (labelled_of (.out i) (Set.union_subset (by simpa using seen_out_left i j hij)
      (by simpa using seen_out_right i j hij)))
  have g := (((((((g₁.trans g₂).trans g₃).trans g₄).trans g₅).trans g₆).trans g₇).trans g₈)
  have h₈' := h₈.mono (T := seen (.out i)) (Set.union_subset
    (by simpa using seen_out_left i j hij) (by simpa using seen_out_right i j hij))
  obtain ⟨s₉, c', e₉, g₉, c₉, h₉⟩ := run_xor c₈ (hc.keep g) h₈'
    (labelled_of (.out i) (Set.union_subset subset_rfl subset_rfl))
  refine ⟨s₉, c', ?_, g.trans g₉, c₉, h₉.mono (Set.union_subset subset_rfl subset_rfl)⟩
  simp only [crossM, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉]

/-- The trace of the sum for one output share. -/
theorem run_sum (hR : n * (n - 1) / 2 ≤ R) (i : Fin n) (js : List ℕ)
    (hj : ∀ j ∈ js, j < n ∧ j ≠ i) {s : State (2 * n + R)} (hs : Covered labelled s) {na c : ℕ}
    {f : Fun (2 * n + R)} (hna : Has s na (fun y => !inA i y) {inA i})
    (hc : Has s c f (seen (.out i))) :
    ∃ t c', js.foldlM (fun c j => crossM (shareId n 0 i) na (shareId n 1 j)
        (randId 2 n (pairId i j)) c) c s = (c', t) ∧
      Grows s t (9 * js.length) (4 * js.length) ∧ Covered labelled t ∧
      Has t c' (fun y => js.foldl (fun c j => c ^^ term i j y) (f y)) (seen (.out i)) := by
  induction js generalizing s c f with
  | nil => exact ⟨s, c, rfl, Grows.refl s, hs, hc⟩
  | cons j js ih =>
    obtain ⟨hjn, hji⟩ := hj j (by simp)
    obtain ⟨u, c₁, e₁, g₁, k₁, h₁⟩ := run_cross hs hR i ⟨j, hjn⟩
      (fun h => hji (congrArg Fin.val h).symm) hna hc
    obtain ⟨t, c₂, e₂, g₂, k₂, h₂⟩ := ih (fun j hj' => hj j (by simp [hj'])) k₁ (hna.keep g₁) h₁
    refine ⟨t, c₂, ?_, ?_, k₂, h₂⟩
    · rw [List.foldlM_cons]
      simp only [BuildM.bind_apply]
      rw [e₁]
      exact e₂
    · have g := g₁.trans g₂
      rwa [show 9 + 9 * js.length = 9 * (j :: js).length by rw [List.length_cons]; omega,
        show 4 + 4 * js.length = 4 * (j :: js).length by rw [List.length_cons]; omega] at g

/-- There are `n - 1` indices `j ≠ i`. -/
theorem length_others (i : Fin n) : ((List.range n).filter (· ≠ i.val)).length = n - 1 := by
  have h := List.length_erase_of_mem (List.mem_range.mpr i.isLt)
  rw [List.length_range, List.nodup_range.erase_eq_filter] at h
  rw [← h]
  exact congrArg List.length (List.filter_congr fun a _ => by simp [bne, BEq.beq])

/-- The trace of one output share. -/
theorem run_row (hR : n * (n - 1) / 2 ≤ R) (i : Fin n) {s : State (2 * n + R)}
    (hs : Covered labelled s) :
    ∃ t c, rowM n i s = (c, t) ∧ Grows s t (4 + 9 * (n - 1)) (2 + 4 * (n - 1)) ∧
      Covered labelled t ∧ Has t c (row i) (seen (.out i)) := by
  have cb (s : State (2 * n + R)) : Has s (shareId n 1 i) (inB i) {inB i} :=
    has_inp s (shareId_lt 1 i)
  have ca (s : State (2 * n + R)) : Has s (shareId n 0 i) (inA i) {inA i} :=
    has_inp s (shareId_lt 0 i)
  have sA : {(inA i : Fun (2 * n + R))} ⊆ seen (.out i) := by simpa using seen_inA i
  have sB : {(inB i : Fun (2 * n + R))} ⊆ seen (.out i) := by simpa using seen_inB i
  have sP : {(fun y => inA i y && inB i y : Fun (2 * n + R))} ⊆ seen (.out i) := by
    rw [Set.singleton_subset_iff]
    intro y y' h
    change (inA i y && inB i y) = (inA i y' && inB i y')
    rw [h.1, h.2.1]
  obtain ⟨s₁, b', e₁, g₁, c₁, h₁⟩ := run_reg hs (cb s) (labelled_of _ sB)
  obtain ⟨s₂, p, e₂, g₂, c₂, h₂⟩ := run_and c₁ (ca s₁) h₁
    (labelled_of _ (Set.union_subset sA sB))
  obtain ⟨s₃, p', e₃, g₃, c₃, h₃⟩ := run_reg c₂ h₂ (labelled_of _ sP)
  obtain ⟨s₄, na, e₄, g₄, c₄, h₄⟩ := run_not c₃ (ca s₃) (labelled_of _ sA)
  obtain ⟨t, c, e₅, g₅, c₅, h₅⟩ := run_sum hR i ((List.range n).filter (· ≠ i.val))
    (fun j hj => by simpa using hj) c₄ h₄ ((h₃.keep g₄).mono sP)
  rw [length_others] at g₅
  refine ⟨t, c, ?_, (((g₁.trans g₂).trans g₃).trans g₄).trans g₅, c₅, h₅⟩
  simp only [rowM, BuildM.bind_apply, e₁, e₂, e₃, e₄, e₅]

/-- The trace of all output shares. -/
theorem run_rows (hR : n * (n - 1) / 2 ≤ R) (is : List ℕ) (hi : ∀ i ∈ is, i < n)
    {s : State (2 * n + R)} (hs : Covered labelled s) :
    ∃ t cs, is.mapM (rowM n) s = (cs, t) ∧
      Grows s t (is.length * (4 + 9 * (n - 1))) (is.length * (2 + 4 * (n - 1))) ∧
      Covered labelled t ∧
      List.Forall₂ (fun i c => ∃ h : i < n, Has t c (row i) (seen (.out ⟨i, h⟩))) is cs := by
  induction is generalizing s with
  | nil =>
    refine ⟨s, [], rfl, ?_, hs, .nil⟩
    simpa using Grows.refl s
  | cons i is ih =>
    have hin := hi i (by simp)
    obtain ⟨u, c, e₁, g₁, k₁, h₁⟩ := run_row hR ⟨i, hin⟩ hs
    obtain ⟨t, cs, e₂, g₂, k₂, h₂⟩ := ih (fun j hj => hi j (by simp [hj])) k₁
    refine ⟨t, c :: cs, ?_, ?_, k₂, .cons ⟨hin, h₁.keep g₂⟩ h₂⟩
    · rw [List.mapM_cons]
      simp only [BuildM.bind_apply, BuildM.pure_apply]
      rw [e₁]
      simp only [e₂]
    · have l (k : ℕ) : (i :: is).length * k = k + is.length * k := by
        rw [List.length_cons, Nat.add_one_mul, Nat.add_comm]
      rw [l, l]
      exact g₁.trans g₂

/-- The trace of the complete program. -/
theorem run_body (n : ℕ) :
    ∃ t cs, (body n).run' = ([cs], t) ∧ t.size = n * (4 + 9 * (n - 1)) ∧
      regs t = n * (2 + 4 * (n - 1)) ∧ t.ok = true ∧ t.nextRand = n * (n - 1) / 2 ∧
      Covered labelled t ∧ cs.length = n ∧
      ∀ i : Fin n, ∃ c, cs[i.val]? = some c ∧ Has t c (row i) (seen (.out i)) := by
  let s : State (2 * n + n * (n - 1) / 2) :=
    { BuildState.empty _ _ with nextRand := 0 + n * (n - 1) / 2 }
  have hs : Covered labelled s := by
    intro a ha
    have ha : a < 2 * n + n * (n - 1) / 2 := ha
    have hc := (has_inp s ha).cone
    by_cases h₁ : a < 2 * n
    · by_cases h₀ : a < n
      · refine ⟨_, labelled_of (.out ⟨a, h₀⟩) ?_, hc⟩
        have e : (inp a : Fun (2 * n + n * (n - 1) / 2)) = inA a := by simp [inA, shareId]
        rw [e]
        exact Set.singleton_subset_iff.mpr (seen_inA (⟨a, h₀⟩ : Fin n))
      · refine ⟨_, labelled_of (.out ⟨a - n, by omega⟩) ?_, hc⟩
        have e : (inp a : Fun (2 * n + n * (n - 1) / 2)) = inB (a - n) := by
          refine congrArg inp ?_
          change a = n * 1 + (a - n)
          omega
        rw [e]
        exact Set.singleton_subset_iff.mpr (seen_inB (⟨a - n, by omega⟩ : Fin n))
    · obtain ⟨i, j, hij, hj, hp⟩ := exists_pair (show a - 2 * n < n * (n - 1) / 2 by omega)
      refine ⟨_, labelled_of (.cross ⟨i, by omega⟩ ⟨j, hj⟩ (by simp; omega) false) ?_, hc⟩
      have e : (inp a : Fun (2 * n + n * (n - 1) / 2)) = inR i j := by
        refine congrArg inp ?_
        rw [hp]
        change a = 2 * n + (a - 2 * n)
        omega
      rw [e]
      exact Set.singleton_subset_iff.mpr
        (seen_cross_inR (⟨i, by omega⟩ : Fin n) ⟨j, hj⟩ (by simp; omega))
  obtain ⟨t, cs, e, g, k, h⟩ := run_rows le_rfl (List.range n)
    (fun i hi => List.mem_range.mp hi) hs
  rw [List.length_range] at g
  have hl : cs.length = n := by rw [← h.length_eq, List.length_range]
  refine ⟨t, cs, ?_, by simpa [s, BuildState.empty] using g.size,
    g.regs.trans ((congrArg (· + _) (show regs s = 0 from rfl)).trans (Nat.zero_add _)),
    g.ok, ?_, k, hl, fun i => ?_⟩
  · simp only [BuildM.run', body, BuildM.bind_apply, BuildM.pure_apply]
    change (([((List.range n).mapM (rowM n) s).1], ((List.range n).mapM (rowM n) s).2) :
      List (List WireId) × _) = _
    rw [e]
  · exact g.nextRand.trans (Nat.zero_add _)
  · have hi : i.val < cs.length := hl.symm ▸ i.isLt
    refine ⟨cs[i.val], List.getElem?_eq_getElem hi, ?_⟩
    obtain ⟨_, hx⟩ := (List.forall₂_iff_get.mp h).2 i.val (by simp) hi
    simpa using hx

/-! ### The simulation -/

section Sim

variable (x x' : Fin 2 → Fin n → Bool) (r r' : Fin (n * (n - 1) / 2) → Bool)

/-- The circuit inputs for the shares `x` and the random bits `r`. -/
def vec : Fin (2 * n + n * (n - 1) / 2) → Bool := (hpc2Shares n).inputVec x r

private theorem inp_share (u : Fin 2) (i : Fin n) : inp (shareId n u i) (vec x r) = x u i := by
  have h : shareId n u i < 2 * n + n * (n - 1) / 2 := shareId_lt u i
  simp only [inp, h, ↓reduceDIte]
  exact (hpc2Shares n).toGadget_wire_input_share (regInterp boolInterp) x r ⟨shareId n u i, h⟩
    (u, i) (stdSrc_shareId 2 n _ u i h)

private theorem inp_rand {p : ℕ} (h : p < n * (n - 1) / 2) :
    inp (randId 2 n p) (vec x r) = r ⟨p, h⟩ := by
  have h' : randId 2 n p < 2 * n + n * (n - 1) / 2 := randId_lt h
  simp only [inp, h', ↓reduceDIte]
  exact (hpc2Shares n).toGadget_wire_input_rand (regInterp boolInterp) x r ⟨randId 2 n p, h'⟩
    ⟨p, h⟩ (stdSrc_randId 2 n _ ⟨p, h⟩ h')

/-- The conditions of the simulation argument keep the labelled bits. -/
private theorem same_of_keeps {δ : ℕ → Bool} {l : Label n}
    (h : l.Keeps (x 0) (x 1) (x' 0) (x' 1) δ) :
    Same l (vec x r) (vec x' fun p => r p ^^ δ p) := by
  have hA (x : Fin 2 → Fin n → Bool) (r) (i : Fin n) : inA i (vec x r) = x 0 i := inp_share x r 0 i
  have hB (x : Fin 2 → Fin n → Bool) (r) (i : Fin n) : inB i (vec x r) = x 1 i := inp_share x r 1 i
  have hR {i j : Fin n} (hij : i ≠ j) :
      inR i j (vec x' fun p => r p ^^ δ p) = (inR i j (vec x r) ^^ δ (pairId i j)) := by
    have hp := pairId_lt i.isLt j.isLt fun h => hij (Fin.ext h)
    rw [inR, inp_rand _ _ hp, inp_rand _ _ hp]
  have bits (a b b' c : Bool) : (c ^^ (a && b)) = ((c ^^ (a && (b ^^ b'))) ^^ (a && b')) := by
    revert a b b' c
    decide
  cases l with
  | out i =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨by rw [hA, hA, h₁], by rw [hB, hB, h₂], fun j hij => ?_⟩
    rw [hR hij, h₃ j hij, hA, hA, hB, hB, ← h₁]
    exact bits _ _ _ _
  | cross i j hij s =>
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨by rw [hA, hA, h₁], by rw [hB, hB, h₂], ?_⟩
    rw [hR hij, h₃, hB, hB]
    exact bits _ _ _ _

end Sim

/-! ### Correctness

The type `Bool` is a commutative ring with XOR as the addition and AND as the multiplication. -/

private theorem decode_eq_sum (x : Fin n → Bool) : (boolEncoding n).decode x = ∑ i, x i := by
  simp only [boolEncoding]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, Fin.sum_univ_succ]
    rfl

private theorem foldl_xor (g : ℕ → Bool) (js : List ℕ) (c : Bool) :
    js.foldl (fun c j => c ^^ g j) c = c + (js.map g).sum := by
  induction js generalizing c with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    rfl

/-- The sum of a symmetric matrix with zeros on the diagonal is zero. -/
private theorem sum_symm (m : ℕ → ℕ → Bool) (hs : ∀ i j, m i j = m j i) (hd : ∀ i, m i i = 0) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, m i j = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    change m i j + m j i = 0
    rw [hs j i]
    exact BooleanRing.add_self _
  · rintro ⟨i, j⟩ _ h e
    have hij : j = i := congrArg Prod.fst e
    rw [hij] at h
    exact h (hd i)
  · rintro ⟨i, j⟩ h
    rw [Finset.mem_product] at h ⊢
    exact ⟨h.2, h.1⟩
  · rintro ⟨i, j⟩ _
    rfl

/-- The value of an output share as a sum. -/
private theorem row_eq {i : ℕ} (hi : i < n) (y : Fin (2 * n + R) → Bool) :
    row i y = ∑ j ∈ Finset.range n,
      ((if j = i then 0 else inR i j y) + inA i y * inB j y) := by
  have ht (j : ℕ) : term i j y = inR i j y + inA i y * inB j y := by
    change ((!inA i y && inR i j y) ^^ (inA i y && (inB j y ^^ inR i j y))) =
      (inR i j y ^^ (inA i y && inB j y))
    cases inA i y <;> cases inR i j y <;> cases inB j y <;> rfl
  have hl : ((List.range n).filter (· ≠ i)).toFinset = (Finset.range n).erase i := by
    ext j
    simp [and_comm]
  rw [row, foldl_xor, ← List.sum_toFinset _ (List.nodup_range.filter _), hl,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi), ite_eq_left rfl, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ht, ite_eq_right (Finset.ne_of_mem_erase hj)]

/-- The sum of the output shares is the product of the sums of the input shares. -/
private theorem sum_rows (y : Fin (2 * n + R) → Bool) :
    ∑ i ∈ Finset.range n, row i y =
      (∑ i ∈ Finset.range n, inA i y) * ∑ j ∈ Finset.range n, inB j y := by
  rw [Finset.sum_congr rfl fun i hi => row_eq (Finset.mem_range.mp hi) y]
  simp only [Finset.sum_add_distrib]
  rw [sum_symm (fun i j => if j = i then 0 else inR i j y)
    (fun i j => by simp only [inR_comm i j, eq_comm]) (fun i => ite_eq_left rfl), zero_add,
    Finset.sum_mul_sum]

/-- The shift of the random bits. -/
private def shiftEquiv {R : ℕ} (δ : ℕ → Bool) : (Fin R → Bool) ≃ (Fin R → Bool) :=
  Function.Involutive.toPerm (fun r p => r p ^^ δ p) fun r => funext fun p => by simp

end HPC2

open HPC2 ConeTrace

/-! ### The theorems on the circuit -/

/-- The build check of the program is true for each number of shares. -/
theorem hpc2Shares_buildOk (n : ℕ) :
    MaskedCircuit.buildOk 2 n n 1 (n * (n - 1) / 2) (body n) = true := by
  obtain ⟨t, cs, e, _, _, hok, hr, _, hl, h⟩ := run_body n
  simp only [MaskedCircuit.buildOk, e, hok, hr, hl, List.length_singleton, beq_self_eq_true,
    Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true]
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨c', hc', hh⟩ := h ⟨i, hl ▸ hi⟩
  rw [List.getElem?_eq_getElem hi] at hc'
  rw [Option.some.inj hc']
  exact (resolve_isSome_iff _ _ _).mpr (by rw [e]; exact hh.lt)

/-- The number of gates. -/
theorem hpc2Shares_size (n : ℕ) : (hpc2Shares n).size = n * (4 + 9 * (n - 1)) := by
  obtain ⟨t, cs, e, hs, _⟩ := run_body n
  change (body n).run'.2.size = _
  rw [e, hs]

/-- The number of registers. The source gives `4 n ^ 2 - 2 n`, which is the same number. -/
theorem hpc2Shares_regCount (n : ℕ) : (hpc2Shares n).regCount = n * (2 + 4 * (n - 1)) := by
  obtain ⟨t, cs, e, _, hr, _⟩ := run_body n
  change regs (body n).run'.2 = _
  rw [e, hr]

/-- Correctness: the gadget computes the AND of the secrets. -/
theorem hpc2Shares_implements (n : ℕ) :
    Implements ((hpc2Shares n).toGadget (regInterp boolInterp)) (boolEncoding n) (boolEncoding n)
      (fun s _ => s 0 && s 1) := by
  intro x r k
  obtain ⟨t, cs, e, _, _, _, _, _, _, h⟩ := run_body n
  have ho (i : Fin n) : ((hpc2Shares n).toGadget (regInterp boolInterp)).output x r k i =
      row i (vec x r) := by
    obtain ⟨c, hci, hh⟩ := h i
    have hh : Has (body n).run'.2 c (row i) (seen (.out i)) := by rw [e]; exact hh
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).mpr hh.lt)
    have ho : (hpc2Shares n).out k i = some w := by
      rw [Subsingleton.elim k 0]
      change ((body n).run'.1[0]?.bind (·[i.val]?)).bind (resolve _ (body n).run'.2.size) = _
      rw [show (body n).run'.1 = [cs] by rw [e]]
      simpa [hci] using hw
    rw [← hh.val_eq, val, hw]
    change ((hpc2Shares n).toGadget (regInterp boolInterp)).wire ((hpc2Shares n).out k i) x r = _
    rw [ho]
    rfl
  change _ = ((boolEncoding n).decode (x 0) && (boolEncoding n).decode (x 1))
  rw [decode_eq_sum, decode_eq_sum, decode_eq_sum, Finset.sum_congr rfl fun i _ => ho i,
    ← Finset.sum_range fun i => row i (vec x r), sum_rows, Finset.sum_range, Finset.sum_range]
  exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun i _ => inp_share x r 0 i)
    (Finset.sum_congr rfl fun i _ => inp_share x r 1 i)

/-- The observation of each extended probe has a label, and the extended probe on the output share
`i` has the label `out i`. -/
private theorem hpc2Shares_labels {n : ℕ} (hn : 0 < n) :
    (∀ w, ∃ l : Label n, ∀ v ∈ (hpc2Shares n).glitchExt w,
      ∀ x r x' r', Same l (vec x r) (vec x' r') →
        ((hpc2Shares n).toGadget (regInterp boolInterp)).wire v x r =
          ((hpc2Shares n).toGadget (regInterp boolInterp)).wire v x' r') ∧
    ∀ i : Fin n, ∀ v ∈ (hpc2Shares n).glitchExt ((hpc2Shares n).out 0 i),
      ∀ x r x' r', Same (.out i) (vec x r) (vec x' r') →
        ((hpc2Shares n).toGadget (regInterp boolInterp)).wire v x r =
          ((hpc2Shares n).toGadget (regInterp boolInterp)).wire v x' r' := by
  obtain ⟨t, cs, e, _, _, _, _, hc, hl, h⟩ := run_body n
  -- The glitch cone of each wire of the program.
  have key (a : ℕ) (w : Wire (2 * n + n * (n - 1) / 2) (body n).run'.2.size)
      (hw : resolve _ (body n).run'.2.size a = some w) (S : Set (Fun _))
      (hS : Cone (body n).run'.2 a S) (l : Label n) (hl : S ⊆ seen l) :
      ∀ v ∈ (hpc2Shares n).glitchExt (some w), ∀ x r x' r', Same l (vec x r) (vec x' r') →
        ((hpc2Shares n).toGadget (regInterp boolInterp)).wire v x r =
          ((hpc2Shares n).toGadget (regInterp boolInterp)).wire v x' r' := by
    intro v hv x r x' r' hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact hl (hS w hw u hu) _ _ hs
  constructor
  · rintro (_ | w)
    · refine ⟨.out ⟨0, hn⟩, fun v hv x r x' r' _ => ?_⟩
      rw [Finset.mem_singleton.mp hv]
      rfl
    · have hw := resolve_toId (show Wire (2 * n + n * (n - 1) / 2) (body n).run'.2.size from w)
      have hlt := (resolve_isSome_iff _ _ _).mp (Option.isSome_iff_exists.mpr ⟨_, hw⟩)
      have hcov : Covered labelled (body n).run'.2 := by rw [e]; exact hc
      obtain ⟨S, ⟨l, hS⟩, hcone⟩ := hcov _ hlt
      exact ⟨l, key _ _ hw S hcone l hS⟩
  · intro i
    obtain ⟨c, hci, hh⟩ := h i
    have hh : Has (body n).run'.2 c (row i) (seen (.out i)) := by rw [e]; exact hh
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((resolve_isSome_iff _ _ _).mpr hh.lt)
    have ho : (hpc2Shares n).out 0 i = some w := by
      change ((body n).run'.1[0]?.bind (·[i.val]?)).bind (resolve _ (body n).run'.2.size) = _
      rw [show (body n).run'.1 = [cs] by rw [e]]
      simpa [hci] using hw
    rw [ho]
    exact key c w hw _ hh.cone _ subset_rfl

/-- The gadget HPC2 with `n` shares is glitch-robust PINI for each order. -/
theorem hpc2Shares_isRobustPINI (n t : ℕ) :
    IsRobustPINI ((hpc2Shares n).toGadget (regInterp boolInterp)) (hpc2Shares n).glitchExt t := by
  classical
  intro P A _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, Nat.zero_le _, ?_⟩
    rw [show (fun _ : Fin 2 => A ∪ ∅) = fun _ => Finset.univ from
      funext fun _ => Finset.ext fun i => i.elim0]
    exact simulatable_univ _
  obtain ⟨hlab, hout⟩ := hpc2Shares_labels hn
  choose lab hlab using hlab
  obtain ⟨B, hB, hsim⟩ := exists_shift (P.image lab) A
  refine ⟨B, hB.trans Finset.card_image_le, fun x x' hx => ?_⟩
  obtain ⟨δ, h₁, h₂⟩ := hsim (x 0) (x 1) (x' 0) (x' 1) fun i hi => ⟨hx 0 i hi, hx 1 i hi⟩
  refine sameDist_of_equiv (shiftEquiv δ) fun r => funext fun v => ?_
  obtain ⟨w, hw, hv⟩ := Finset.mem_biUnion.mp v.2
  rcases Finset.mem_union.mp hw with hw | hw
  · exact (hlab w v.1 hv x r x' _
      (same_of_keeps x x' r (h₁ _ (Finset.mem_image_of_mem lab hw)))).symm
  · obtain ⟨⟨k, i⟩, hi, rfl⟩ := Finset.mem_image.mp hw
    rw [Subsingleton.elim k 0] at hv
    exact (hout i v.1 hv x r x' _
      (same_of_keeps x x' r (h₂ i (Finset.mem_product.mp hi).2))).symm

/-- The gadget HPC2 with `n + 1` shares is glitch-robust `n`-probing secure. -/
theorem hpc2Shares_isRobustProbingSecure (n : ℕ) :
    IsRobustProbingSecure ((hpc2Shares (n + 1)).toGadget (regInterp boolInterp))
      (hpc2Shares (n + 1)).glitchExt (boolEncoding (n + 1)) n :=
  (hpc2Shares_isRobustPINI (n + 1) n).isRobustProbingSecure (boolEncoding_isPrivate n)

/-! ### Two shares

The programs `HPC2.body 2` and `hpc2Body` are equal by the monad laws. -/

namespace HPC2

private theorem rowM_two_zero {N : ℕ} :
    (rowM 2 0 : BuildM (regSignature boolSignature) N WireId) =
      hpc2ShareM (shareId 2 0 0) (shareId 2 1 0) (shareId 2 1 1) (randId 2 2 0) := by
  have h : (List.range 2).filter (· ≠ 0) = [1] := by decide
  have hp : pairId 0 1 = 0 := by decide
  simp only [rowM, h, hp, List.foldlM_cons, List.foldlM_nil, bind_pure, crossM, hpc2ShareM]

private theorem rowM_two_one {N : ℕ} :
    (rowM 2 1 : BuildM (regSignature boolSignature) N WireId) =
      hpc2ShareM (shareId 2 0 1) (shareId 2 1 1) (shareId 2 1 0) (randId 2 2 0) := by
  have h : (List.range 2).filter (· ≠ 1) = [0] := by decide
  have hp : pairId 1 0 = 0 := by decide
  simp only [rowM, h, hp, List.foldlM_cons, List.foldlM_nil, bind_pure, crossM, hpc2ShareM]

/-- The two output shares of `hpc2Body` for the random wire `r`. -/
private def rowsTwo {N : ℕ} (r : WireId) :
    BuildM (regSignature boolSignature) N (List (List WireId)) := do
  let c₀ ← hpc2ShareM (shareId 2 0 0) (shareId 2 1 0) (shareId 2 1 1) r
  let c₁ ← hpc2ShareM (shareId 2 0 1) (shareId 2 1 1) (shareId 2 1 0) r
  pure [[c₀, c₁]]

private theorem hpc2Body_apply (s : State (2 * 2 + 1)) :
    hpc2Body s = rowsTwo (randId 2 2 0 + s.nextRand) { s with nextRand := s.nextRand + 1 } := by
  unfold hpc2Body rowsTwo
  rw [BuildM.bind_apply]
  rfl

private theorem body_apply (n : ℕ) (s : State (2 * n + n * (n - 1) / 2)) :
    body n s = ((List.range n).mapM (rowM n) >>= fun cs => pure [cs] :
      BuildM (regSignature boolSignature) _ (List (List WireId)))
        { s with nextRand := s.nextRand + n * (n - 1) / 2 } := by
  unfold body
  rw [BuildM.bind_apply]
  rfl

private theorem rows_two {N : ℕ} :
    ((List.range 2).mapM (rowM 2) >>= fun cs => pure [cs] :
      BuildM (regSignature boolSignature) N (List (List WireId))) = rowsTwo (randId 2 2 0) := by
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, rowM_two_zero, rowM_two_one, bind_assoc, pure_bind,
    rowsTwo]

private theorem body_two : (body 2).run' = hpc2Body.run' := by
  unfold BuildM.run'
  rw [hpc2Body_apply]
  refine (body_apply 2 _).trans ?_
  rw [rows_two]
  rfl

private theorem build_congr
    {p q : BuildM (regSignature boolSignature) (2 * 2 + 1) (List (List WireId))}
    (h : p.run' = q.run') :
    (MaskedCircuit.build 2 2 2 1 1 p).withRegs = (MaskedCircuit.build 2 2 2 1 1 q).withRegs := by
  unfold MaskedCircuit.build
  rw [h]

end HPC2

/-- For two shares, the circuit is `Masking.hpc2`. -/
theorem hpc2Shares_two : hpc2Shares 2 = hpc2 := by
  unfold hpc2Shares hpc2
  exact build_congr body_two

end Masking
