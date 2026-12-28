/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution
public import Masking.Explore.RandomFreeB2A.Execution
public import Masking.Explore.RandomFreeB2A.BitValues

/-!
# A bit-level conversion without randomness

This file gives a first-order probing-secure conversion from Boolean masking to arithmetic
masking modulo `2 ^ k` in the bit model, for each `k`. The conversion uses no random bit.

## The construction

Let `x_i` and `r_i` be the bits of the two Boolean shares. The arithmetic shares are `A` and `r`
with `A = (x ⊕ r) - r`. The bits of `A` obey `A_0 = x_0` and

`A_(i+1) = if x_i then x_(i+1) ⊕ r_i else x_(i+1) ⊕ A_i`.

This recursion is the borrow recursion of Goubin's function (`borrow_xor_self_succ`), with the
mask `x_(i+1)` moved into the two branches of the selection. The circuit for one step is

`(x_i ∧ (x_(i+1) ⊕ r_i)) ⊕ (¬x_i ∧ (x_(i+1) ⊕ A_i))`.

The step for `i = 0` uses `A_0 = x_0`. Thus `¬x_0 ∧ (x_1 ⊕ A_0) = ¬x_0 ∧ x_1`, and the step needs
one gate less. For `k = 2` this is the five-gate construction of the research note.

## The reason for the security

The bit `x_(i+1)` is uniform. It is independent of `x_i`, of `r_i`, and of `A_i`, because these
three values use the bit positions `0, …, i` only. Thus `x_(i+1)` is a mask for the step `i`.
The input wire of `x_(i+1)` exists from the start, but the steps before the step `i` do not use
it. The next step uses the mask `x_(i+2)`. No step needs a new random bit.

## Main statements

* `Masking.RandomFreeB2A.bitB2A_isRandomFree`: correctness and first-order probing security with
  no random bit, for each `k`.
* `Masking.RandomFreeB2A.bitB2A_size`, `Masking.RandomFreeB2A.bitB2A_andCount`: the circuit has
  `6 * (k - 1) - 1` gates, and `2 * (k - 1)` of them are AND gates.
-/

@[expose] public section

namespace Masking.RandomFreeB2A

open Cslib.Circuits

variable {k : ℕ}

/-! ### The circuit -/

/-- The selection `(x ∧ u) ⊕ (¬x ∧ v)`. -/
def bitMux {N : ℕ} (x u v : WireId) : BuildM boolSignature N WireId := do
  let n ← Bit.not x
  let p ← Bit.and x u
  let q ← Bit.and n v
  Bit.xor p q

/-- The step from `A_i` to `A_(i+1)`. The argument `a` is the wire of `A_i`.
The wire of `x_(i+1)` is the mask. The selector is the wire of the Boolean share bit `x_i`. The wire
of `A_i` is an argument of the branch for `x_i = 0` only. -/
def bitB2AStep {N : ℕ} (i : ℕ) (a : WireId) : BuildM boolSignature N WireId := do
  let u ← Bit.xor (shareId 2 (i + 1) 0) (shareId 2 i 1)
  let v ← if i = 0 then pure (shareId 2 (i + 1) 0) else Bit.xor (shareId 2 (i + 1) 0) a
  bitMux (shareId 2 i 0) u v

/-- The wires of `A_0, …, A_n`. -/
def bitB2ALoop {N : ℕ} : ℕ → BuildM boolSignature N (List WireId)
  | 0 => pure [shareId 2 0 0]
  | i + 1 => do
    let as ← bitB2ALoop i
    let a ← bitB2AStep i (as.getD i 0)
    pure (as ++ [a])

/-- The program of the bit-level conversion. The output sharing `i` has the wires of `A_i` and
of `r_i`. -/
def bitB2ABody (k : ℕ) : BuildM boolSignature (k * 2 + 0) (List (List WireId)) := do
  let as ← bitB2ALoop (k - 1)
  pure ((List.range k).map fun i => [as.getD i 0, shareId 2 i 1])

/-- The bit-level conversion from Boolean masking to arithmetic masking modulo `2 ^ k` without
randomness. -/
def bitB2A (k : ℕ) : MaskedCircuit boolSignature (Fin k) (Fin k) 2 2 :=
  MaskedCircuit.build k 2 2 k 0 (bitB2ABody k)

/-! ### The trace of the circuit -/

/-- The input vector of the circuit. -/
abbrev bitInputs (x : Fin k → Fin 2 → Bool) : Fin (k * 2 + 0) → Bool :=
  stdInputs x (Fin.elim0 : Fin 0 → Bool)

/-- The operation is an AND gate. `MaskedCircuit.andCount` uses the same predicate. -/
abbrev isAnd (op : BoolOp) : Bool := !op.IsXorAffine

/-- `Extends` for the bit-level basis. The number `d` counts the new AND gates. -/
abbrev BitExtends (s t : BuildState boolSignature (k * 2 + 0)) (g d : ℕ) : Prop :=
  Extends boolInterp isAnd s t g d

/-- Each wire of the state is safe. -/
def AllSafe (s : BuildState boolSignature (k * 2 + 0)) : Prop :=
  ∀ a < k * 2 + 0 + s.size, SafeBit fun x => val boolInterp s (bitInputs x) a

/-- The wire `a` exists and has the value `F`. -/
def HasValue (s : BuildState boolSignature (k * 2 + 0)) (a : WireId)
    (F : (Fin k → Fin 2 → Bool) → Bool) : Prop :=
  a < k * 2 + 0 + s.size ∧ ∀ x, val boolInterp s (bitInputs x) a = F x

theorem HasValue.mono {s t : BuildState boolSignature (k * 2 + 0)} {a : WireId}
    {F : (Fin k → Fin 2 → Bool) → Bool} (h : HasValue s a F) {g d : ℕ}
    (e : BitExtends s t g d) : HasValue t a F := by
  refine ⟨?_, fun x => (e.old _ a h.1).trans (h.2 x)⟩
  rw [e.size, ← Nat.add_assoc]
  exact Nat.lt_add_right g h.1

theorem hasValue_share (s : BuildState boolSignature (k * 2 + 0)) (i : ℕ) (hi : i < k)
    (j : Fin 2) : HasValue s (shareId 2 i j) (fun x => shareBit x j i) := by
  refine ⟨Nat.lt_add_right _ (shareId_lt (r := 0) (⟨i, hi⟩ : Fin k) j), fun x => ?_⟩
  change _ = shareBit x j i
  rw [shareBit, dite_eq_left hi]
  exact val_share boolInterp s x _ ⟨i, hi⟩ j

theorem extends_refl (s : BuildState boolSignature (k * 2 + 0)) : BitExtends s s 0 0 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem BitExtends.trans {s t u : BuildState boolSignature (k * 2 + 0)} {g d g' d' : ℕ}
    (h : BitExtends s t g d) (h' : BitExtends t u g' d') : BitExtends s u (g + g') (d + d') where
  size := by rw [h'.size, h.size, Nat.add_assoc]
  rand := h'.rand.trans h.rand
  ok := h'.ok.trans h.ok
  count := by rw [h'.count, h.count, Nat.add_assoc]
  old x a ha := (h'.old x a (by rw [h.size, ← Nat.add_assoc]; exact Nat.lt_add_right g ha)).trans
    (h.old x a ha)

theorem AllSafe.step {s t : BuildState boolSignature (k * 2 + 0)} {d : ℕ} (h : AllSafe s)
    (e : BitExtends s t 1 d) {F : (Fin k → Fin 2 → Bool) → Bool}
    (hv : HasValue t (k * 2 + 0 + s.size) F) (hF : SafeBit F) : AllSafe t := by
  intro a ha
  rw [e.size, ← Nat.add_assoc] at ha
  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
  · simpa only [e.old _ a ha] using h a ha
  · rw [ha]
    simpa only [hv.2] using hF

variable {s : BuildState boolSignature (k * 2 + 0)} {a b : WireId}
  {F G : (Fin k → Fin 2 → Bool) → Bool}

theorem run_not (ha : HasValue s a F) : ∃ t, Bit.not a s = (k * 2 + 0 + s.size, t) ∧
    BitExtends s t 1 0 ∧ HasValue t (k * 2 + 0 + s.size) (fun x => !F x) := by
  obtain ⟨t, et, ht, vt⟩ := run_emitL boolInterp isAnd s .not [a] rfl (by simpa using ha.1)
  refine ⟨t, et, ht, by rw [ht.size]; exact Nat.lt_succ_self _, fun x => (vt _).trans ?_⟩
  exact congrArg (!·) (ha.2 x)

theorem run_xor (ha : HasValue s a F) (hb : HasValue s b G) :
    ∃ t, Bit.xor a b s = (k * 2 + 0 + s.size, t) ∧ BitExtends s t 1 0 ∧
      HasValue t (k * 2 + 0 + s.size) (fun x => F x ^^ G x) := by
  obtain ⟨t, et, ht, vt⟩ :=
    run_emitL boolInterp isAnd s .xor [a, b] rfl (by simpa using ⟨ha.1, hb.1⟩)
  refine ⟨t, et, ht, by rw [ht.size]; exact Nat.lt_succ_self _, fun x => (vt _).trans ?_⟩
  exact congrArg₂ (· ^^ ·) (ha.2 x) (hb.2 x)

theorem run_and (ha : HasValue s a F) (hb : HasValue s b G) :
    ∃ t, Bit.and a b s = (k * 2 + 0 + s.size, t) ∧ BitExtends s t 1 1 ∧
      HasValue t (k * 2 + 0 + s.size) (fun x => F x && G x) := by
  obtain ⟨t, et, ht, vt⟩ :=
    run_emitL boolInterp isAnd s .and [a, b] rfl (by simpa using ⟨ha.1, hb.1⟩)
  refine ⟨t, et, ht, by rw [ht.size]; exact Nat.lt_succ_self _, fun x => (vt _).trans ?_⟩
  exact congrArg₂ (· && ·) (ha.2 x) (hb.2 x)

/-- The selection with a mask. The values `u` and `v` have the common mask `x_(i+1)`. -/
theorem run_mux (i : ℕ) (hi : i + 1 < k) (hs : AllSafe s) {u v : WireId}
    (h₁ h₂ : (Fin k → Fin 2 → Bool) → Bool)
    (hh₁ : ∀ x y, (∀ j : Fin k, j.val ≤ i → x j = y j) → h₁ x = h₁ y)
    (hh₂ : ∀ x y, (∀ j : Fin k, j.val ≤ i → x j = y j) → h₂ x = h₂ y)
    (hu : HasValue s u fun x => shareBit x 0 (i + 1) ^^ h₁ x)
    (hv : HasValue s v fun x => shareBit x 0 (i + 1) ^^ h₂ x) :
    ∃ a t, bitMux (shareId 2 i 0) u v s = (a, t) ∧ BitExtends s t 4 2 ∧ AllSafe t ∧
      HasValue t a fun x => (shareBit x 0 i && (shareBit x 0 (i + 1) ^^ h₁ x)) ^^
        (!shareBit x 0 i && (shareBit x 0 (i + 1) ^^ h₂ x)) := by
  have hx : HasValue s (shareId 2 i 0) fun x => shareBit x 0 i :=
    hasValue_share s i (Nat.lt_of_succ_lt hi) 0
  obtain ⟨t₁, e₁, x₁, v₁⟩ := run_not hx
  obtain ⟨t₂, e₂, x₂, v₂⟩ := run_and (hx.mono x₁) (hu.mono x₁)
  obtain ⟨t₃, e₃, x₃, v₃⟩ := run_and (v₁.mono x₂) ((hv.mono x₁).mono x₂)
  obtain ⟨t₄, e₄, x₄, v₄⟩ := run_xor (v₂.mono x₃) v₃
  have s₁ := hs.step x₁ v₁ (safeBit_of_next i hi (fun _ => false) (fun _ _ _ => rfl)
    (fun c _ => !c) fun _ => rfl)
  have s₂ := s₁.step x₂ v₂ (safeBit_of_next i hi h₁ hh₁ (fun c m => c && m) fun _ => rfl)
  have s₃ := s₂.step x₃ v₃ (safeBit_of_next i hi h₂ hh₂ (fun c m => !c && m) fun _ => rfl)
  have s₄ := s₃.step x₄ v₄ (safeBit_of_next i hi
    (fun x => if shareBit x 0 i then h₁ x else h₂ x)
    (fun x y h => by
      simp only [hh₁ x y h, hh₂ x y h, shareBit_congr 0 i fun j hj => h j hj.le])
    (fun _ m => m) fun x => by cases shareBit x 0 i <;> simp)
  refine ⟨_, t₄, ?_, ((x₁.trans x₂).trans x₃).trans x₄, s₄, v₄⟩
  simp only [bitMux, BuildM.bind_apply, e₁, e₂, e₃, e₄]

/-- The step `i` keeps the state safe and computes `A_(i+1)`. -/
theorem run_step (i : ℕ) (hi : i + 1 < k) (hs : AllSafe s)
    (ha : HasValue s a fun x => arithBit x i) :
    ∃ b t, bitB2AStep i a s = (b, t) ∧ BitExtends s t (if i = 0 then 5 else 6) 2 ∧ AllSafe t ∧
      HasValue t b fun x => arithBit x (i + 1) := by
  have hm : HasValue s (shareId 2 (i + 1) 0) fun x => shareBit x 0 (i + 1) :=
    hasValue_share s (i + 1) hi 0
  have hr : HasValue s (shareId 2 i 1) fun x => shareBit x 1 i :=
    hasValue_share s i (Nat.lt_of_succ_lt hi) 1
  have hr' : ∀ x y : Fin k → Fin 2 → Bool, (∀ j : Fin k, j.val ≤ i → x j = y j) →
      shareBit x 1 i = shareBit y 1 i := fun x y h => shareBit_congr 1 i fun j hj => h j hj.le
  obtain ⟨t₁, e₁, x₁, v₁⟩ := run_xor hm hr
  have s₁ := hs.step x₁ v₁ (safeBit_of_next i hi _ hr' (fun _ m => m) fun _ => rfl)
  by_cases h0 : i = 0
  · subst i
    obtain ⟨b, t₂, e₂, x₂, s₂, v₂⟩ := run_mux 0 hi s₁ (fun x => shareBit x 1 0)
      (fun _ => false) hr' (fun _ _ _ => rfl) v₁
      ⟨(hm.mono x₁).1, fun x => ((hm.mono x₁).2 x).trans (Bool.xor_false _).symm⟩
    refine ⟨b, t₂, ?_, x₁.trans x₂, s₂, v₂.1, fun x => (v₂.2 x).trans ?_⟩
    · simp only [bitB2AStep, BuildM.bind_apply, e₁, ite_true, BuildM.pure_apply]
      exact e₂
    · simp only [arithBit, borrowBit]
      cases shareBit x 0 0 <;> simp
  · obtain ⟨t₂, e₂, x₂, v₂⟩ := run_xor (hm.mono x₁) (ha.mono x₁)
    have hA : ∀ x y : Fin k → Fin 2 → Bool, (∀ j : Fin k, j.val ≤ i → x j = y j) →
        arithBit x i = arithBit y i := fun x y h => by
      rw [arithBit, arithBit, shareBit_congr 0 i fun j hj => h j hj.le,
        borrowBit_congr i fun j hj => h j hj.le]
    have s₂ := s₁.step x₂ v₂ (safeBit_of_next i hi _ hA (fun _ m => m) fun _ => rfl)
    obtain ⟨b, t₃, e₃, x₃, s₃, v₃⟩ := run_mux i hi s₂ _ _ hr' hA (v₁.mono x₂) v₂
    refine ⟨b, t₃, ?_, ?_, s₃, v₃.1, fun x => (v₃.2 x).trans (arithBit_succ x i).symm⟩
    · simp only [bitB2AStep, BuildM.bind_apply, e₁, ite_eq_right h0]
      rw [e₂]
      exact e₃
    · rw [ite_eq_right h0]
      exact (x₁.trans x₂).trans x₃

theorem allSafe_empty : AllSafe (BuildState.empty boolSignature (k * 2 + 0)) := by
  intro a ha
  have hi : a / 2 < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k 2 ▸ ha)
  have hj : a % 2 < 2 := Nat.mod_lt _ (by decide)
  have v := hasValue_share (BuildState.empty boolSignature (k * 2 + 0)) (a / 2) hi ⟨a % 2, hj⟩
  rw [show shareId 2 (a / 2) (⟨a % 2, hj⟩ : Fin 2) = a from Nat.div_add_mod a 2] at v
  simpa only [v.2] using safeBit_share (a / 2) hi ⟨a % 2, hj⟩

/-- The loop: the cost, the values, and the safety of each wire. -/
theorem run_loop (n : ℕ) (hn : n < k) :
    ∃ (as : List WireId) (t : BuildState boolSignature (k * 2 + 0)),
      bitB2ALoop n (BuildState.empty boolSignature (k * 2 + 0)) = (as, t) ∧
      BitExtends (BuildState.empty boolSignature (k * 2 + 0)) t (6 * n - 1) (2 * n) ∧ AllSafe t ∧
      as.length = n + 1 ∧ ∀ i ≤ n, HasValue t (as.getD i 0) fun x => arithBit x i := by
  induction n with
  | zero =>
    refine ⟨_, _, rfl, extends_refl _, allSafe_empty, rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    have h := hasValue_share (BuildState.empty boolSignature (k * 2 + 0)) 0 hn 0
    exact ⟨h.1, fun x => (h.2 x).trans (by simp [arithBit, borrowBit])⟩
  | succ n ih =>
    obtain ⟨as, t, e, x, hs, len, v⟩ := ih (Nat.lt_of_succ_lt hn)
    obtain ⟨b, t', e', x', hs', v'⟩ := run_step n hn hs (v n le_rfl)
    refine ⟨as ++ [b], t', ?_, ?_, hs', by simp [len], fun i hi => ?_⟩
    · simp only [bitB2ALoop, BuildM.bind_apply, e, e', BuildM.pure_apply]
    · have h := x.trans x'
      have eg : 6 * n - 1 + (if n = 0 then 5 else 6) = 6 * (n + 1) - 1 := by split <;> omega
      rw [eg] at h
      exact h
    · rcases Nat.le_succ_iff.mp hi with hi | rfl
      · have he : (as ++ [b]).getD i 0 = as.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < as.length by omega)]
        rw [he]
        exact (v i hi).mono x'
      · have he : (as ++ [b]).getD (n + 1) 0 = b := by
          simp [List.getD_eq_getElem?_getD, ← len]
        rw [he]
        exact v'

/-- The complete program. -/
theorem run_body (k : ℕ) : ∃ as : List WireId, (bitB2ABody k).run'.1 =
      (List.range k).map (fun i => [as.getD i 0, shareId 2 i 1]) ∧
    BitExtends (BuildState.empty boolSignature (k * 2 + 0)) (bitB2ABody k).run'.2
      (6 * (k - 1) - 1) (2 * (k - 1)) ∧ AllSafe (bitB2ABody k).run'.2 ∧
    ∀ i < k, HasValue (bitB2ABody k).run'.2 (as.getD i 0) fun x => arithBit x i := by
  cases k with
  | zero => exact ⟨[0], rfl, extends_refl _, allSafe_empty, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n =>
    obtain ⟨as, t, e, x, hs, -, v⟩ := run_loop (k := n + 1) n (Nat.lt_succ_self n)
    have er : (bitB2ABody (n + 1)).run' =
        ((List.range (n + 1)).map (fun i => [as.getD i 0, shareId 2 i 1]), t) := by
      simp only [BuildM.run', bitB2ABody, BuildM.bind_apply, Nat.add_sub_cancel, e,
        BuildM.pure_apply]
    rw [er]
    exact ⟨as, rfl, x, hs, fun i hi => v i (Nat.le_of_lt_succ hi)⟩

/-! ### The results -/

/-- The number of gates. -/
theorem bitB2A_size (k : ℕ) : (bitB2A k).size = 6 * (k - 1) - 1 := by
  obtain ⟨as, -, x, -⟩ := run_body k
  exact x.size.trans (Nat.zero_add _)

/-- The number of AND gates. -/
theorem bitB2A_andCount (k : ℕ) : (bitB2A k).andCount = 2 * (k - 1) := by
  obtain ⟨as, -, x, -⟩ := run_body k
  exact x.count.trans (Nat.zero_add _)

/-- The conversion uses no random bit. -/
theorem bitB2A_randCount (k : ℕ) : (bitB2A k).randCount = 0 := rfl

/-- The program is well-formed. -/
theorem bitB2A_buildOk (k : ℕ) : MaskedCircuit.buildOk k 2 2 k 0 (bitB2ABody k) = true := by
  obtain ⟨as, e, x, -, v⟩ := run_body k
  simp only [MaskedCircuit.buildOk, e, x.ok, x.rand, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨rfl, rfl⟩, by simp⟩, ?_⟩
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  have hi := List.mem_range.mp hi
  refine ⟨rfl, fun id hid => (resolve_isSome_iff _ _ _).mpr ?_⟩
  rcases List.mem_pair.mp hid with rfl | rfl
  · exact (v i hi).1
  · exact (hasValue_share _ i hi 1).1

/-- The output shares: `A = (x ⊕ r) - r` and `r`. -/
theorem bitB2A_output (k : ℕ) (x : Fin k → Fin 2 → Bool) (ρ : Fin 0 → Bool) :
    packShares (((bitB2A k).toGadget boolInterp).output x ρ) =
      ![goubinPhi (packShares x 0) (packShares x 1), packShares x 1] := by
  obtain ⟨as, e, -, -, v⟩ := run_body k
  obtain rfl : ρ = Fin.elim0 := Subsingleton.elim _ _
  have out (i : Fin k) (j : Fin 2) {b : WireId}
      (hb : [as.getD i 0, shareId 2 i 1][j.val]? = some b) :
      ((bitB2A k).toGadget boolInterp).output x Fin.elim0 i j =
        val boolInterp (bitB2ABody k).run'.2 (bitInputs x) b :=
    output_build boolInterp (bitB2ABody k) x Fin.elim0 i j (by rw [e]; simp) hb
  funext j
  match j with
  | 0 =>
    rw [Matrix.cons_val_zero, ← packBits_arithBit]
    exact congrArg packBits (funext fun i => (out i 0 rfl).trans ((v i i.isLt).2 x))
  | 1 =>
    refine congrArg packBits (funext fun i => (out i 1 rfl).trans ?_)
    exact val_share boolInterp _ x _ i 1

/-- Correctness of the bit-level conversion. -/
theorem bitB2A_implements (k : ℕ) : ImplementsB2ABits ((bitB2A k).toGadget boolInterp) := by
  rw [implementsB2ABits_iff]
  intro x ρ
  rw [bitB2A_output k x ρ]
  simp [addEncoding, xorEncoding, xorSum_two, Fin.sum_univ_two, goubinPhi_add]

/-- **Security of the bit-level conversion.** The conversion is first-order probing secure. -/
theorem bitB2A_isProbingSecure (k : ℕ) :
    IsProbingSecure ((bitB2A k).toGadget boolInterp) (boolEncoding 2) 1 := by
  obtain ⟨as, -, -, hs, -⟩ := run_body k
  apply isProbingSecure_one_of_equiv _ _ bitSamples
  intro w s s'
  rcases wire_build_cases (o := 2) (l := k) boolInterp (bitB2ABody k) w with h | ⟨a, ha, h⟩
  · have e (s : Fin k → Bool) : (fun z => ((bitB2A k).toGadget boolInterp).wire w
        (fun i => ((bitSamples s z).1 i).1) (bitSamples s z).2) = fun _ => default :=
      funext fun z => h _ _
    rw [e, e]
  · have e (s : Fin k → Bool) : (fun z => ((bitB2A k).toGadget boolInterp).wire w
        (fun i => ((bitSamples s z).1 i).1) (bitSamples s z).2) =
        fun z => val boolInterp (bitB2ABody k).run'.2 (bitInputs (bitSharing s z)) a :=
      funext fun z => h _ _
    rw [e, e]
    exact hs a ha s s'

/-- **A bit-level conversion without randomness exists for each `k`.** -/
theorem bitB2A_isRandomFree (k : ℕ) : IsRandomFreeB2ABits (bitB2A k) :=
  ⟨rfl, MaskedCircuit.wellFormed_of_buildOk _ _ _ _ _ _ (bitB2A_buildOk k), bitB2A_implements k,
    bitB2A_isProbingSecure k⟩

end Masking.RandomFreeB2A
