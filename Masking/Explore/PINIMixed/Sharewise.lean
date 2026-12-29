/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Execution
public import Masking.Security.Relations

/-!
# Share-wise circuits from expressions

A share-wise circuit computes output share `j` from share `j` of each input and from constants.
This file gives one generic construction. An expression `SExpr k m` is a term over `m` words with
the operations of `WordOp`. The circuit `sharewise m n k E` evaluates the expression `E j` on
share `j` of the `m` inputs, for each index `j`.

## Main definitions

* `Masking.PINIMixed.SExpr`: expressions. `SExpr.eval` is the value, `SExpr.size` is the number
  of gates, and `SExpr.emit` is the program.
* `Masking.PINIMixed.sharewise`: the share-wise circuit of a family of expressions.

## Main statements

* `Masking.PINIMixed.sharewise_buildOk`, `Masking.PINIMixed.sharewise_size`,
  `Masking.PINIMixed.sharewise_randCount`, `Masking.PINIMixed.sharewise_output`: the build check,
  the exact gate count, zero random words, and the output shares.
* `Masking.PINIMixed.sharewise_isPINI`: each share-wise circuit is PINI for each order.
-/

@[expose] public section

namespace Masking

namespace PINIMixed

open Cslib.Circuits Word

/-! ### Expressions -/

/-- The unary operations of the word-level basis. -/
inductive Un where
  /-- Bitwise complement. -/
  | not
  /-- Negation modulo `2 ^ k`. -/
  | neg
  /-- Left shift by a constant. -/
  | shl (s : ℕ)
  /-- Logical right shift by a constant. -/
  | shr (s : ℕ)
  deriving DecidableEq

/-- The binary operations of the word-level basis. -/
inductive Bin where
  /-- Bitwise XOR. -/
  | xor
  /-- Bitwise AND. -/
  | and
  /-- Bitwise OR. -/
  | or
  /-- Addition modulo `2 ^ k`. -/
  | add
  /-- Subtraction modulo `2 ^ k`. -/
  | sub
  deriving DecidableEq

/-- The gate symbol of a unary operation. -/
def Un.toOp (k : ℕ) : Un → WordOp k
  | .not => .not
  | .neg => .neg
  | .shl s => .shl s
  | .shr s => .shr s

/-- The gate symbol of a binary operation. -/
def Bin.toOp (k : ℕ) : Bin → WordOp k
  | .xor => .xor
  | .and => .and
  | .or => .or
  | .add => .add
  | .sub => .sub

/-- The value of a unary operation. -/
def Un.eval {k : ℕ} : Un → BitVec k → BitVec k
  | .not, x => ~~~x
  | .neg, x => -x
  | .shl s, x => x <<< s
  | .shr s, x => x >>> s

/-- The value of a binary operation. -/
def Bin.eval {k : ℕ} : Bin → BitVec k → BitVec k → BitVec k
  | .xor, x, y => x ^^^ y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .add, x, y => x + y
  | .sub, x, y => x - y

/-- An expression over `m` words of `k` bits. -/
inductive SExpr (k m : ℕ) where
  /-- Input word `i`. -/
  | inp (i : Fin m)
  /-- A constant word. -/
  | const (c : BitVec k)
  /-- A unary operation. -/
  | un (o : Un) (e : SExpr k m)
  /-- A binary operation. -/
  | bin (o : Bin) (e₁ e₂ : SExpr k m)

namespace SExpr

variable {k m N : ℕ}

/-- The value of an expression. -/
def eval (v : Fin m → BitVec k) : SExpr k m → BitVec k
  | .inp i => v i
  | .const c => c
  | .un o e => o.eval (e.eval v)
  | .bin o e₁ e₂ => o.eval (e₁.eval v) (e₂.eval v)

/-- The number of gates of an expression. An input costs no gate. -/
def size : SExpr k m → ℕ
  | .inp _ => 0
  | .const _ => 1
  | .un _ e => e.size + 1
  | .bin _ e₁ e₂ => e₁.size + e₂.size + 1

/-- The program of an expression. Input `i` is the wire `ids i`. -/
def emit (ids : Fin m → WireId) : SExpr k m → BuildM (wordSignature k) N WireId
  | .inp i => pure (ids i)
  | .const c => Word.const c
  | .un o e => do
    let a ← e.emit ids
    emitL (o.toOp k) [a]
  | .bin o e₁ e₂ => do
    let a ← e₁.emit ids
    let b ← e₂.emit ids
    emitL (o.toOp k) [a, b]

/-- The program of an expression adds `size` gates. The result wire has the value of the
expression. The value of each new gate is a function of the values of the wires `ids`. -/
theorem run (e : SExpr k m) (ids : Fin m → WireId) (s : Word.State k N)
    (hid : ∀ i, ids i < N + s.size) :
    ∃ b t d, e.emit ids s = (b, t) ∧ Step s t e.size 0 d ∧ b < N + t.size ∧
      (∀ x, valAt t x b = e.eval fun i => valAt s x (ids i)) ∧
      ∀ a, N + s.size ≤ a → a < N + t.size →
        ∃ g : (Fin m → BitVec k) → BitVec k, ∀ x, valAt t x a = g fun i => valAt s x (ids i) := by
  induction e generalizing s with
  | inp i =>
    exact ⟨ids i, s, 0, rfl, .refl s, hid i, fun _ => rfl, fun a h₁ h₂ => absurd h₂ (by omega)⟩
  | const c =>
    obtain ⟨t, et, ht, vt⟩ := run_const s c
    refine ⟨_, t, 0, et, ht, ht.last, fun x => vt x, fun a h₁ h₂ => ⟨fun _ => c, fun x => ?_⟩⟩
    have ha : a = N + s.size := by have := ht.size; omega
    rw [ha, vt]
  | un o e ih =>
    obtain ⟨b, u, d, eu, hu, hb, vb, gu⟩ := ih s hid
    obtain ⟨t, et, ht, vt⟩ := run_emitL u (o.toOp k) [b] (by cases o <;> rfl)
      (by simpa [Valid] using hb)
    have hv (x : Fin N → BitVec k) :
        valAt t x (N + u.size) = o.eval (e.eval fun i => valAt s x (ids i)) := by
      rw [vt, ← vb]
      cases o <;> rfl
    refine ⟨_, t, _, ?_, hu.trans ht, ht.last, hv, fun a h₁ h₂ => ?_⟩
    · simp only [emit, BuildM.bind_apply, eu, et]
    · by_cases ha : a < N + u.size
      · obtain ⟨g, hg⟩ := gu a h₁ ha
        exact ⟨g, fun x => (ht.old x a ha).trans (hg x)⟩
      · have ha' : a = N + u.size := by have := ht.size; omega
        exact ⟨fun v => o.eval (e.eval v), fun x => by rw [ha', hv]⟩
  | bin o e₁ e₂ ih₁ ih₂ =>
    obtain ⟨b₁, u₁, d₁, eu₁, hu₁, hb₁, vb₁, gu₁⟩ := ih₁ s hid
    obtain ⟨b₂, u₂, d₂, eu₂, hu₂, hb₂, vb₂, gu₂⟩ := ih₂ u₁ fun i => hu₁.valid (hid i)
    have hold (x : Fin N → BitVec k) :
        (fun i => valAt u₁ x (ids i)) = fun i => valAt s x (ids i) :=
      funext fun i => hu₁.old x _ (hid i)
    obtain ⟨t, et, ht, vt⟩ := run_emitL u₂ (o.toOp k) [b₁, b₂] (by cases o <;> rfl)
      (by simpa [Valid] using ⟨hu₂.valid hb₁, hb₂⟩)
    have hv (x : Fin N → BitVec k) : valAt t x (N + u₂.size) =
        o.eval (e₁.eval fun i => valAt s x (ids i)) (e₂.eval fun i => valAt s x (ids i)) := by
      rw [vt, ← vb₁, ← hold x, ← vb₂, ← hu₂.old x b₁ hb₁]
      cases o <;> rfl
    refine ⟨_, t, _, ?_, ((hu₁.trans hu₂).trans ht).cast rfl rfl rfl, ht.last, hv,
      fun a h₁ h₂ => ?_⟩
    · simp only [emit, BuildM.bind_apply, eu₁, eu₂, et]
    · by_cases ha₂ : a < N + u₂.size
      · by_cases ha₁ : a < N + u₁.size
        · obtain ⟨g, hg⟩ := gu₁ a h₁ ha₁
          exact ⟨g, fun x => (ht.old x a ha₂).trans ((hu₂.old x a ha₁).trans (hg x))⟩
        · obtain ⟨g, hg⟩ := gu₂ a (by omega) ha₂
          exact ⟨g, fun x => (ht.old x a ha₂).trans ((hg x).trans (congrArg g (hold x)))⟩
      · have ha' : a = N + u₂.size := by have := ht.size; omega
        exact ⟨fun v => o.eval (e₁.eval v) (e₂.eval v), fun x => by rw [ha', hv]⟩

end SExpr

/-! ### The share-wise circuit -/

/-- The program of a share-wise circuit: the expression `E j` on share `j` of each input. -/
def sharewiseBody (m n k : ℕ) (E : Fin n → SExpr k m) :
    BuildM (wordSignature k) (m * n + 0) (List (List WireId)) := do
  let outs ← (List.finRange n).mapM fun j => (E j).emit fun i => shareId n i j
  pure [outs]

/-- The share-wise circuit of a family of expressions. It has `m` input sharings, one output
sharing, and no random word. -/
def sharewise (m n k : ℕ) (E : Fin n → SExpr k m) :
    MaskedCircuit (wordSignature k) (Fin m) (Fin 1) n n :=
  MaskedCircuit.build m n n 1 0 (sharewiseBody m n k E)

section Run

variable {m n k : ℕ}

private def Depends (j : Fin n)
    (f : (Fin m → Fin n → BitVec k) → (Fin 0 → BitVec k) → BitVec k) : Prop :=
  ∀ x y, (∀ i, x i j = y i j) → ∀ ρ, f x ρ = f y ρ

private theorem share_lt (s : Word.State k (m * n + 0)) (i : Fin m) (j : Fin n) :
    shareId n i j < m * n + 0 + s.size :=
  valid_shares s i.val i.isLt _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)

/-- The run of the share-wise program on a list of indices. -/
private theorem run_list (E : Fin n → SExpr k m) (xs : List (Fin n))
    (s : Word.State k (m * n + 0)) :
    ∃ ys t d, (xs.mapM fun j => (E j).emit fun i => shareId n i j) s = (ys, t) ∧
      Step s t (xs.map fun j => (E j).size).sum 0 d ∧ Valid t ys ∧
      (∀ x ρ, ys.map (valAt t (inputs x ρ)) = xs.map fun j => (E j).eval fun i => x i j) ∧
      ∀ a, m * n + 0 + s.size ≤ a → a < m * n + 0 + t.size →
        ∃ j : Fin n, Depends j fun x ρ => valAt t (inputs x ρ) a := by
  induction xs generalizing s with
  | nil =>
    exact ⟨[], s, 0, rfl, .refl s, by simp [Valid], fun _ _ => rfl,
      fun a h₁ h₂ => absurd h₂ (by omega)⟩
  | cons j xs ih =>
    obtain ⟨b, u, d, eu, hu, hb, vb, gu⟩ :=
      (E j).run (fun i => shareId n i j) s fun i => share_lt s i j
    obtain ⟨ys, t, d', et, ht, hy, vy, gt⟩ := ih u
    have hval (x : Fin m → Fin n → BitVec k) (ρ : Fin 0 → BitVec k) :
        (fun i : Fin m => valAt s (inputs x ρ) (shareId n i j)) = fun i => x i j :=
      funext fun i => valAt_share s x ρ i j
    refine ⟨b :: ys, t, d + d', ?_, (hu.trans ht).cast (by simp) rfl rfl, ?_, ?_, ?_⟩
    · simp only [List.mapM_cons, BuildM.bind_apply, eu, et, BuildM.pure_apply]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ht.valid hb
      · exact hy a ha
    · intro x ρ
      rw [List.map_cons, List.map_cons, vy, ht.old _ b hb, vb, hval]
    · intro a h₁ h₂
      by_cases ha : a < m * n + 0 + u.size
      · obtain ⟨g, hg⟩ := gu a h₁ ha
        refine ⟨j, fun x y h ρ => ?_⟩
        change valAt t (inputs x ρ) a = valAt t (inputs y ρ) a
        rw [ht.old _ a ha, ht.old _ a ha, hg, hg, hval, hval]
        exact congrArg g (funext h)
      · exact gt a (by omega) h₂

/-- The facts about the run of the complete share-wise program. -/
private theorem run_body (E : Fin n → SExpr k m) :
    ∃ ys t d, (sharewiseBody m n k E).run' = ([ys], t) ∧
      Step (BuildState.empty (wordSignature k) (m * n + 0)) t
        ((List.finRange n).map fun j => (E j).size).sum 0 d ∧ Valid t ys ∧
      (∀ x ρ, ys.map (valAt t (inputs x ρ)) =
        (List.finRange n).map fun j => (E j).eval fun i => x i j) ∧
      ∀ a, m * n + 0 ≤ a → a < m * n + 0 + t.size →
        ∃ j : Fin n, Depends j fun x ρ => valAt t (inputs x ρ) a := by
  obtain ⟨ys, t, d, et, ht, hy, vy, gt⟩ :=
    run_list E (List.finRange n) (BuildState.empty (wordSignature k) (m * n + 0))
  refine ⟨ys, t, d, ?_, ht, hy, vy, fun a h₁ h₂ => gt a (by simpa [BuildState.empty] using h₁) h₂⟩
  change ((List.finRange n).mapM (fun j => (E j).emit fun i => shareId n i j) >>=
    fun z => pure [z]) _ = _
  simp only [BuildM.bind_apply, et, BuildM.pure_apply]

private theorem length_of_map {ys : List WireId} {t : Word.State k (m * n + 0)}
    {E : Fin n → SExpr k m}
    (vy : ∀ x ρ, ys.map (valAt t (inputs x ρ)) =
      (List.finRange n).map fun j => (E j).eval fun i => x i j) : ys.length = n := by
  have h := congrArg List.length (vy (fun _ _ => 0) fun _ => 0)
  simpa using h

end Run

variable {m n k : ℕ}

/-- The share-wise program passes the build check. -/
theorem sharewise_buildOk (E : Fin n → SExpr k m) :
    MaskedCircuit.buildOk m n n 1 0 (sharewiseBody m n k E) = true := by
  obtain ⟨ys, t, d, e, ht, hy, vy, -⟩ := run_body E
  exact buildOk_single e (ht.ok.trans rfl) (ht.rand.trans rfl) hy (length_of_map vy)

/-- The gate count of a share-wise circuit: the sum of the sizes of the expressions. -/
theorem sharewise_size (E : Fin n → SExpr k m) :
    (sharewise m n k E).size = ∑ j, (E j).size := by
  obtain ⟨ys, t, d, e, ht, -, -, -⟩ := run_body E
  change (sharewiseBody m n k E).run'.2.size = _
  rw [e, ht.size, ← List.sum_ofFn, List.ofFn_eq_map]
  exact Nat.zero_add _

/-- The gate count of a share-wise circuit with one expression for all indices. -/
theorem sharewise_size_const (e : SExpr k m) :
    (sharewise m n k fun _ => e).size = n * e.size := by
  rw [sharewise_size]
  simp

/-- A share-wise circuit uses no random word. -/
@[simp]
theorem sharewise_randCount (E : Fin n → SExpr k m) : (sharewise m n k E).randCount = 0 := rfl

/-- Output share `j` of a share-wise circuit is the value of `E j` on share `j` of the inputs. -/
theorem sharewise_output (E : Fin n → SExpr k m) (x : Fin m → Fin n → BitVec k)
    (ρ : Fin 0 → BitVec k) (l : Fin 1) (j : Fin n) :
    ((sharewise m n k E).toGadget (wordInterp k)).output x ρ l j =
      (E j).eval fun i => x i j := by
  obtain ⟨ys, t, d, e, ht, hy, vy, -⟩ := run_body E
  have h := output_list e (length_of_map vy) x ρ l
  rw [vy, ← List.ofFn_eq_map] at h
  exact congrFun (List.ofFn_injective h) j

/-- Each share-wise circuit is PINI for each order: each wire uses one share index. -/
theorem sharewise_isPINI (E : Fin n → SExpr k m) (t : ℕ) :
    IsPINI ((sharewise m n k E).toGadget (wordInterp k)) t := by
  obtain ⟨ys, s, d, e, hs, hy, vy, gates⟩ := run_body E
  let c := sharewise m n k E
  let G := c.toGadget (wordInterp k)
  by_cases hn : n = 0
  · intro P A _
    refine ⟨∅, Nat.zero_le _, simulatable_of_pointwise ?_⟩
    intro x y _ ρ
    have h : x = y := funext fun _ => funext fun j => False.elim
      (Nat.not_lt_zero _ (hn ▸ j.isLt : j.val < 0))
    rw [h]
  let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hw : ∀ w, ∃ j : Fin n, Depends j (G.wire w) := by
    rintro (_ | (i | i))
    · exact ⟨j₀, fun _ _ _ _ => rfl⟩
    · cases ha : c.src i with
      | inl p =>
        refine ⟨p.2, fun x y h ρ => ?_⟩
        exact (c.toGadget_wire_input_share _ x ρ i p ha).trans
          ((h p.1).trans (c.toGadget_wire_input_share _ y ρ i p ha).symm)
      | inr q => exact q.elim0
    · have hsz : c.size = s.size := congrArg (fun p => p.2.size) e
      obtain ⟨j, hj⟩ := gates (m * n + 0 + i.val) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (hsz ▸ i.isLt) _)
      have hval (x : Fin m → Fin n → BitVec k) (ρ : Fin 0 → BitVec k) :
          G.wire (some (.gate i)) x ρ = valAt s (inputs x ρ) (m * n + 0 + i.val) := by
        have he := wire_val (o := n) (sharewiseBody m n k E) x ρ
          (Wire.toId (Wire.gate (inputCount := m * n + 0)
            (show Fin (sharewiseBody m n k E).run'.2.size from i)))
        rw [resolve_toId] at he
        exact he.trans (by
          change valAt (sharewiseBody m n k E).run'.2 _ (m * n + 0 + i.val) = _; rw [e])
      exact ⟨j, fun x y h ρ => (hval x ρ).trans ((hj x y h ρ).trans (hval y ρ).symm)⟩
  choose idx hidx using hw
  intro P A _
  refine ⟨P.image idx, Finset.card_image_le, simulatable_of_pointwise ?_⟩
  intro x y h ρ
  funext w
  rcases Finset.mem_union.mp w.property with hw | hw
  · exact hidx w.val x y (fun i => h i _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hw))) ρ
  · obtain ⟨⟨l, j⟩, hj, he⟩ := Finset.mem_image.mp hw
    change G.wire w.val x ρ = G.wire w.val y ρ
    rw [← he]
    have hA : j ∈ A := (Finset.mem_product.mp hj).2
    exact (sharewise_output E x ρ l j).trans ((congrArg (E j).eval
      (funext fun i => h i j (Finset.mem_union_left _ hA))).trans
      (sharewise_output E y ρ l j).symm)

end PINIMixed

end Masking
