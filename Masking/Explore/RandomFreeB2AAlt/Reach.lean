/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.RandomFreeB2AAlt.Walsh
public import Masking.Gadgets.Goubin

/-!
# Reachable bit functions

Each derivation describes a finite circuit. A gate may read any two available wires.
The security test applies to its result. Outputs also have a test on each entire word.
-/

@[expose] public section

namespace Masking
namespace RandomFreeB2AAlt

variable {k : ℕ} {V W : Type}

/-- Applying a function to one independent wire preserves independence. -/
theorem Independent.map [Fintype V] [DecidableEq V] [DecidableEq W]
    {f : WireFn k V} (hf : Independent f) (g : V → W) :
    Independent (fun a b => g (f a b)) :=
  fun s t => (hf s t).comp g

/-- The first input word has a fixed distribution. -/
theorem first_independent (k : ℕ) : Independent (k := k) (fun a _ => a) :=
  fun _ _ => .refl _

/-- The second input word is uniform for every secret. -/
theorem second_uniform (s : BitVec k) : IsUniform (fun a => a ^^^ s) := by
  simpa only [BitVec.xor_comm s] using isUniform_xor_left s

/-- The second input word has a fixed distribution. -/
theorem second_independent (k : ℕ) : Independent (k := k) (fun _ b => b) :=
  fun s t => (second_uniform s).sameDist (second_uniform t)

/-- With the second share preserved, the first arithmetic share is uniform. -/
theorem phi_uniform (s : BitVec k) : IsUniform (fun a => goubinPhi a (a ^^^ s)) := by
  have h : Function.Bijective (s - ·) :=
    Function.Involutive.bijective (by intro b; simp)
  simpa [Function.comp_def, goubinPhi, ← BitVec.xor_assoc] using
    (second_uniform s).comp_bijective h

/-- A valid conversion preserves the secret and hides it in each output word. -/
def ValidPair (x y : WireFn k (BitVec k)) : Prop :=
  (∀ a b, x a b + y a b = a ^^^ b) ∧ Independent x ∧ Independent y

/-- The pair with unchanged second share is valid for all widths. -/
theorem phi_valid (k : ℕ) : ValidPair (k := k) goubinPhi (fun _ b => b) :=
  ⟨goubinPhi_add, fun s t => (phi_uniform s).sameDist (phi_uniform t), second_independent k⟩

/-- A bit wire on two input words. -/
abbrev BitFn (k : ℕ) := WireFn k Bool

/-- Bit `i` of the first share. -/
def left (i : ℕ) : BitFn k := fun a _ => a.getLsbD i

/-- Bit `i` of the second share. -/
def right (i : ℕ) : BitFn k := fun _ b => b.getLsbD i

/-- Apply a binary truth table to two wires. -/
def gate (op : Bool → Bool → Bool) (x y : BitFn k) : BitFn k :=
  fun a b => op (x a b) (y a b)

/-- The closure under all sixteen binary Boolean gates with a check on each new wire. -/
inductive Reachable : BitFn k → Prop where
  /-- A bit of the first input. -/
  | leftBit (i : ℕ) (hi : i < k) : Reachable (left i)
  /-- A bit of the second input. -/
  | rightBit (i : ℕ) (hi : i < k) : Reachable (right i)
  /-- Combine two derivations and check the new probe. -/
  | combine (op : Bool → Bool → Bool) {x y : BitFn k}
      (hx : Reachable x) (hy : Reachable y) (h : Independent (gate op x y)) :
      Reachable (gate op x y)

/-- Every wire in the closure is independent of the secret. -/
theorem Reachable.independent {x : BitFn k} (h : Reachable x) : Independent x := by
  cases h with
  | leftBit i _ => exact (first_independent k).map (·.getLsbD i)
  | rightBit i _ => exact (second_independent k).map (·.getLsbD i)
  | combine _ _ _ h => exact h

/-- Any class containing the inputs and closed under secure gates contains the closure. -/
theorem Reachable.least (P : BitFn k → Prop)
    (hl : ∀ i < k, P (left i)) (hr : ∀ i < k, P (right i))
    (step : ∀ op x y, P x → P y → Independent (gate op x y) → P (gate op x y))
    {x : BitFn k} (h : Reachable x) : P x := by
  induction h with
  | leftBit i hi => exact hl i hi
  | rightBit i hi => exact hr i hi
  | combine op _ _ hs ihx ihy => exact step op _ _ ihx ihy hs

/-- A bit of a word-valued function. -/
def bit (f : WireFn k (BitVec k)) (i : ℕ) : BitFn k := fun a b => (f a b).getLsbD i

/-- Both words form a valid pair and all of their bits have secure derivations. -/
def Conversion (x y : WireFn k (BitVec k)) : Prop :=
  ValidPair x y ∧ ∀ i < k, Reachable (bit x i) ∧ Reachable (bit y i)

/-- The low output bit is the low bit of the first share. -/
theorem bit_zero (hk : 0 < k) : bit (k := k) goubinPhi 0 = left 0 := by
  funext a b
  rw [bit, getLsbD_goubinPhi _ _ 0 hk, borrow_zero, Bool.xor_false]
  rfl

/-- Four gates give the high bit at width two. The third gate computes `¬x ∧ y`. -/
def twoUpper : BitFn 2 :=
  let t := gate xor (right 0) (left 1)
  let u := gate and (left 0) t
  let v := gate (fun x y => !x && y) (left 0) (left 1)
  gate xor u v

/-- The four-gate expression computes the high bit of the required difference. -/
theorem twoUpper_eq : twoUpper = bit goubinPhi 1 := by
  funext a b
  rw [bit, getLsbD_goubinPhi _ _ _ (by decide), borrow_xor_self_succ, borrow_zero]
  simp only [twoUpper, gate, left, right]
  cases a.getLsbD 0 <;> cases a.getLsbD 1 <;> cases b.getLsbD 0 <;> rfl

/-- The high bit is reachable. The proof uses the four displayed gates and checks each new wire. -/
theorem twoUpper_reachable : Reachable twoUpper := by
  have a := Reachable.leftBit (k := 2) 0 (by decide)
  have p := Reachable.leftBit (k := 2) 1 (by decide)
  have b := Reachable.rightBit (k := 2) 0 (by decide)
  have t := Reachable.combine xor b p (by decide)
  have u := Reachable.combine and a t (by decide)
  have v := Reachable.combine (fun x y => !x && y) a p (by decide)
  apply Reachable.combine xor u v
  change Independent twoUpper
  rw [twoUpper_eq]
  exact (phi_valid 2).2.1.map (·.getLsbD 1)

/-- At width two the low bit and the second share use input wires directly. -/
theorem two_conversion : Conversion (k := 2) goubinPhi (fun _ b => b) := by
  refine ⟨phi_valid _, fun i hi => ⟨?_, .rightBit i hi⟩⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · rw [bit_zero hi]
    exact .leftBit 0 hi
  · rw [← twoUpper_eq]
    exact twoUpper_reachable

/-- At width two, toggling bit one of the second input preserves both first output bits.
Toggling bit zero of the first input preserves both second output bits. -/
theorem two_output_toggles : ∀ (a b : BitVec 2) (i : Fin 2),
    bit goubinPhi i.val a (b ^^^ 2) = bit goubinPhi i.val a b ∧
    bit (fun _ y => y) i.val (a ^^^ 1) b = bit (fun _ y => y) i.val a b := by
  decide

namespace Two

/-- The four input wires at width two. -/
def inputs : List (BitFn 2) := [left 0, left 1, right 0, right 1]

/-- With `basic = true` use the operations of `boolSignature`. A constant ignores
both arguments and a negation ignores one. Otherwise allow all binary tables. -/
def Allowed (basic : Bool) (op : Bool → Bool → Bool) : Prop :=
  basic = false ∨ op = xor ∨ op = and ∨ op = (fun x _ => !x) ∨ op = (fun _ y => !y) ∨
    op = (fun _ _ => false) ∨ op = (fun _ _ => true)

/-- A straight-line program adds one independent bit per gate. Each argument and
each output may read any available wire. The index counts the remaining gates. -/
inductive Program (basic : Bool) (x y : WireFn 2 (BitVec 2)) : ℕ → List (BitFn 2) → Prop where
  /-- Select the four output bits at no cost. -/
  | done {ws} (h : bit x 0 ∈ ws ∧ bit x 1 ∈ ws ∧ bit y 0 ∈ ws ∧ bit y 1 ∈ ws) :
      Program basic x y 0 ws
  /-- Append a gate. Its two arguments may coincide. -/
  | step {n ws} (op : Bool → Bool → Bool) (f g : BitFn 2) (ho : Allowed basic op)
      (hf : f ∈ ws) (hg : g ∈ ws) (hi : Independent (gate op f g))
      (next : Program basic x y n (gate op f g :: ws)) : Program basic x y (n+1) ws

/-- Some valid output pair has a program within the gate budget. -/
def Fits (basic : Bool) (budget : ℕ) : Prop :=
  ∃ x y, ValidPair x y ∧ ∃ n ≤ budget, Program basic x y n inputs

private theorem outputs {ws : List (BitFn 2)} (h : twoUpper ∈ ws)
    (a : left 0 ∈ ws) (b : right 0 ∈ ws) (q : right 1 ∈ ws) (basic : Bool) :
    Program basic goubinPhi (fun _ y => y) 0 ws := by
  apply Program.done
  rw [bit_zero (by decide), ← twoUpper_eq]
  exact ⟨a, h, b, q⟩

/-- A four-gate program uses a single gate for `¬x ∧ y`. -/
theorem four (n : ℕ) (h : 4 ≤ n) : Fits false n := by
  refine ⟨_, _, phi_valid 2, 4, h, ?_⟩
  let t := gate xor (right (k := 2) 0) (left 1)
  let u := gate and (left (k := 2) 0) t
  let v := gate (fun x y => !x && y) (left (k := 2) 0) (left 1)
  refine .step xor (right 0) (left 1) (.inl rfl) (by simp [inputs]) (by simp [inputs])
    (by decide) ?_
  refine .step and (left 0) t (.inl rfl) (by simp [inputs]) (.head _) (by decide +revert) ?_
  refine .step (fun x y => !x && y) (left 0) (left 1) (.inl rfl)
    (by simp [inputs]) (by simp [inputs]) (by decide) ?_
  refine .step xor u v (.inl rfl) (.tail _ (.head _)) (.head _) twoUpper_reachable.independent ?_
  exact outputs (.head _) (by simp [inputs]) (by simp [inputs]) (by simp [inputs]) _

/-- A five-gate program uses a separate negation in the Boolean basis. -/
theorem five (n : ℕ) (h : 5 ≤ n) : Fits true n := by
  refine ⟨_, _, phi_valid 2, 5, h, ?_⟩
  let t := gate xor (right (k := 2) 0) (left 1)
  let u := gate and (left (k := 2) 0) t
  let neg := gate (fun x _ => !x) (left (k := 2) 0) (left 0)
  let v := gate and neg (left 1)
  refine .step xor (right 0) (left 1) (by simp [Allowed]) (by simp [inputs]) (by simp [inputs])
    (by decide) ?_
  refine .step and (left 0) t (by simp [Allowed]) (by simp [inputs]) (.head _)
    (by decide +revert) ?_
  refine .step (fun x _ => !x) (left 0) (left 0) (by simp [Allowed])
    (by simp [inputs]) (by simp [inputs]) (by decide) ?_
  refine .step and neg (left 1) (by simp [Allowed]) (.head _) (by simp [inputs])
    (by decide +revert) ?_
  refine .step xor u v (by simp [Allowed]) (.tail _ (.tail _ (.head _))) (.head _)
    twoUpper_reachable.independent ?_
  exact outputs (.head _) (by simp [inputs]) (by simp [inputs]) (by simp [inputs]) _

end Two

end RandomFreeB2AAlt
end Masking
