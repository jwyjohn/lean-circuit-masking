/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Columns

/-!
# An obstruction to a fifth carry layer

Consider a decoded formula for bit four of the sum of three words.
The available bits are the low five bits of each operand, the low four
sum bits and the extra majority bit of column one used by the four-bit
conversion. On sixteen inputs every quadratic polynomial in these bits
has even weight. The required bit has weight one.
-/

@[expose] public section

namespace Masking.PINILimits.Fifth

/-- The low five bits of three arithmetic shares. -/
abbrev Input := Fin 3 → BitVec 5

/-- An operand bit, a lower sum bit, the column-one majority or the constant one. -/
abbrev Index := (Fin 3 × Fin 5) ⊕ Fin 4 ⊕ Bool

/-- Values available before the fifth bit is computed. -/
def source : Index → Input → Bool
  | .inl (j,i), x => (x j).getLsbD i
  | .inr (.inl i), x => (x 0 + x 1 + x 2).getLsbD i
  | .inr (.inr false), x =>
      ((x 0 &&& x 1) ^^^ (x 1 &&& x 2) ^^^ (x 2 &&& x 0)).getLsbD 1
  | .inr (.inr true), _ => true

/-- An arbitrary XOR of products of at most two available bits. -/
inductive Quadratic : (Input → Bool) → Prop where
  /-- The empty sum. -/
  | zero : Quadratic (fun _ => false)
  /-- One more monomial. A constant factor permits a linear term. -/
  | term (i j : Index) {f : Input → Bool} (h : Quadratic f) :
      Quadratic (fun x => (source i x && source j x) ^^ f x)

private def samples : List Input := do
  let v ← [0,2]
  let a ← [0,4]
  let b ← [0,4]
  let c ← [0,4]
  return ![1+v+a,1+b,c]

private def weight (s : List Input) (f : Input → Bool) :=
  s.foldr (fun x b => f x ^^ b) false

private theorem even_term : ∀ i j : Index,
    weight samples (fun x => source i x && source j x) = false := by decide +kernel

private theorem weight_xor (s : List Input) (f g : Input → Bool) :
    weight s (fun x => f x ^^ g x) = (weight s f ^^ weight s g) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change ((f x ^^ g x) ^^ weight s _) = ((f x ^^ weight s f) ^^ (g x ^^ weight s g))
    rw [ih]
    cases f x <;> cases g x <;> cases weight s f <;> cases weight s g <;> rfl

private theorem even {f : Input → Bool} (h : Quadratic f) : weight samples f = false := by
  induction h with
  | zero => rfl
  | term i j h ih => rw [weight_xor, even_term, ih]; rfl

/-- At each width at least five, no quadratic formula over these sources
can give bit four of the sum for all three-share inputs. -/
theorem no_quadratic {k : ℕ} (hk : 5 ≤ k) {f : Input → Bool} (h : Quadratic f) :
    ¬ ∀ x : Fin 3 → BitVec k, f (fun i => (x i).setWidth 5) =
      (x 0 + x 1 + x 2).getLsbD 4 := by
  intro he
  have eq : f = fun x => (x 0 + x 1 + x 2).getLsbD 4 := by
    funext x
    have e := he (fun i => (x i).setWidth k)
    have bit (w : BitVec k) : w.getLsbD 4 = (w.setWidth 5).getLsbD 4 := by simp
    rw [bit,BitVec.setWidth_add _ _ hk,BitVec.setWidth_add _ _ hk] at e
    simpa only [BitVec.setWidth_setWidth_of_le _ hk,BitVec.setWidth_eq] using e
  have hf := even h
  rw [eq] at hf
  exact Bool.false_ne_true hf.symm

end Masking.PINILimits.Fifth
