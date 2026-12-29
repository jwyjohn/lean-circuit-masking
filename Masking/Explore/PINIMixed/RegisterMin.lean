/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisterPair

/-!
# Least register count through width three

Both circuits send a masked correction from the first branch and a
masked share from the other branch. For B2A the correction changes
sign at odd addresses. For A2B the correction uses three coefficients.
-/

@[expose] public section

namespace Masking.PINIMixed

namespace Pipeline.Table.Exchange

open SExpr
variable {k : ℕ}

/-- Negate the correction at an odd address. -/
def sign (p b : SExpr k 3) : SExpr k 3 :=
  let bit := bin .and b (const 1)
  bin .add (bin .xor p (un .neg bit)) bit

/-- A three-coefficient function of the two low bits of the address. -/
def form (p b : SExpr k 3) : SExpr k 3 :=
  let term := fun i j => bin .and (bin .and (un (.shl i) p) (un (.shl j) b)) (const 4)
  let base := bin .xor (un (.shl 1) (bin .and p (const 1))) (bin .and p (const 4))
  bin .xor (bin .xor base (term 2 1)) (term 1 2)

/-- The additive correction at address zero. -/
def diff (x r : SExpr k 3) := bin .sub (bin .sub (bin .xor x r) x) r

/-- The three Boolean coefficients of the correction. -/
def coeff (x r : SExpr k 3) : SExpr k 3 :=
  let lo := bin .and (bin .and x (const 1)) r
  let mid := bin .and (bin .and (un (.shl 1) x) (const 2)) r
  let hi := bin .and (bin .xor (bin .xor (bin .add x r) x) r) (const 4)
  bin .xor (bin .xor lo mid) hi

/-- B2A messages and local functions for widths of at most three bits. -/
def arithmetic (k : ℕ) : Exchange k where
  send := bin .add (inp 2) (diff (inp 0) (inp 1))
  inj _ _ := fun _ _ h => add_right_cancel h
  left := bin .sub (bin .xor (inp 0) (inp 2)) (sign (inp 1) (inp 2))
  right :=
    let b := bin .xor (inp 0) (inp 1)
    bin .add (sign (inp 2) b) (bin .sub (inp 0) b)
  depth := rfl

/-- A2B messages and local functions for widths of at most three bits. -/
def boolean (k : ℕ) : Exchange k where
  send := bin .xor (inp 2) (coeff (inp 0) (inp 1))
  inj _ _ := fun _ _ h => (BitVec.xor_left_inj _).mp h
  left := bin .xor (bin .add (inp 0) (inp 2)) (form (inp 1) (inp 2))
  right := bin .xor (form (inp 2) (bin .xor (inp 0) (inp 1))) (inp 1)
  depth := rfl

private theorem signs (hk : k = 2 ∨ k = 3) :
    ∀ x y r p : BitVec k,
      let b := y ^^^ r
      let a := p + (((x ^^^ r) - x) - r)
      let s := fun t => (t ^^^ -(b &&& 1)) + (b &&& 1)
      (x ^^^ b) - s p + (s a + (y-b)) = x ^^^ y := by
  rcases hk with rfl | rfl <;> decide

private theorem forms (hk : k = 2 ∨ k = 3) :
    ∀ x y r p : BitVec k,
      let b := y ^^^ r
      let a := p ^^^ ((((x &&& 1) &&& r) ^^^ (((x <<< 1) &&& 2) &&& r)) ^^^
        (((x+r) ^^^ x ^^^ r) &&& 4))
      let f := fun t : BitVec k => ((t &&& 1) <<< 1) ^^^ (t &&& 4) ^^^
        (((t <<< 2) &&& (b <<< 1)) &&& 4) ^^^ (((t <<< 1) &&& (b <<< 2)) &&& 4)
      ((x+b) ^^^ f p) ^^^ (f a ^^^ r) = x+y := by
  rcases hk with rfl | rfl <;> decide

/-- The two registers suffice for B2A in widths two and three. -/
theorem arithmetic_implements (hk : k = 2 ∨ k = 3) :
    Implements ((arithmetic k).layout.circuit.toGadget (regInterp (wordInterp k)))
      (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (fun s => s) := by
  intro x a i
  change Fin 2 → BitVec k at a
  rw [Subsingleton.elim i 0,(arithmetic k).layout.output]
  simp only [addEncoding,xorEncoding,Fin.sum_univ_two,xorSum_two]
  exact signs hk (x 0 0) (x 0 1) (a 0) (a 1)

/-- The two registers suffice for A2B in widths two and three. -/
theorem boolean_implements (hk : k = 2 ∨ k = 3) :
    Implements ((boolean k).layout.circuit.toGadget (regInterp (wordInterp k)))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) := by
  intro x a i
  change Fin 2 → BitVec k at a
  rw [Subsingleton.elim i 0,(boolean k).layout.output]
  simp only [addEncoding,xorEncoding,Fin.sum_univ_two,xorSum_two]
  exact forms hk (x 0 0) (x 0 1) (a 0) (a 1)

end Pipeline.Table.Exchange

open Pipeline.Table.Exchange

/-- Exact minimum for B2A at positive order through width three. -/
theorem isLeast_regCount_isRobustPINI_b2a (k t : ℕ) (hk : k ≤ 3) (ht : 1 ≤ t) :
    IsLeast (registeredCosts k t (xorEncoding 2 k) (addEncoding 2 (BitVec k)) (·.regCount))
      (if k ≤ 1 then 0 else 2) := by
  split
  · exact (direct_costs t (by assumption) (·.regCount) (Registered.A2B.direct k).regCount).2
  · let w := (arithmetic k).layout
    refine ⟨⟨w.circuit,w.wellFormed,rfl,arithmetic_implements (by omega),w.secure t,w.regCount⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact two_le_regCount_of_isRobustPINI_b2a c hm (by omega) ht hi hp

/-- Exact minimum for A2B at positive order through width three. -/
theorem isLeast_regCount_isRobustPINI_a2b (k t : ℕ) (hk : k ≤ 3) (ht : 1 ≤ t) :
    IsLeast (registeredCosts k t (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (·.regCount))
      (if k ≤ 1 then 0 else 2) := by
  split
  · exact (direct_costs t (by assumption) (·.regCount) (Registered.A2B.direct k).regCount).1
  · let w := (boolean k).layout
    refine ⟨⟨w.circuit,w.wellFormed,rfl,boolean_implements (by omega),w.secure t,w.regCount⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact two_le_regCount_of_isRobustPINI_a2b c hm (by omega) ht hi hp

end Masking.PINIMixed
