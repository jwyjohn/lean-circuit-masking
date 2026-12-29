/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.ThreeBits
import Mathlib.Tactic.FinCases

/-!
# The last two gates after two parallel masks

The inputs are `a,b`. The first two wires are `x = p(a,r)` and `y = q(b,s)`.
The third wire combines one member of each of the pairs `a,x` and `b,y`.
One test gives all random ports the same value. A second test gives the port
of `x` the value one and all other ports zero. If the two masks share a port,
the third wire must pass the support test for a single probe.
-/

@[expose] public section

namespace Masking.PINILimits.Parallel

open TwoBits

variable {k : ℕ}

/-- Combine two wires from different sides. At least one is a mask. -/
def mix (i : Fin 3) (o : Bin) (a b x y : BitVec k) :=
  run o (if i = 1 then a else x) (if i = 2 then b else y)

/-- Select a random port or one of the first three gate outputs. -/
def partner (v : Fin 4) (r x y w : BitVec k) : BitVec k :=
  match v.val with
  | 0 => r
  | 1 => x
  | 2 => y
  | _ => w

/-- Select a gate on the third wire or a separate mixed gate. Constants
allow negation and complement in the gate on the third wire. -/
def last (u : Fin 11) (l : Bin) (a b r x y w : BitVec k) : BitVec k :=
  match u.val with
  | 0 => run l r w
  | 1 => run l x w
  | 2 => run l y w
  | 3 => run l w w
  | 4 => run l a w
  | 5 => run l b w
  | 6 => run l 0 w
  | 7 => run l (~~~0) w
  | 8 => mix 0 l a b x y
  | 9 => mix 1 l a b x y
  | _ => mix 2 l a b x y

/-- The four tape arguments feed the two masks, the last gate and its partner. -/
def check (d : Bool) (p q : Bin) (i : Fin 3) (o : Bin)
    (u : Fin 11) (v : Fin 4) (l : Bin) (a b r s t z : BitVec 3) : Bool :=
  let x := run p a r
  let y := run q b s
  let w := mix i o a b x y
  join d (last u l a b t x y w) (partner v z x y w) == join (!d) a b

/-- A probe that reads zero at the origin can still read zero after
changing one of the inputs, if both masks have the same tape port. -/
abbrev Shared (p q : Bin) (i : Fin 3) (o : Bin) :=
  ∃ r : BitVec 3, mix i o 1 0 (run p 1 r) (run q 0 r) = 0 ∨
    mix i o 0 1 (run p 0 r) (run q 1 r) = 0

/-- Necessary sample equations for a circuit whose masks use different ports. -/
abbrev Split (f : BitVec 3 → BitVec 3 → BitVec 3 → BitVec 3 → BitVec 3 → BitVec 3 → Bool) :=
  ∃ t z : BitVec 3, f 0 0 1 0 t z ∧ f 1 0 1 0 t z ∧ f 0 1 1 0 t z ∧ f 2 1 1 0 t z

/-- Constant tapes and both possibilities for the two mask ports. -/
abbrev Pass (d : Bool) (p q : Bin) (i : Fin 3) (o : Bin) (u : Fin 11) (v : Fin 4) (l : Bin) :=
  let f := check d p q i o u v l
  (∀ a b r, f a b r r r r = true) ∧ (Shared p q i o ∨ Split f)

private def sample (d : Bool) (p q : Bin) (i : Fin 3) (o : Bin) (u : Fin 11) (v : Fin 4)
    (l : Bin) (a b r : BitVec 3) := check d p q i o u v l a b r r r r

private abbrev Exclude (d : Bool) (p q : Bin) :=
  ∀ (i : Fin 3) (o : Bin) (u : Fin 11) (v : Fin 4) (l : Bin),
    let t := sample d p q i o u v l
    t 1 2 3 → t 5 2 0 → t 1 1 1 → t 1 0 1 → t 0 1 0 → t 3 2 5 → t 2 6 1 →
    t 5 5 6 → t 0 3 3 → t 7 1 2 → t 1 1 0 →
    ¬ (Shared p q i o ∨ Split (check d p q i o u v l))

private theorem add0 : ∀ q, Exclude false 0 q := by decide +kernel
private theorem add1 : ∀ q, Exclude false 1 q := by decide +kernel
private theorem add2 : ∀ q, Exclude false 2 q := by decide +kernel
private theorem add3 : ∀ q, Exclude false 3 q := by decide +kernel
private theorem add4 : ∀ q, Exclude false 4 q := by decide +kernel
private theorem add5 : ∀ q, Exclude false 5 q := by decide +kernel

private theorem xor0 : ∀ q, Exclude true 0 q := by decide +kernel
private theorem xor1 : ∀ q, Exclude true 1 q := by decide +kernel
private theorem xor2 : ∀ q, Exclude true 2 q := by decide +kernel
private theorem xor3 : ∀ q, Exclude true 3 q := by decide +kernel
private theorem xor4 : ∀ q, Exclude true 4 q := by decide +kernel
private theorem xor5 : ∀ q, Exclude true 5 q := by decide +kernel

/-- No selection of the last two gates and outputs passes all tests. -/
theorem impossible (d : Bool) (p q : Bin) (i : Fin 3) (o : Bin)
    (u : Fin 11) (v : Fin 4) (l : Bin) : ¬ Pass d p q i o u v l := by
  have h : Exclude d p q := by
    cases d <;> fin_cases p
    · exact add0 q
    · exact add1 q
    · exact add2 q
    · exact add3 q
    · exact add4 q
    · exact add5 q
    · exact xor0 q
    · exact xor1 q
    · exact xor2 q
    · exact xor3 q
    · exact xor4 q
    · exact xor5 q
  rintro ⟨e,hs⟩
  exact h i o u v l (e 1 2 3) (e 5 2 0) (e 1 1 1) (e 1 0 1) (e 0 1 0)
    (e 3 2 5) (e 2 6 1) (e 5 5 6) (e 0 3 3) (e 7 1 2) (e 1 1 0) hs

end Masking.PINILimits.Parallel
