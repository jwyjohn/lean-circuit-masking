/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Circuit.Basis
import Mathlib.Tactic.FinCases

/-!
# Two-bit identities for the four-gate bound

The first gate combines a share and a random word. The second gate combines the
other share with either a random word or the first result. Giving all random
ports the same word is sufficient to refute correctness for the cases below.
The case of an AND or OR followed by a gate on the other share requires a separate
simulation argument in `Four`.
-/

@[expose] public section

namespace Masking.PINILimits.TwoBits

variable {k : ℕ}

/-- Use true for Boolean decoding and false for arithmetic decoding. -/
def join (d : Bool) (x y : BitVec k) : BitVec k :=
  if d then x ^^^ y else x + y

/-- The binary operations include both operand orders for subtraction. -/
abbrev Bin := Fin 6

/-- Evaluate a binary operation at the given word width. -/
def run (o : Bin) (x y : BitVec k) : BitVec k :=
  match o.val with
  | 0 => x ^^^ y
  | 1 => x &&& y
  | 2 => x ||| y
  | 3 => x + y
  | 4 => x - y
  | _ => y - x

/-- Select the shared tape value, one of the two gate results or an input share. -/
def pick (p q : Bin) (chain : Bool) (i : Fin 5) (a b r : BitVec 2) : BitVec 2 :=
  let x := run p a r
  match i.val with
  | 0 => r
  | 1 => x
  | 2 => run q (if chain then x else r) b
  | 3 => a
  | _ => b

/-- The last gate can also negate or complement a word. -/
def lastOp (l : Fin 8) (x y : BitVec 2) : BitVec 2 :=
  if h : l.val < 6 then run ⟨l.val, h⟩ x y else if l.val = 6 then -x else ~~~x

/-- The decoding equation for all two-bit inputs and constant tapes. -/
abbrev Test (d chain : Bool) (p q : Bin) (i j : Fin 5) (l : Fin 8) (z : Fin 3) :=
  ∀ a b r : BitVec 2,
    join d (lastOp l (pick p q chain i a b r) (pick p q chain j a b r))
      (pick p q chain (z.castLE (by decide)) a b r) = join (!d) a b

private abbrev Impossible (d chain : Bool) (p : Bin) :=
  ∀ (q : Bin) (i j : Fin 5) (l : Fin 8) (z : Fin 3), ¬ Test d chain p q i j l z

private theorem parallel_add : ∀ p, Impossible false false p := by decide +kernel
private theorem parallel_xor : ∀ p, Impossible true false p := by decide +kernel

private theorem chain_add : ∀ p, p ≠ 1 → p ≠ 2 → Impossible false true p := by decide +kernel
private theorem chain_xor : ∀ p, p ≠ 1 → p ≠ 2 → Impossible true true p := by decide +kernel

/-- Once the first AND and OR are excluded in a chain, correctness fails on a constant tape. -/
theorem diagonal (d chain : Bool) (p : Bin) (h : chain = true → p ≠ 1 ∧ p ≠ 2) :
    ∀ (q : Bin) (i j : Fin 5) (l : Fin 8) (z : Fin 3), ¬ Test d chain p q i j l z := by
  cases chain
  · cases d
    · exact parallel_add p
    · exact parallel_xor p
  · obtain ⟨h₁,h₂⟩ := h rfl
    cases d
    · exact chain_add p h₁ h₂
    · exact chain_xor p h₁ h₂

end Masking.PINILimits.TwoBits
