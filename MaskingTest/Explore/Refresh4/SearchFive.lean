/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.Refresh4.Checker

/-!
# A search for a refresh of five shares with four random words

This file examines one family of circuits with 5 shares `x 0, …, x 4` and 4 random words
`r 0, …, r 3` of 3 bits. A word is an element of `GF(8) = GF(2)[X] / (X ^ 3 + X + 1)`. The search finds no
4-SNI refresh in this family. It says nothing about other circuits. It is an evaluation, not a proof.

## The family

The output shares are `y i = x i + r i` for `i < 4`, and `y 4 = x 4 + r 0 + r 1 + r 2 + r 3`. The circuit
computes `y 4` as a chain: the first word is `r 0`, and each step adds one term. The terms are:

* for `i = 1, 2, 3` and a coefficient `c i` from `{2, …, 7}`, three cases:
  * case 0: `c i * y i + x i` and `(c i + 1) * y i`;
  * case 1: `c i * y i` and `(c i + 1) * y i + x i`;
  * case 2: `c i * y i`, `(c i + 1) * y i`, and `x i`;
* the term `x 4`.

The sum of the terms for `i` is `y i + x i = r i`. Thus the last word of the chain is `y 4`. The chain can
add the terms in each sequence.

A configuration is a set `c 1 < c 2 < c 3` and a case for each `i`. There are `20 * 27 = 540`
configurations. The condition `c 1 < c 2 < c 3` is a restriction of the family.

## The check

The checked words are the words of the chain after the first word, and the terms `c * y i + x i` with
`c ≠ 0`. For each set `U` of checked words with at least one word of the chain, and for each set `O` of
output shares with `|U| + |O| = 4`, the linear algebra of the linear checker must give at most `|U|`
shares. This condition is necessary for 4-SNI. The check does not examine the wires in the
multiplications by constants.

The search adds one term at a time and stops at a word that violates the condition. A node is a sequence
of terms without a violation. The empty sequence is a node also.
-/

namespace MaskingTest.Refresh4.Five

/-! ### Words over `GF(8)` -/

/-- The multiplication in `GF(2)[X] / (X ^ 3 + X + 1)`. -/
def mul (a b : Nat) : Nat :=
  let p := [0, 1, 2].foldl (fun p i => if b.testBit i then p ^^^ (a <<< i) else p) 0
  [4, 3].foldl (fun p i => if p.testBit i then p ^^^ (0b1011 <<< (i - 3)) else p) p

-- Each element other than zero has an inverse.
#guard (List.range 7).all fun a => (List.range 7).any fun b => mul (a + 1) (b + 1) == 1

/-- A linear word: the 9 coefficients of `x 0, …, x 4, r 0, …, r 3`. -/
abbrev Vec := List Nat

/-- The sum of two words. -/
def add (a b : Vec) : Vec := a.zipWith (· ^^^ ·) b

/-- The product of a word and a constant. -/
def smul (c : Nat) (a : Vec) : Vec := a.map (mul c)

/-- The word with the coefficient 1 at the position `i`. -/
def unit (i : Nat) : Vec := (List.range 9).map fun j => if i = j then 1 else 0

/-- The linear forms of the three bits of a word, in the format of the linear checker: the low 15 bits
are the coefficients of the shares. -/
def bits (v : Vec) : List Nat :=
  (List.range 3).map fun b => (List.range 9).foldl (fun acc j =>
    (List.range 3).foldl (fun acc c =>
      if (mul (v.getD j 0) (1 <<< c)).testBit b then acc ||| (1 <<< (3 * j + c)) else acc) acc) 0

/-- The output shares. -/
def ys : List Vec := (List.range 4).map (fun i => add (unit i) (unit (5 + i))) ++
  [(List.range 4).foldl (fun a i => add a (unit (5 + i))) (unit 4)]

/-- The linear forms of the output shares. -/
def ysBits : List (List Nat) := ys.map bits

/-! ### The check -/

/-- Add the forms of one word to a basis. -/
def extend (b w : List Nat) : List Nat := w.foldl insertVec b

/-- For some choice of `t` output shares, the observation needs more than `u` shares. A basis without a
vector below `2 ^ 15` has no vector without a random part. Thus it needs no share. -/
def badOut (u : Nat) : Nat → List Nat → List (List Nat) → Bool
  | 0, b, _ => b.any (· < 1 <<< 15) && decide (u < (leak 5 3 b).length)
  | _ + 1, _, [] => false
  | t + 1, b, y :: l => badOut u t (extend b y) l || badOut u (t + 1) b l

/-- The basis `b` contains `u` words. For some choice of more words from the list and of output shares, with
`u + t` elements together, the observation needs more shares than words. -/
def badSet : Nat → Nat → List Nat → List (List Nat) → Bool
  | 0, u, b, _ => badOut u 0 b ysBits
  | t + 1, u, b, l => badOut u (t + 1) b ysBits || l.tails.any fun
    | [] => false
    | w :: l' => badSet t (u + 1) (extend b w) l'

/-- The word `w` together with some of the words in `F` and some output shares violates the condition. -/
def bad (F : List (List Nat)) (w : List Nat) : Bool := badSet 3 1 (extend [] w) F

/-! ### The search -/

/-- The term `(i, c, e)` is `c * y i + e * x i`. -/
abbrev Term := Nat × Nat × Nat

/-- The word of a term. -/
def vecOf : Term → Vec
  | (i, c, e) => add (smul c (ys.getD i [])) (smul e (unit i))

/-- The result of a search: the number of nodes, the number of complete chains, and the largest number of
terms in a node. -/
structure Result where
  nodes : Nat
  complete : Nat
  depth : Nat
  deriving BEq, Repr

/-- The search below one node. The parameter `fuel` is the number of the terms that are not in the
chain. -/
def dfs : (fuel : Nat) → (F : List (List Nat)) → (cur : Vec) → (rest : List Term) → (depth : Nat) →
    Result
  | 0, _, _, _, depth => ⟨1, 1, depth⟩
  | fuel + 1, F, cur, rest, depth =>
    rest.foldl (fun s t =>
      let v := add cur (vecOf t)
      let w := bits v
      if bad F w then s else
        let s' := dfs fuel (w :: F) v (rest.erase t) (depth + 1)
        ⟨s.nodes + s'.nodes, s.complete + s'.complete, max s.depth s'.depth⟩) ⟨1, 0, depth⟩

/-- The terms for the share `i` with the coefficient `c` in the case `w`. -/
def shareTerms (i c w : Nat) : List Term :=
  match w with
  | 0 => [(i, c, 1), (i, c ^^^ 1, 0)]
  | 1 => [(i, c, 0), (i, c ^^^ 1, 1)]
  | _ => [(i, c, 0), (i, c ^^^ 1, 0), (i, 0, 1)]

/-- The terms of each configuration, in a fixed sequence. -/
def family : List (List Term) :=
  let C := [2, 3, 4, 5, 6, 7]
  C.flatMap fun a => (C.filter (a < ·)).flatMap fun b => (C.filter (b < ·)).flatMap fun c =>
    (List.range 27).map fun w =>
      (shareTerms 1 a (w % 3) ++ shareTerms 2 b (w / 3 % 3) ++ shareTerms 3 c (w / 9) ++
        [(4, 0, 1)]).mergeSort fun s t => decide (s.1 * 16 + s.2.1 * 2 + s.2.2 ≤ t.1 * 16 + t.2.1 * 2 + t.2.2)

/-- The search for one set of terms. -/
def search (terms : List Term) : Result :=
  let own := (terms.filter fun (_, c, e) => c ≠ 0 && e = 1).map fun t => bits (vecOf t)
  dfs terms.length own (unit 5) terms 0

/-- The different sets of terms, each with the number of configurations that give this set. The two
coefficients `c` and `c + 1` give the same set of terms for two different cases. -/
def classes : List (List Term × Nat) :=
  family.eraseDups.map fun t => (t, family.count t)

/-- The search for a list of sets of terms. The numbers of the nodes and of the complete chains are for
all configurations. -/
def searchAll (l : List (List Term × Nat)) : Result :=
  l.foldl (fun s (t, m) =>
    let s' := search t
    ⟨s.nodes + m * s'.nodes, s.complete + m * s'.complete, max s.depth s'.depth⟩) ⟨0, 0, 0⟩

-- The sum of the terms and of `r 0` is the output share `y 4`.
#guard family.all fun t => t.foldl (fun v s => add v (vecOf s)) (unit 5) == ys.getD 4 []
#guard family.length == 540
#guard classes.length == 189
#guard (classes.map (·.2)).sum == 540
-- The complete search: 58,956 nodes for all 540 configurations, no complete chain, and at most 5 terms
-- in a node. A complete chain has 7 to 10 terms. This check needs one to three minutes.
#guard searchAll classes == ⟨58956, 0, 5⟩
-- Two controls with one term. The word `r 0 + 2 * y 1` satisfies the condition, and the search counts a
-- complete chain. The word `r 0 + x 4` and the output share `y 0` give `x 0 + x 4`.
#guard dfs 1 [] (unit 5) [(1, 2, 0)] 0 == ⟨2, 1, 1⟩
#guard dfs 1 [] (unit 5) [(4, 0, 1)] 0 == ⟨1, 0, 0⟩

end MaskingTest.Refresh4.Five
