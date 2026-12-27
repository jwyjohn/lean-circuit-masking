/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/

/-!
# The search on bits: XOR gates, 4 shares, 3 random bits

The class: circuits with 4 input shares, `m` random bits, and an arbitrary number of XOR gates with
two inputs, in an arbitrary sequence. The circuit must keep the secret and must be 3-SNI.

Each wire is a linear form in the shares and in the random bits. A form is a number: the low 4
bits are the coefficients of the shares, the next `m` bits are the coefficients of the random bits.

A candidate is a tuple `(y₀, y₁, y₂, y₃)` of forms with `y₀ ⊕ y₁ ⊕ y₂ ⊕ y₃ = x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃`.
The search uses three necessary conditions.

1. `outputsOk`: no sum of at most 3 outputs is a nonzero form without a random part.
2. `safe`: for each wire `w` and each set of at most 2 outputs, the sum has a random part or
   uses at most one input share.
3. `closure`: the circuit has only safe wires. Thus each wire is in the smallest set that contains
   the inputs and that contains each safe sum of two of its members. This is correct for
   each number of gates and for each sequence of the gates.

If no candidate has all outputs in its closure, then no circuit of the class exists. The theorem
`Masking.bool_refresh_not_isSNI` proves a stronger statement in the kernel. The search is an
independent check of this theorem by evaluation.
-/

namespace MaskingTest.Refresh4.Bits

/-- The number of shares in a form without a random part. -/
def weight (f : Nat) : Nat := f % 2 + f / 2 % 2 + f / 4 % 2 + f / 8 % 2

/-- The sums of at most two outputs. -/
def sums2 (y : Array Nat) : List Nat :=
  let a := y[0]!; let b := y[1]!; let c := y[2]!; let d := y[3]!
  [0, a, b, c, d, a ^^^ b, a ^^^ c, a ^^^ d, b ^^^ c, b ^^^ d, c ^^^ d]

/-- The sums of exactly three outputs. -/
def sums3 (y : Array Nat) : List Nat :=
  let a := y[0]!; let b := y[1]!; let c := y[2]!; let d := y[3]!
  [a ^^^ b ^^^ c, a ^^^ b ^^^ d, a ^^^ c ^^^ d, b ^^^ c ^^^ d]

/-- Condition 1. A form below 16 has no random part. -/
def outputsOk (y : Array Nat) : Bool :=
  (sums2 y).all (fun f => f == 0 || 16 ≤ f) && (sums3 y).all (fun f => f == 0 || 16 ≤ f)

/-- Condition 2 for the wire `w`. The argument `s` is `sums2 y`. -/
def safe (s : List Nat) (w : Nat) : Bool :=
  s.all fun f => 16 ≤ f ^^^ w || weight (f ^^^ w) ≤ 1

/-- The inputs of the circuit: 4 shares and `m` random bits. -/
def inputs (m : Nat) : List Nat := (List.range (4 + m)).map (1 <<< ·)

/-- Condition 3: the closure of the inputs under the safe sums. -/
def closure (m : Nat) (s : List Nat) : Array Bool := Id.run do
  let N := 2 ^ (4 + m)
  let ok := ((List.range N).map (safe s)).toArray
  let mut seen := Array.replicate N false
  let mut members : List Nat := []
  let mut todo := inputs m
  for _ in List.range (N * N) do
    match todo with
    | [] => break
    | w :: rest =>
      todo := rest
      if seen[w]! then continue
      seen := seen.set! w true
      members := w :: members
      for v in members do
        let u := v ^^^ w
        if ok[u]! && !seen[u]! then todo := u :: todo
  return seen

/-- The counts of a search. -/
structure Count where
  /-- The number of candidates. -/
  candidates : Nat := 0
  /-- The number of candidates with condition 1. -/
  outputs : Nat := 0
  /-- The number of these candidates for which all inputs are safe wires. -/
  inputs : Nat := 0
  /-- The number of these candidates for which the closure contains all outputs. -/
  reached : Nat := 0
deriving Repr, BEq

/-- Examine one candidate. -/
def step (m : Nat) (n : Count) (a b c : Nat) : Count :=
  let y := #[a, b, c, 15 ^^^ a ^^^ b ^^^ c]
  let n := { n with candidates := n.candidates + 1 }
  if !outputsOk y then n else
    let n := { n with outputs := n.outputs + 1 }
    let s := sums2 y
    if !(inputs m).all (safe s) then n else
      let n := { n with inputs := n.inputs + 1 }
      let seen := closure m s
      if y.all fun f => seen[f]! then { n with reached := n.reached + 1 } else n

/-- The search over all output maps for which the first output is in the list `as`. -/
def search (m : Nat) (as : List Nat) : Count := Id.run do
  let N := 2 ^ (4 + m)
  let mut n : Count := {}
  for a in as do
    for b in List.range N do
      for c in List.range N do
        n := step m n a b c
  return n

/-- The search over all output maps with fixed random parts. -/
def searchMasks (m a b c : Nat) : Count := Id.run do
  let mut n : Count := {}
  for i in List.range 16 do
    for j in List.range 16 do
      for l in List.range 16 do
        n := step m n (16 * a + i) (16 * b + j) (16 * c + l)
  return n

-- Control with a positive result: 4 random bits, and the masks of the ring refresh.
-- The random part of output `i` is `r i ⊕ r (i - 1)`.
-- The three conditions are necessary only. Thus the count can include maps without a 3-SNI circuit.
#guard searchMasks 4 0b1001 0b0011 0b0110 ==
  { candidates := 4096, outputs := 4096, inputs := 4096, reached := 4096 }

-- The complete search with 3 random bits: 128 ^ 3 = 2097152 candidates. No candidate is left.
#guard search 3 (List.range 128) ==
  { candidates := 2097152, outputs := 688128, inputs := 3000, reached := 0 }

end MaskingTest.Refresh4.Bits
