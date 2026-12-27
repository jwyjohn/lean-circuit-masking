/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Std.Data.HashSet
import Masking.Explore.RandomFreeB2A.WordTwo

/-!
# Exhaustive search for small conversions without randomness

The theorems of `Masking.Explore.RandomFreeB2A` give a conversion for each `k`. This file examines
a different question for `k = 2`: what is the smallest number of gates?
The results are evaluations. They are not proofs.

## The search space

A program is a list of gates. Each gate reads the inputs or the earlier gates. The inputs are the
shares `a` and `r`. There is no random input. The search keeps a program only if the distribution
of each wire is the same for each secret.

* **Bit level.** The inputs are the bits `a_0, r_0, a_1, r_1`. The gates are NOT, XOR, AND, and the
  two constants: all gates of `boolSignature`. A wire is a truth table with 16 entries.
* **Word level.** The inputs are the words `a` and `r` of 2 bits. The gates are all gates of
  `wordSignature 2`: the 4 constants, `not`, `neg`, `shl 1`, `shr 1`, `xor`, `and`, `or`, `add`,
  `sub`. A shift by 0 is the identity, and a shift by 2 or more is the constant 0. Thus these
  shifts give no new function in fewer gates. A wire is a table with 16 entries of 2 bits.

A gate with two equal arguments gives a constant, the same wire, or `shl 1` of the wire. The other
gates give these functions also. Thus `Problem.next` uses two different wires for a binary gate.
The function `wordLastGateSet` also examines the subtraction of a wire from itself. The result is the
constant 0, which is in the list of the constants. This has no effect on the result.

A state of the search is the set of the functions of the wires. Two programs with the same set are
equal for the search. A gate that computes an existing function is not useful, and the search
does not add it. Thus the search is exhaustive for the number of gates.

**The goal.** The set has functions for the two arithmetic shares: at the bit level four functions
`A_0, A_1, B_0, B_1`, at the word level two functions `A, B`, with `A + B = a ⊕ r` modulo 4.
The goal does not fix `B = r`.
-/

namespace MaskingTest.RandomFreeB2A.Search

/-- A search problem. A function of the inputs is a number: its table. -/
structure Problem where
  /-- The functions of the inputs. -/
  inputs : List UInt64
  /-- The functions that one gate gives without arguments. -/
  consts : List UInt64
  /-- The functions that one gate gives from one wire. -/
  unary : UInt64 → List UInt64
  /-- The functions that one gate gives from two different wires, in the two sequences. -/
  binary : UInt64 → UInt64 → List UInt64
  /-- The distribution of the function does not depend on the secret. -/
  secure : UInt64 → Bool
  /-- The set of functions has the output shares. -/
  goal : List UInt64 → Bool

/-- Insert a function into a sorted list without repetition. -/
def insertSorted (x : UInt64) : List UInt64 → List UInt64
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

/-- The new secure functions that one gate gives. -/
def Problem.next (p : Problem) (ws : List UInt64) : List UInt64 :=
  let all := p.consts ++ ws.flatMap p.unary ++
    ws.flatMap fun u => ws.flatMap fun v => if u < v then p.binary u v else []
  (all.filter fun f => !ws.contains f && p.secure f).eraseDups

/-- One level of the search: add one gate to each set. -/
def Problem.step (p : Problem) (level : Array (List UInt64)) : Array (List UInt64) := Id.run do
  let mut seen : Std.HashSet (List UInt64) := {}
  let mut out := #[]
  for ws in level do
    for f in p.next ws do
      let ws' := insertSorted f ws
      unless seen.contains ws' do
        seen := seen.insert ws'
        out := out.push ws'
  return out

/-- The levels `0, …, depth` of the search. The result is, for each number of gates, the number of
sets of functions and the number of sets that satisfy the goal. -/
def Problem.run (p : Problem) (depth : Nat) : List (Nat × Nat) := Id.run do
  let mut level := #[p.inputs.foldr insertSorted []]
  let mut out := [(level.size, (level.filter p.goal).size)]
  for _ in [0:depth] do
    level := p.step level
    out := out ++ [(level.size, (level.filter p.goal).size)]
  return out

/-- The sets with `depth` gates. -/
def Problem.level (p : Problem) (depth : Nat) : Array (List UInt64) :=
  (List.range depth).foldl (fun level _ => p.step level) #[p.inputs.foldr insertSorted []]

/-- The first set that satisfies the goal after one more gate. This function does not store the
next level. -/
def Problem.lastGate (p : Problem) (level : Array (List UInt64)) : Option (List UInt64) :=
  level.findSome? fun ws => (p.next ws).findSome? fun f =>
    if p.goal (f :: ws) then some (f :: ws) else none

/-- The number of ones of a table with 16 entries. -/
def ones (x : UInt64) : Nat :=
  let m₁ : UInt64 := 0x5555
  let m₂ : UInt64 := 0x3333
  let m₃ : UInt64 := 0x0f0f
  let m₄ : UInt64 := 0x1f
  let x₁ : UInt64 := x - ((x >>> 1) &&& m₁)
  let x₂ : UInt64 := (x₁ &&& m₂) + ((x₁ >>> 2) &&& m₂)
  let x₃ : UInt64 := (x₂ + (x₂ >>> 4)) &&& m₃
  let x₄ : UInt64 := (x₃ + (x₃ >>> 8)) &&& m₄
  x₄.toNat

/-- The table of a predicate. The entry `4 * a + r` is the value for the shares `a` and `r`. -/
def table (f : Nat → Nat → Bool) : UInt64 :=
  (List.range 16).foldl (fun t i => if f (i / 4) (i % 4) then t ||| (1 <<< i.toUInt64) else t) 0

/-- The entries of the table that belong to the secret `s = a ⊕ r`. -/
def classMasks : List UInt64 := (List.range 4).map fun s => table fun a r => a ^^^ r == s

/-- The number of ones is the same for each secret. -/
def balanced (x : UInt64) : Bool :=
  match classMasks.map fun m => ones (x &&& m) with
  | c :: cs => cs.all (· == c)
  | [] => true

/-! ### The bit level -/

/-- The two bits of the secret. -/
def secretBits : UInt64 × UInt64 :=
  (table fun a r => (a ^^^ r).testBit 0, table fun a r => (a ^^^ r).testBit 1)

/-- The search problem at the bit level for two bits. -/
def bitProblem : Problem where
  inputs := [table fun a _ => a.testBit 0, table fun _ r => r.testBit 0,
    table fun a _ => a.testBit 1, table fun _ r => r.testBit 1]
  consts := [0, 0xffff]
  unary u := [u ^^^ 0xffff]
  binary u v := [u ^^^ v, u &&& v]
  secure := balanced
  goal ws :=
    let (s₀, s₁) := secretBits
    ws.any fun a₀ =>
      let b₀ := a₀ ^^^ s₀
      a₀ ≤ b₀ && ws.contains b₀ &&
        let t := s₁ ^^^ (a₀ &&& b₀)
        ws.any fun a₁ => ws.contains (a₁ ^^^ t)

/-! ### The word level

The low 16 bits of the table are bit 0 of the values. The next 16 bits are bit 1. -/

/-- The table of a function with values of two bits. -/
def wordTable (f : Nat → Nat → Nat) : UInt64 :=
  table (fun a r => (f a r).testBit 0) ||| (table (fun a r => (f a r).testBit 1) <<< 16)

/-- The table of bit 0 of the values. -/
def lowTable (x : UInt64) : UInt64 := x &&& (0xffff : UInt64)

/-- The addition modulo 4 of two tables. -/
def addTable (x y : UInt64) : UInt64 := x ^^^ y ^^^ (lowTable (x &&& y) <<< 16)

/-- The bitwise complement of a table. -/
def notTable (x : UInt64) : UInt64 := x ^^^ 0xffffffff

/-- The negation modulo 4 of a table. -/
def negTable (x : UInt64) : UInt64 := addTable (notTable x) 0xffff

/-- The search problem at the word level for two bits. -/
def wordProblem : Problem where
  inputs := [wordTable fun a _ => a, wordTable fun _ r => r]
  consts := (List.range 4).map fun c => wordTable fun _ _ => c
  unary u := [notTable u, negTable u, lowTable u <<< 16, u >>> 16]
  binary u v := [u ^^^ v, u &&& v, u ||| v, addTable u v, addTable u (negTable v),
    addTable v (negTable u)]
  -- These three numbers of ones give the number of times that each value occurs.
  secure u := balanced (lowTable u) && balanced (u >>> 16) && balanced (lowTable u &&& (u >>> 16))
  goal ws :=
    let s := wordTable fun a r => a ^^^ r
    ws.any fun x => ws.contains (addTable s (negTable x))

/-- One bit of a 64-bit word that depends on the function `f`. -/
def hashBit (f : UInt64) : UInt64 := (1 : UInt64) <<< ((f * 0x9e3779b97f4a7c15) >>> 58)

/-- One more gate at the word level, for a set `ws` that does not satisfy the goal.

The new function must be one of the two shares. The other share is an old function, because
`f + f = a ⊕ r` is false: bit 0 of `f + f` is 0. Thus the new function is in the list
`targets = {(a ⊕ r) - w | w ∈ ws}`. The word `filter` has the bit `hashBit t` for each target `t`.
A function whose bit is not in `filter` is not a target. For the other functions, the search
examines the list. -/
def wordLastGateSet (s : UInt64) (ws : List UInt64) : Option (List UInt64) := Id.run do
  let targets := ws.map fun w => addTable s (negTable w)
  let filter := targets.foldl (fun m t => m ||| hashBit t) 0
  let hit (f : UInt64) : Bool :=
    filter &&& hashBit f != 0 && targets.contains f && wordProblem.secure f
  for f in wordProblem.consts do
    if hit f then return some (f :: ws)
  for u in ws do
    let nu := negTable u
    for f in wordProblem.unary u do
      if hit f then return some (f :: ws)
    for v in ws do
      -- The subtraction uses each sequence of the arguments. The other gates are commutative.
      -- For `v = u` the subtraction gives the constant 0 again.
      if hit (addTable v nu) then return some (addTable v nu :: ws)
      if u < v then
        if hit (u ^^^ v) then return some ((u ^^^ v) :: ws)
        if hit (u &&& v) then return some ((u &&& v) :: ws)
        if hit (u ||| v) then return some ((u ||| v) :: ws)
        if hit (addTable u v) then return some (addTable u v :: ws)
  return none

/-- The first set of a level that satisfies the goal after one more gate. -/
def wordLastGate (level : Array (List UInt64)) : Option (List UInt64) :=
  let s := wordTable fun a r => a ^^^ r
  level.findSome? (wordLastGateSet s)

/-- Exchange the two shares in a table: the entry `4 * a + r` goes to `4 * r + a`. This is the
transposition of a 4 × 4 matrix, for the two halves of the table. -/
def swapTable (x : UInt64) : UInt64 :=
  let m₁ : UInt64 := 0x0a0a0a0a
  let m₂ : UInt64 := 0x00cc00cc
  let t : UInt64 := (x ^^^ (x >>> 3)) &&& m₁
  let y : UInt64 := x ^^^ t ^^^ (t <<< 3)
  let u : UInt64 := (y ^^^ (y >>> 6)) &&& m₂
  y ^^^ u ^^^ (u <<< 6)

/-- The set is not larger than its image under the exchange of the two shares.

The inputs, the gates, the security condition, and the goal are symmetric in the two shares. Thus,
if a set `ws` has a solution after some more gates, then the image of `ws` also has a solution.
It is sufficient to examine one representative of each orbit. An orbit has two sets, or it has one set
that is equal to its image. The filter keeps a set that is equal to its image. -/
def isCanonical (ws : List UInt64) : Bool :=
  let image := (ws.map swapTable).foldr insertSorted []
  !(decide (image < ws))

/-- The sets with 4 gates at the word level, one representative for each orbit of the exchange of the
two shares. The filter works at the depth 4 only. -/
def wordFour : Array (List UInt64) := (wordProblem.level 4).filter isCanonical

/-- The wire functions of the first word-level program with 6 gates that the search finds. The search
adds each fifth gate to the sets of `wordFour` and then examines each sixth gate. It does not
apply the filter to the sets with 5 gates. The result is a set of functions. It has no
information about the operations, the arguments, or the sequence of the gates.

The run time is approximately 25 to 45 seconds. Thus the check is in the file `SearchSix.lean`. -/
def wordSix : Option (List UInt64) :=
  wordLastGate (wordProblem.step wordFour)

/-- The tables of the wire functions of the circuit `wordB2ATwo`. The program `wordB2ATwoBody` gives the
gates and the outputs, and the theorem `wordB2ATwo_run` connects the program with these functions.
The theorem `wordB2ATwo_isRandomFree` gives the correctness and the security of the circuit. -/
def sixTables : List UInt64 :=
  Masking.RandomFreeB2A.wordTwoFns.map fun f =>
    wordTable fun a r => (f (BitVec.ofNat 2 a) (BitVec.ofNat 2 r)).toNat

/-! ### Checks of the search functions -/

-- The table operations agree with the operations on words of 2 bits.
#guard (List.range 4).all fun c => (List.range 4).all fun d =>
  let x := wordTable fun a r => (a + c * r) % 4
  let y := wordTable fun a r => (d * a + r * r) % 4
  addTable x y == wordTable (fun a r => ((a + c * r) + (d * a + r * r)) % 4) &&
    negTable x == wordTable (fun a r => (16 - (a + c * r)) % 4) &&
    swapTable x == wordTable (fun a r => (r + c * a) % 4)

-- The function `swapTable` moves each entry of the table correctly.
#guard (List.range 32).all fun i =>
  swapTable (1 <<< i.toUInt64) == wordTable fun a r =>
    if 4 * r + a == i % 16 then (if i < 16 then 1 else 2) else 0

-- Positive control: the search accepts the wires of the proved circuit `wordB2ATwo` with 6 gates.
#guard sixTables.length == 8 && sixTables.all wordProblem.secure && wordProblem.goal sixTables

-- Without the last gate, the wires do not satisfy the goal. The function `wordLastGate` finds the
-- last gate.
#guard !wordProblem.goal (sixTables.take 7)
#guard (wordLastGate #[sixTables.take 7]).isSome

-- Positive control for the last two gates: the function `wordSix` uses the same two steps.
#guard (wordLastGate (wordProblem.step #[(sixTables.take 6).foldr insertSorted []])).isSome

-- The first four gates of the circuit are a set of the level 4.
#guard (wordProblem.level 4).contains ((sixTables.take 6).foldr insertSorted [])

/-! ### Results for the bit level, `k = 2` -/

-- For 0 to 4 gates: the number of sets, and the number of sets that satisfy the goal.
#guard bitProblem.run 4 == [(1, 0), (14, 0), (147, 0), (1380, 0), (12033, 0)]

-- A solution with 5 gates exists. Thus 5 is the smallest number of gates in this search space.
#guard (bitProblem.lastGate (bitProblem.level 4)).isSome

/-! ### Results for the word level, `k = 2` -/

-- For 0 to 4 gates: the number of sets, and the number of sets that satisfy the goal.
#guard wordProblem.run 4 == [(1, 0), (12, 0), (142, 0), (1957, 0), (30857, 0)]

-- No solution with 5 gates exists. This check uses all 30857 sets with 4 gates, without the filter
-- `isCanonical`. The circuit `wordB2ATwo` has 6 gates. Thus 6 is the smallest number of gates in this
-- search space.
#guard (wordLastGate (wordProblem.level 4)).isNone

-- The filter keeps 15473 of the 30857 sets. Exactly 89 sets are equal to their image, and
-- `(30857 + 89) / 2 = 15473`.
#guard wordFour.size == 15473
#guard ((wordProblem.level 4).filter fun ws =>
  (ws.map swapTable).foldr insertSorted [] == ws).size == 89

end MaskingTest.RandomFreeB2A.Search
