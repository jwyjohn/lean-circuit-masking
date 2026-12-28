/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Std.Data.HashSet
import Masking.Explore.RandomFreeB2A.Bit
import Masking.Explore.RandomFreeB2A.Word

/-!
# Exhaustive search for small conversions without randomness, `k = 3`

This file examines the number of gates for words of 3 bits. The results are evaluations. They are not
proofs. The file `MaskingTest.Explore.RandomFreeB2A.Search` has the search for `k = 2` and explains
the method: a state is the set of the functions of the wires, and one level adds one gate to each set.
The search keeps a wire only if its distribution is the same for each secret.

## The word level

* **Inputs:** the shares `a` and `r`. There is no random input.
* **Gates:** all gates of `wordSignature 3`: the 8 constants, `not`, `neg`, `shl 1`, `shl 2`, `shr 1`,
  `shr 2`, `xor`, `and`, `or`, `add`, `sub`. A shift by 0 is the identity, and a shift by 3 or more is
  the constant 0.
* **Outputs:** two wires `A` and `B` with `A + B = a ⊕ r` modulo 8. Each wire can be an output. The
  search does not fix `B = r`.
* **Bound:** 6 gates. The checks in this file examine 0 to 5 gates. The slow check for 6 gates is in the
  file `MaskingTest.Explore.RandomFreeB2A.SearchThreeSix`.
* **Result:** there is no solution with 6 or fewer gates. The circuit `wordB2A 3` has 20 gates. The
  search gives no information about 7 to 19 gates.

## The bit level

The search for all bits from the input bits is not feasible in this form, because the circuit
`bitB2A 3` has 11 gates. The search here answers a smaller question: how many gates does the third bit
need after the circuit for two bits?

* **Start:** the 6 input bits and the 5 gates of `bitB2A 2`.
* **Gates:** all gates of `boolSignature`: NOT, XOR, AND, and the two constants.
* **Outputs:** the output bits at the positions 0 and 1 are the output bits of `bitB2A 2`. The two
  output bits at the position 2 are free.
* **Bound:** 5 more gates. The checks in this file examine 0 to 4 more gates. The slow check for 5
  gates is in the file `MaskingTest.Explore.RandomFreeB2A.SearchThreeBits`.
* **Result:** there is no solution with 5 or fewer more gates. The circuit `bitB2A 3` uses 6 more gates.
  Thus 6 is the smallest number for this start.

This result is not a bound for all circuits for three bits. A circuit with a different start can have
fewer gates.
-/

namespace MaskingTest.RandomFreeB2A.SearchThree

/-! ### Tables with 64 entries -/

/-- The table of a predicate. The entry `8 * s + a` is the value for the shares `a` and `a ⊕ s`. Thus
the byte `s` of the table has the values for the secret `s`. -/
def table (f : Nat → Nat → Bool) : UInt64 :=
  (List.range 64).foldl (fun t i =>
    if f (i % 8) ((i % 8) ^^^ (i / 8)) then t ||| (1 <<< i.toUInt64) else t) 0

/-- Each byte has the same number of ones. Thus the distribution is the same for each secret. -/
def balanced (x : UInt64) : Bool :=
  let m₁ : UInt64 := 0x5555555555555555
  let m₂ : UInt64 := 0x3333333333333333
  let m₃ : UInt64 := 0x0f0f0f0f0f0f0f0f
  let low : UInt64 := 0xff
  let x₁ : UInt64 := x - ((x >>> 1) &&& m₁)
  let x₂ : UInt64 := (x₁ &&& m₂) + ((x₁ >>> 2) &&& m₂)
  let x₃ : UInt64 := (x₂ + (x₂ >>> 4)) &&& m₃
  x₃ == (x₃ &&& low) * 0x0101010101010101

/-- Exchange the two shares in a table: in the byte `s`, the entry `a` goes to `a ⊕ s`. -/
def swapPlane (x : UInt64) : UInt64 :=
  let m₁ : UInt64 := 0x5500550055005500
  let m₂ : UInt64 := 0x3333000033330000
  let m₃ : UInt64 := 0x0f0f0f0f00000000
  let t₁ : UInt64 := (x ^^^ (x >>> 1)) &&& m₁
  let y : UInt64 := x ^^^ t₁ ^^^ (t₁ <<< 1)
  let t₂ : UInt64 := (y ^^^ (y >>> 2)) &&& m₂
  let z : UInt64 := y ^^^ t₂ ^^^ (t₂ <<< 2)
  let t₃ : UInt64 := (z ^^^ (z >>> 4)) &&& m₃
  z ^^^ t₃ ^^^ (t₃ <<< 4)

/-- A function of the two shares with values of 3 bits: one table for each bit. -/
structure Fn where
  /-- Bit 0. -/
  p : UInt64
  /-- Bit 1. -/
  q : UInt64
  /-- Bit 2. -/
  r : UInt64
  deriving BEq, Hashable, Inhabited

namespace Fn

/-- The tables of a function. -/
def ofFun (f : Nat → Nat → Nat) : Fn :=
  ⟨table fun a r => (f a r).testBit 0, table fun a r => (f a r).testBit 1,
    table fun a r => (f a r).testBit 2⟩

/-- A linear order for the canonical form of a set. -/
def lt (x y : Fn) : Bool :=
  x.p < y.p || (x.p == y.p && (x.q < y.q || (x.q == y.q && x.r < y.r)))

/-- The bitwise XOR. -/
def xor (x y : Fn) : Fn := ⟨x.p ^^^ y.p, x.q ^^^ y.q, x.r ^^^ y.r⟩
/-- The bitwise AND. -/
def and (x y : Fn) : Fn := ⟨x.p &&& y.p, x.q &&& y.q, x.r &&& y.r⟩
/-- The bitwise OR. -/
def or (x y : Fn) : Fn := ⟨x.p ||| y.p, x.q ||| y.q, x.r ||| y.r⟩
/-- The bitwise complement. -/
def not (x : Fn) : Fn := ⟨~~~x.p, ~~~x.q, ~~~x.r⟩

/-- The addition modulo 8. -/
def add (x y : Fn) : Fn :=
  let c := x.p &&& y.p
  let h := x.q ^^^ y.q
  ⟨x.p ^^^ y.p, h ^^^ c, x.r ^^^ y.r ^^^ ((x.q &&& y.q) ||| (h &&& c))⟩

/-- The subtraction modulo 8. -/
def sub (x y : Fn) : Fn :=
  let b := ~~~x.p &&& y.p
  let h := x.q ^^^ y.q
  ⟨x.p ^^^ y.p, h ^^^ b, x.r ^^^ y.r ^^^ ((~~~x.q &&& y.q) ||| (~~~h &&& b))⟩

/-- The negation modulo 8. -/
def neg (x : Fn) : Fn := ⟨x.p, x.q ^^^ x.p, x.r ^^^ (x.q ||| x.p)⟩

/-- Exchange the two shares. -/
def swap (x : Fn) : Fn := ⟨swapPlane x.p, swapPlane x.q, swapPlane x.r⟩

/-- The distribution of the word is the same for each secret. The seven numbers of ones give the
number of times that each value occurs. -/
def secure (x : Fn) : Bool :=
  balanced x.p && balanced x.q && balanced x.r && balanced (x.p &&& x.q) &&
    balanced (x.p &&& x.r) && balanced (x.q &&& x.r) && balanced (x.p &&& x.q &&& x.r)

/-- The gates with one argument: `not`, `neg`, and the shifts by 1 and by 2. -/
def unary (x : Fn) : List Fn :=
  [x.not, x.neg, ⟨0, x.p, x.q⟩, ⟨0, 0, x.p⟩, ⟨x.q, x.r, 0⟩, ⟨x.r, 0, 0⟩]

/-- The gates with two arguments. -/
def binary (x y : Fn) : List Fn :=
  [x.xor y, x.and y, x.or y, x.add y, x.sub y, y.sub x]

end Fn

/-- The 8 constants. -/
def consts : List Fn := (List.range 8).map fun c => .ofFun fun _ _ => c

/-- The secret. -/
def secret : Fn := .ofFun fun a r => a ^^^ r

/-- Insert a function into a sorted list without repetition. -/
def insertSorted (x : Fn) : List Fn → List Fn
  | [] => [x]
  | y :: ys => if x.lt y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

/-- The new secure functions that one gate gives. -/
def next (ws : List Fn) : Std.HashSet Fn :=
  let add (out : Std.HashSet Fn) (f : Fn) : Std.HashSet Fn :=
    if out.contains f then out else if f.secure && !ws.contains f then out.insert f else out
  ws.foldl (fun out u =>
    ws.foldl (fun out v => if u.lt v then (u.binary v).foldl add out else out)
      (u.unary.foldl add out)) (consts.foldl add {})

/-- The set has two functions with the sum `a ⊕ r`. -/
def goal (ws : List Fn) : Bool := ws.any fun x => ws.contains (secret.sub x)

/-- One level of the search: add one gate to each set. -/
def step (level : Array (List Fn)) : Array (List Fn) := Id.run do
  let mut seen : Std.HashSet (List Fn) := {}
  let mut out := #[]
  for ws in level do
    for f in next ws do
      let ws' := insertSorted f ws
      unless seen.contains ws' do
        seen := seen.insert ws'
        out := out.push ws'
  return out

/-- The two input shares. -/
def inputs : List Fn := insertSorted (.ofFun fun a _ => a) [.ofFun fun _ r => r]

/-- The sets with `depth` gates. -/
def level (depth : Nat) : Array (List Fn) :=
  (List.range depth).foldl (fun l _ => step l) #[inputs]

/-- The set is not larger than its image under the exchange of the two shares. The inputs, the gates,
the security condition, and the goal are symmetric in the two shares. Thus it is sufficient to
examine one set of each pair. A set that is equal to its image is also examined. -/
def isCanonical (ws : List Fn) : Bool :=
  let rec le : List Fn → List Fn → Bool
    | x :: xs, y :: ys => x.lt y || (x == y && le xs ys)
    | _, _ => true
  le ws ((ws.map Fn.swap).foldr insertSorted [])

/-- One bit of a 64-bit word that depends on `x`. -/
def hashBit (x : UInt64) : UInt64 := (1 : UInt64) <<< ((x * 0x9e3779b97f4a7c15) >>> 58)

/-- One or two more gates, for a set `ws` that does not satisfy the goal. The result is the number of
the secure functions `n` that the first of the two gates gives, and `n :: ws` for the first `n` that
gives a solution with one more gate or with no more gate.

Let `n` be the function of the first gate, and let `f` be the function of the second gate. There
are three cases for a solution:

* `n` and an old function are the two shares;
* the second gate does not use `n`. Then `f` is one of the functions of `next ws`, and `n` and `f`
  are the two shares;
* the second gate uses `n`. Then `f` and a function of `ws` or `n` are the two shares.

The function `f` must be secure. Thus the list `targets` has only the secure functions `(a ⊕ r) - w`
for `w` in `ws` and for `w = n`. The word `filter` has one bit for bit 0 of each target. The search
compares the complete function only if this bit is present. XOR, addition, and subtraction have the
same bit 0. -/
def lastTwo (ws : List Fn) : Nat × Option (List Fn) :=
  let ns := next ws
  let targets₀ := (ws.map secret.sub).filter Fn.secure
  let filter₀ := targets₀.foldl (fun m t => m ||| hashBit t.p) 0
  let found (n : Fn) : Bool :=
    let t := secret.sub n
    let new := t.secure
    let targets := if new then t :: targets₀ else targets₀
    let filter := if new then filter₀ ||| hashBit t.p else filter₀
    let maybe (p : UInt64) : Bool := filter &&& hashBit p != 0
    targets₀.contains n || (new && ns.contains t) ||
      n.unary.any (fun f => maybe f.p && targets.contains f) || ws.any fun u =>
        (maybe (n.p ^^^ u.p) && (targets.contains (n.xor u) || targets.contains (n.add u) ||
          targets.contains (n.sub u) || targets.contains (u.sub n))) ||
        (maybe (n.p &&& u.p) && targets.contains (n.and u)) ||
        (maybe (n.p ||| u.p) && targets.contains (n.or u))
  (ns.size, (ns.toList.find? found).map (· :: ws))

/-- `lastTwo` for each set of a level: the total number of pairs of a set and a next function, and the
solutions. -/
def allLastTwo (l : Array (List Fn)) : Nat × List (List Fn) :=
  l.foldl (fun out ws =>
    let x := lastTwo ws
    (out.1 + x.1, x.2.toList ++ out.2)) (0, [])

/-! ### The bit level: one more bit after the circuit for two bits -/

namespace Bits

/-- Bit `i` of the share `a`. -/
def a (i : Nat) : UInt64 := table fun a _ => a.testBit i
/-- Bit `i` of the share `r`. -/
def r (i : Nat) : UInt64 := table fun _ r => r.testBit i

/-- The wires of the 5 gates of `bitB2A 2`, in the sequence of the program. The last wire is bit 1 of
the arithmetic share `A`. -/
def prefixGates : List UInt64 :=
  let u := a 1 ^^^ r 0
  let n := ~~~(a 0)
  let p := a 0 &&& u
  let q := n &&& a 1
  [u, n, p, q, p ^^^ q]

/-- The 6 input bits and the wires of the 5 gates. -/
def start : List UInt64 := [a 0, r 0, a 1, r 1, a 2, r 2] ++ prefixGates

/-- The necessary XOR of the two output bits at the position 2: bit 2 of `(a ⊕ r)`, and the carry of the
addition of the two low output words. The low output words have the bits `a_0`, `A_1` and `r_0`, `r_1`. -/
def target : UInt64 :=
  let c₁ := a 0 &&& r 0
  let a₁ := prefixGates.getD 4 0
  a 2 ^^^ r 2 ^^^ ((a₁ &&& r 1) ||| (c₁ &&& (a₁ ^^^ r 1)))

/-- The set has two functions with the XOR `target`. -/
def goal (ws : List UInt64) : Bool := ws.any fun x => ws.contains (target ^^^ x)

/-- Insert a function into a sorted list without repetition. -/
def insertSorted (x : UInt64) : List UInt64 → List UInt64
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

/-- The new secure functions that one gate gives. The gates are all gates of `boolSignature`. -/
def next (ws : List UInt64) : Std.HashSet UInt64 :=
  let add (out : Std.HashSet UInt64) (f : UInt64) : Std.HashSet UInt64 :=
    if balanced f && !ws.contains f then out.insert f else out
  ws.foldl (fun out u =>
    ws.foldl (fun out v => if u < v then add (add out (u ^^^ v)) (u &&& v) else out)
      (add out (~~~u))) (add (add {} 0) (~~~0))

/-- One level of the search: add one gate to each set. -/
def step (level : Array (List UInt64)) : Array (List UInt64) := Id.run do
  let mut seen : Std.HashSet (List UInt64) := {}
  let mut out := #[]
  for ws in level do
    for f in next ws do
      let ws' := insertSorted f ws
      unless seen.contains ws' do
        seen := seen.insert ws'
        out := out.push ws'
  return out

/-- The sets with `depth` gates after the start. -/
def level (depth : Nat) : Array (List UInt64) :=
  (List.range depth).foldl (fun l _ => step l) #[start.foldr insertSorted []]

/-- One or two more gates, for a set `ws` that does not satisfy the goal. The function has the same
cases as the function `lastTwo` for words. -/
def lastTwo (ws : List UInt64) : Nat × Option (List UInt64) :=
  let ns := next ws
  let targets₀ := (ws.map (target ^^^ ·)).filter balanced
  let found (n : UInt64) : Bool :=
    let t := target ^^^ n
    let new := balanced t
    let targets := if new then t :: targets₀ else targets₀
    targets₀.contains n || (new && ns.contains t) || targets.contains (~~~n) ||
      ws.any fun u => targets.contains (n ^^^ u) || targets.contains (n &&& u)
  (ns.size, (ns.toList.find? found).map (· :: ws))

/-- `lastTwo` for each set of a level: the total number of pairs of a set and a next function, and the
solutions. -/
def allLastTwo (l : Array (List UInt64)) : Nat × List (List UInt64) :=
  l.foldl (fun out ws =>
    let x := lastTwo ws
    (out.1 + x.1, x.2.toList ++ out.2)) (0, [])

/-- The tables of the wires of the circuit `bitB2A 3`, in the sequence of the identifiers. -/
def wires : List UInt64 :=
  let c := Masking.RandomFreeB2A.bitB2A 3
  (List.range (c.inputCount + c.size)).map fun id => table fun a r =>
    (c.toGadget Masking.boolInterp).wire (Masking.resolve c.inputCount c.size id)
      (fun i => ![a.testBit i, r.testBit i]) Fin.elim0

end Bits

/-- The tables of the wires of the circuit `wordB2A 3`, in the sequence of the identifiers. -/
def wordWires : List Fn :=
  let c := Masking.RandomFreeB2A.wordB2A 3
  (List.range (c.inputCount + c.size)).map fun id => .ofFun fun a r =>
    ((c.toGadget (Masking.wordInterp 3)).wire (Masking.resolve c.inputCount c.size id)
      (fun _ => ![BitVec.ofNat 3 a, BitVec.ofNat 3 r]) Fin.elim0).toNat

/-- The sublists with `n` elements. -/
def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, x :: xs => (choose n xs).map (x :: ·) ++ choose (n + 1) xs

/-! ### Checks of the search functions -/

/-- Functions for the checks of the operations. -/
def samples : List (Nat → Nat → Nat) :=
  (List.range 8).flatMap fun c => (List.range 8).map fun d => fun a r => (c * a + d * a * r + r) % 8

-- The operations on tables agree with the operations on words of 3 bits.
#guard samples.all fun f =>
  let x := Fn.ofFun f
  x.not == .ofFun (fun a r => 7 - f a r) && x.neg == .ofFun (fun a r => (8 - f a r) % 8) &&
    x.unary.drop 2 == [.ofFun fun a r => (f a r * 2) % 8, .ofFun fun a r => (f a r * 4) % 8,
      .ofFun fun a r => f a r / 2, .ofFun fun a r => f a r / 4] &&
    x.swap == .ofFun (fun a r => f r a)
#guard samples.all fun f => (samples.take 16).all fun g =>
  (Fn.ofFun f).binary (.ofFun g) == [.ofFun fun a r => f a r ^^^ g a r,
    .ofFun fun a r => f a r &&& g a r, .ofFun fun a r => f a r ||| g a r,
    .ofFun fun a r => (f a r + g a r) % 8, .ofFun fun a r => (8 + f a r - g a r) % 8,
    .ofFun fun a r => (8 + g a r - f a r) % 8]

-- The function `swapPlane` moves each entry of the table correctly.
#guard (List.range 8).all fun a₀ => (List.range 8).all fun r₀ =>
  swapPlane (table fun a r => a == a₀ && r == r₀) == table fun a r => a == r₀ && r == a₀

/-- The number of times that each value occurs is the same for each secret. This is the definition of
the security of one wire. The functions `Fn.secure` and `balanced` are fast versions. -/
def sameCounts (f : Nat → Nat → Nat) : Bool :=
  let counts (s : Nat) := (List.range 8).map ((List.range 8).map fun a => f a (a ^^^ s)).count
  (List.range 8).all fun s => counts s == counts 0

-- The fast security conditions agree with the definition. The samples have the two results.
#guard samples.all fun f => (Fn.ofFun f).secure == sameCounts f
#guard samples.all fun f => (List.range 3).all fun i =>
  balanced (table fun a r => (f a r).testBit i) == sameCounts fun a r => (f a r).testBit i |>.toNat
#guard samples.any sameCounts && !samples.all sameCounts

-- Positive control: the search accepts the wires of the proved circuit `wordB2A 3`. The outputs are
-- the wires 21 and 1. Without the last two gates, the wires do not satisfy the goal, and the function
-- `lastTwo` finds two gates.
#guard wordWires.length == 22 && wordWires.all Fn.secure && goal wordWires
#guard secret.sub (wordWires.getD 21 default) == wordWires.getD 1 default
#guard !goal (wordWires.take 20) && (lastTwo ((wordWires.take 20).foldr insertSorted [])).2.isSome

-- The function `lastTwo` agrees with two complete levels. The check uses the share `r` (the wire 1) and
-- the wires 12 to 21 of `wordB2A 3`, and each set of three of these wires that does not satisfy the
-- goal. For some of these sets a solution exists, and for others not.
#guard
  let ws := wordWires.getD 1 default :: wordWires.drop 12
  let sets := ((choose 3 ws).map (·.foldr insertSorted [])).filter (!goal ·)
  let results := sets.map fun ws => (lastTwo ws).2.isSome
  results == (sets.map fun ws => (step #[ws]).any goal || (step (step #[ws])).any goal) &&
    results.contains true && results.contains false

-- The start of the search at the bit level has the first 11 wires of `bitB2A 3`. The wires 16 and 5 are
-- the two output bits at the position 2.
#guard Bits.wires.length == 17 && Bits.wires.take 11 == Bits.start
#guard Bits.wires.getD 16 0 ^^^ Bits.wires.getD 5 0 == Bits.target

-- Positive control at the bit level: the 6 gates of `bitB2A 3` after the start are a solution. Without
-- the last two gates, the function `lastTwo` finds two gates.
#guard Bits.wires.all balanced && Bits.goal Bits.wires && !Bits.goal (Bits.wires.take 16)
#guard (Bits.lastTwo ((Bits.wires.take 15).foldr Bits.insertSorted [])).2.isSome

-- The function `Bits.lastTwo` agrees with two complete levels, for each set of four wires of `bitB2A 3`
-- that does not satisfy the goal.
#guard
  let sets := ((choose 4 Bits.wires).map (·.foldr Bits.insertSorted [])).filter (!Bits.goal ·)
  let results := sets.map fun ws => (Bits.lastTwo ws).2.isSome
  results == (sets.map fun ws =>
      (Bits.step #[ws]).any Bits.goal || (Bits.step (Bits.step #[ws])).any Bits.goal) &&
    results.contains true && results.contains false

/-! ### Results for the word level, `k = 3` -/

-- For 0 to 3 gates: the number of sets, and the number of sets that satisfy the goal.
#guard (List.range 4).map (fun d => let l := level d; (l.size, (l.filter goal).size)) ==
  [(1, 0), (20, 0), (378, 0), (8059, 0)]

-- No solution with 4 or 5 gates exists. The check uses one set for each orbit of the exchange of the
-- two shares. It examines 214829 pairs of a set with 3 gates and a function of the fourth gate.
#guard
  let l := (level 3).filter isCanonical
  l.size == 4099 && allLastTwo l == (214829, [])

/-! ### Results for the bit level, the third bit after `bitB2A 2` -/

-- For 0 to 2 more gates: the number of sets, and the number of sets that satisfy the goal.
#guard (List.range 3).map (fun d => let l := Bits.level d; (l.size, (l.filter Bits.goal).size)) ==
  [(1, 0), (72, 0), (3313, 0)]

-- No solution with 3 or 4 more gates exists. The check examines 305847 pairs of a set with 2 more gates
-- and a function of the third gate.
#guard Bits.allLastTwo (Bits.level 2) == (305847, [])

end MaskingTest.RandomFreeB2A.SearchThree
