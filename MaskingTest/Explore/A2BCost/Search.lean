/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.A2BCost.Small

/-!
# An exhaustive search for small first-order A2B circuits

This file is a program for compiled evaluation. It is not a proof.

## The search space

Parameters: the word size `k`, the number `m` of random words, and a bound `G` on the number of
gates.

A candidate circuit has the circuit inputs `A`, `r` (the two arithmetic shares) and
`ρ₁, …, ρₘ` (the random words). The wire identifiers are those of `Masking.UniformA2B`:
`0` is `A`, `1` is `r`, `2, …, m + 1` are the random words, and gate `j` is `m + 2 + j`.
Each gate is one operation of `Masking.wordSignature k` on earlier wires:

* `const c` for each `c < 2 ^ k`;
* `not`, `neg` on one wire;
* `shl s`, `shr s` on one wire for `1 ≤ s ≤ k - 1`;
* `xor`, `and`, `or`, `add` on two different wires, and `sub` on an ordered pair of different
  wires.

The two outputs are two wires (circuit inputs or gates).

The excluded gates do not change the least number of gates (an argument on paper, label D):

* A shift by `0` is the identity, and a shift by `k` or more is the constant `0`.
* A binary gate on one wire two times is `0` (`xor`, `sub`), the wire (`and`, `or`), or the
  shift `shl 1` of the wire (`add`).

## The method

Each wire is a function of the point `(r, ρ₁, …, ρₘ, s)` with `A = s - r mod 2 ^ k`. The search
represents such a function by its value table in bit planes: `k` natural numbers with
`N = 2 ^ (k (m + 2))` bits each. The bit operations on natural numbers are native (GMP) in
compiled evaluation. Point `t` has the digits `r = t mod 2 ^ k`, then the random words, and the
secret `s` is the highest digit. Thus the points of one secret form a block of
`B = 2 ^ (k (m + 1))` consecutive bits.

A wire is *secure* when the multiset of its values on the points with a fixed `s` is the same
for each `s`. This is first-order probing security of the probe on this wire
(`Masking.IsProbingSecure` with one probe and the uniform sharing of `Masking.addEncoding 2`).
The test uses the Walsh characterization: two distributions on `k`-bit words are equal exactly
when for each nonempty set `T` of bit positions, the parity of the bits in `T` has the same
distribution. The number of ones of the parity in each block is computed by the SWAR method on
the natural number.

A first-order secure circuit has only secure wires. The search tries pairs of inputs first,
even when `G = 0`. A shortest positive-length solution has no gate with the same function as
an earlier wire, and its last gate is an output. The exhaustive search keeps the following
sets of secure functions.

* level `d` is the set of all sets `{f₁, …, f_d}` of `d` distinct secure functions, different
  from the circuit inputs, that a program with `d` gates computes;
* If all shorter lengths failed, the first success is at `d + 1` exactly when some set of
  level `d` admits a new secure gate `f` with `f ⊕ s` already among its wires.

Two programs with the same set of gate functions have the same continuations. Thus the search
is exhaustive with the default options. A partition restricts the parents used to generate
level `G - 1`. Exhaustive coverage requires all parts and a zero beam parameter.
-/

namespace MaskingTest.A2BSearch

open Masking Cslib.Circuits

/-- A function from the points to `k`-bit words: `k` bit planes and a hash. -/
structure Fn where
  /-- The bit planes. Bit `t` of plane `b` is bit `b` of the value at point `t`. -/
  planes : Array Nat
  /-- A hash of the planes. -/
  hash : UInt64
  deriving Inhabited

instance : BEq Fn := ⟨fun a b => a.hash == b.hash && a.planes == b.planes⟩

instance : Hashable Fn := ⟨Fn.hash⟩

/-- The function with the given planes. -/
def Fn.mk' (planes : Array Nat) : Fn :=
  ⟨planes, planes.foldl (fun h p => mixHash h (p % 2305843009213693951).toUInt64) 11⟩

/-- The context of a search. -/
structure Ctx where
  /-- The word size. -/
  k : Nat
  /-- The number of random words. -/
  m : Nat
  /-- The number of points. -/
  N : Nat
  /-- The number of points of one secret. -/
  B : Nat
  /-- The plane of all ones. -/
  full : Nat
  /-- The steps of the SWAR count: a shift and a mask. -/
  swar : Array (Nat × Nat)
  /-- The mask of the lowest block. -/
  blockMask : Nat
  /-- One bit at the start of each block. -/
  blockOnes : Nat
  /-- The circuit inputs `A`, `r`, `ρ₁`, …, `ρₘ`. -/
  inputs : Array Fn
  /-- The secret `s`. -/
  target : Fn

/-- Digit `i` of the point `t` in base `2 ^ k`. -/
def digit (k t i : Nat) : Nat := (t / 2 ^ (k * i)) % 2 ^ k

/-- The planes of a function given by its values. -/
def table (k N : Nat) (val : Nat → Nat) : Fn := Id.run do
  let mut planes := Array.replicate k 0
  for t in [0:N] do
    let v := val t
    for b in [0:k] do
      if v.testBit b then
        planes := planes.modify b (· ||| (1 <<< t))
  return Fn.mk' planes

/-- The plane of points `t < N` with bit `j` set, for complete periods.
The formula requires `2 ^ (j + 1)` to divide `N`. -/
def bitPlane (N j : Nat) : Nat :=
  let w := 2 ^ j
  (2 ^ N - 1) / (2 ^ (2 * w) - 1) * (2 ^ w - 1) * 2 ^ w

/-- The function `t ↦ digit k t i` on `N` points. For each `b < k`, the period
`2 ^ (k * i + b + 1)` must divide `N`. The calls in `Ctx.make` satisfy this condition. -/
def digitFn (k N i : Nat) : Fn :=
  Fn.mk' ((Array.range k).map fun b => bitPlane N (k * i + b))

/-! ### The gates on bit planes -/

/-- Bitwise XOR. -/
def xorF (a b : Fn) : Fn := Fn.mk' (a.planes.zipWith (· ^^^ ·) b.planes)

/-- Bitwise AND. -/
def andF (a b : Fn) : Fn := Fn.mk' (a.planes.zipWith (· &&& ·) b.planes)

/-- Bitwise OR. -/
def orF (a b : Fn) : Fn := Fn.mk' (a.planes.zipWith (· ||| ·) b.planes)

/-- Bitwise complement. -/
def notF (c : Ctx) (a : Fn) : Fn := Fn.mk' (a.planes.map (c.full ^^^ ·))

/-- Left shift by `s`: plane `b` gets plane `b - s`. -/
def shlF (c : Ctx) (a : Fn) (s : Nat) : Fn :=
  Fn.mk' ((Array.range c.k).map fun b => if s ≤ b then a.planes[b - s]! else 0)

/-- Logical right shift by `s`: plane `b` gets plane `b + s`. -/
def shrF (c : Ctx) (a : Fn) (s : Nat) : Fn :=
  Fn.mk' ((Array.range c.k).map fun b => if b + s < c.k then a.planes[b + s]! else 0)

/-- The sum `a + b + carry` with a ripple carry over the planes. -/
def addCarry (c : Ctx) (a b : Array Nat) (carry : Nat) : Fn := Id.run do
  let mut out := #[]
  let mut cy := carry
  for i in [0:c.k] do
    let x := a[i]!
    let y := b[i]!
    let h := x ^^^ y
    out := out.push (h ^^^ cy)
    cy := (x &&& y) ||| (cy &&& h)
  return Fn.mk' out

/-- Addition modulo `2 ^ k`. -/
def addF (c : Ctx) (a b : Fn) : Fn := addCarry c a.planes b.planes 0

/-- Subtraction modulo `2 ^ k`: `a + ~b + 1`. -/
def subF (c : Ctx) (a b : Fn) : Fn := addCarry c a.planes (b.planes.map (c.full ^^^ ·)) c.full

/-- The constant `v`. -/
def constF (c : Ctx) (v : Nat) : Fn :=
  Fn.mk' ((Array.range c.k).map fun b => if v.testBit b then c.full else 0)

/-- Arithmetic negation. -/
def negF (c : Ctx) (a : Fn) : Fn := subF c (constF c 0) a

/-! ### The contexts -/

/-- The context for the word size `k` and `m` random words. The share `A` is computed as
`s - r` by `subF`. The function `Ctx.makeByTable` computes it point by point. -/
def Ctx.make (k m : Nat) : Ctx :=
  let N := 2 ^ (k * (m + 2))
  let B := 2 ^ (k * (m + 1))
  let full := 2 ^ N - 1
  let swar := (Array.range (k * (m + 1))).map fun j =>
    let w := 2 ^ j
    (w, full / (2 ^ (2 * w) - 1) * (2 ^ w - 1))
  let s := digitFn k N (m + 1)
  let r := digitFn k N 0
  let c : Ctx :=
    { k := k, m := m, N := N, B := B, full := full, swar := swar, blockMask := 2 ^ B - 1
      blockOnes := full / (2 ^ B - 1), inputs := #[], target := s }
  { c with inputs := #[subF c s r, r] ++ (Array.range m).map fun i => digitFn k N (i + 1) }

/-- The same context as `Ctx.make`, with all tables computed point by point. This is slow; it
is used to check `Ctx.make` for small parameters. -/
def Ctx.makeByTable (k m : Nat) : Ctx :=
  let c := Ctx.make k m
  let N := c.N
  let sOf (t : Nat) := digit k t (m + 1)
  let rOf (t : Nat) := digit k t 0
  let aOf (t : Nat) := (sOf t + 2 ^ k - rOf t) % 2 ^ k
  { c with
    inputs := #[table k N aOf, table k N rOf] ++
      (Array.range m).map fun i => table k N (fun t => digit k t (i + 1))
    target := table k N sOf }

/-- Compare inputs and secret tables with pointwise evaluation.
`Checks` tests `(k,m) = (2,0), (2,1), (2,2), (3,1), (4,0)`. -/
def Ctx.makeAgrees (k m : Nat) : Bool :=
  let c := Ctx.make k m
  let c' := Ctx.makeByTable k m
  c.inputs == c'.inputs && c.target == c'.target

/-! ### Security -/

/-- The number of ones of `x` is the same in each block. -/
def balanced (c : Ctx) (x : Nat) : Bool := Id.run do
  let mut y := x
  for (w, M) in c.swar do
    y := (y &&& M) + ((y >>> w) &&& M)
  return y == (y &&& c.blockMask) * c.blockOnes

/-- The function is first-order secure: its distribution is the same for each secret. -/
def secure (c : Ctx) (f : Fn) : Bool := Id.run do
  -- The single bits first: this test rejects most functions.
  for b in [0:c.k] do
    if !balanced c f.planes[b]! then return false
  for T in [1:2 ^ c.k] do
    if T &&& (T - 1) != 0 then
      let mut x := 0
      for b in [0:c.k] do
        if T.testBit b then x := x ^^^ f.planes[b]!
      if !balanced c x then return false
  return true

/-! ### Gates -/

/-- An operation of a gate. -/
inductive Op where
  /-- A constant. -/
  | const (v : Nat)
  /-- Bitwise complement. -/
  | not
  /-- Arithmetic negation. -/
  | neg
  /-- Left shift. -/
  | shl (s : Nat)
  /-- Logical right shift. -/
  | shr (s : Nat)
  /-- Bitwise XOR. -/
  | xor
  /-- Bitwise AND. -/
  | and
  /-- Bitwise OR. -/
  | or
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  deriving Repr, Inhabited, BEq

/-- A gate: an operation and two argument indices (the second one is unused for one
argument). -/
structure Desc where
  /-- The operation. -/
  op : Op
  /-- The first argument. -/
  a : Nat
  /-- The second argument. -/
  b : Nat
  deriving Repr, Inhabited

/-- The gate as a gate of `Masking.UniformA2B`. -/
def Desc.toUniform (d : Desc) : UniformOp × List WireId :=
  match d.op with
  | .const v => (.const v, [])
  | .not => (.not, [d.a])
  | .neg => (.neg, [d.a])
  | .shl s => (.shl s, [d.a])
  | .shr s => (.shr s, [d.a])
  | .xor => (.xor, [d.a, d.b])
  | .and => (.and, [d.a, d.b])
  | .or => (.or, [d.a, d.b])
  | .add => (.add, [d.a, d.b])
  | .sub => (.sub, [d.a, d.b])

/-- All candidate gates on `n` wires. -/
def descs (k n : Nat) : Array Desc := Id.run do
  let mut out : Array Desc := #[]
  for v in [0:2 ^ k] do
    out := out.push ⟨.const v, 0, 0⟩
  for i in [0:n] do
    out := out.push ⟨.not, i, 0⟩
    out := out.push ⟨.neg, i, 0⟩
    for s in [1:k] do
      out := out.push ⟨.shl s, i, 0⟩
      out := out.push ⟨.shr s, i, 0⟩
    for j in [0:n] do
      if i != j then
        if i < j then
          out := out.push ⟨.xor, i, j⟩
          out := out.push ⟨.and, i, j⟩
          out := out.push ⟨.or, i, j⟩
          out := out.push ⟨.add, i, j⟩
        out := out.push ⟨.sub, i, j⟩
  return out

/-- The function of a gate on the wires `ws`. -/
def evalDesc (c : Ctx) (ws : Array Fn) (d : Desc) : Fn :=
  match d.op with
  | .const v => constF c v
  | .not => notF c ws[d.a]!
  | .neg => negF c ws[d.a]!
  | .shl s => shlF c ws[d.a]! s
  | .shr s => shrF c ws[d.a]! s
  | .xor => xorF ws[d.a]! ws[d.b]!
  | .and => andF ws[d.a]! ws[d.b]!
  | .or => orF ws[d.a]! ws[d.b]!
  | .add => addF c ws[d.a]! ws[d.b]!
  | .sub => subF c ws[d.a]! ws[d.b]!

/-- Plane zero of a candidate gate at positive width. Addition and subtraction
both give the XOR of the low bits. The search checks this plane before evaluating
the full table of a last gate. -/
def lowPlane (c : Ctx) (ws : Array Fn) (d : Desc) : Nat :=
  match d.op with
  | .const v => if v.testBit 0 then c.full else 0
  | .not => c.full ^^^ ws[d.a]!.planes[0]!
  | .neg => ws[d.a]!.planes[0]!
  | .shl s => if s == 0 then ws[d.a]!.planes[0]! else 0
  | .shr s => if s < c.k then ws[d.a]!.planes[s]! else 0
  | .xor | .add | .sub => ws[d.a]!.planes[0]! ^^^ ws[d.b]!.planes[0]!
  | .and => ws[d.a]!.planes[0]! &&& ws[d.b]!.planes[0]!
  | .or => ws[d.a]!.planes[0]! ||| ws[d.b]!.planes[0]!

/-! ### Checks of the evaluator -/

/-- The value of a function at the point `t`. -/
def Fn.valueAt (f : Fn) (t : Nat) : Nat :=
  (List.range f.planes.size).foldl
    (fun acc b => if f.planes[b]!.testBit t then acc + 2 ^ b else acc) 0

/-- The table of a gate, computed point by point with `Masking.wordInterp`. -/
def libTable (c : Ctx) (ws : Array Fn) (d : Desc) : Fn :=
  let (op, args) := d.toUniform
  table c.k c.N fun t =>
    (wordInterp c.k (op.toWordOp c.k)
      (fun j => BitVec.ofNat c.k (ws[args.getD j.val 0]!.valueAt t))).toNat

/-- Compare one gate on the circuit inputs with `Masking.wordInterp`, including plane zero.
`Checks` tests `(k,m) = (1,1), (2,1), (3,1), (4,0)`. -/
def opsAgree (k m : Nat) : Bool :=
  let c := Ctx.make k m
  (descs k c.inputs.size).all fun d =>
    let f := evalDesc c c.inputs d
    f == libTable c c.inputs d && (k == 0 || lowPlane c c.inputs d == f.planes[0]!)

/-- Compare the security test with a histogram for one gate on the inputs and the secret.
`Checks` tests `(k,m) = (1,1), (2,1), (3,1), (4,0)`. -/
def secureAgrees (k m : Nat) : Bool :=
  let c := Ctx.make k m
  let direct (f : Fn) : Bool :=
    let hist (s : Nat) : Array Nat := Id.run do
      let mut h := Array.replicate (2 ^ k) 0
      for t in [s * c.B:(s + 1) * c.B] do
        h := h.modify (f.valueAt t) (· + 1)
      return h
    (List.range (2 ^ k)).all fun s => hist s == hist 0
  let ws := c.inputs ++ #[c.target]
  (descs k ws.size).all fun d =>
    let f := evalDesc c ws d
    secure c f == direct f

/-! ### The search -/

/-- A state: the gate functions and their gates, in program order. -/
structure State where
  /-- The functions of the gates. -/
  fns : Array Fn
  /-- The gates. -/
  gates : Array Desc
  deriving Inhabited

/-- A hash of a set of functions that does not depend on the order. -/
def setHash (fns : Array Fn) : UInt64 :=
  fns.foldl (fun h f => h + mixHash f.hash 0x9e3779b97f4a7c15) 0

/-- The two arrays have the same elements. Both have distinct elements. -/
def sameSet (a b : Array Fn) : Bool :=
  a.size == b.size && a.all (b.contains ·)

/-- The result of a search. -/
structure Result where
  /-- The number of states at the levels `0, 1, …` that were stored. -/
  levels : Array Nat
  /-- The first successful depth in the run. It gives the minimum for an exhaustive search. -/
  best : Option Nat
  /-- One solution at the reported depth. -/
  solution : Option UniformA2B

/-- The options of a search. -/
structure Options where
  /-- For `maxG ≥ 2`, split level `maxG - 2` into `parts` parts by index. -/
  parts : Nat := 1
  /-- Only parents with index `part` modulo `parts` generate level `maxG - 1`.
  With `beam = 0`, all parts together give exhaustive coverage. -/
  part : Nat := 0
  /-- A positive value enables a deterministic hash threshold. Each time the number of
  retained sets exceeds `2 * beam`, halve the threshold and filter the sets. The sample
  size varies. This mode searches for witnesses only. -/
  beam : Nat := 0
  deriving Inhabited

/-- The sample priority of a set of functions (for the heuristic search). -/
def priority (h : UInt64) : UInt64 := mixHash h 0x2545f4914f6cdd1d

/-- The search up to `maxG` gates. It prints one line for each level. Without `beam` and with
the default `parts`, it is exhaustive over the search space. -/
def search (c : Ctx) (maxG : Nat) (opts : Options := {}) : IO Result := do
  let nIn := c.inputs.size
  for i in [0:nIn] do
    let partner := xorF c.inputs[i]! c.target
    if let some j := c.inputs.findIdx? (· == partner) then
      return { levels := #[1], best := some 0, solution := some ⟨c.m, [], (i, j)⟩ }
  let mut level : Array State := #[⟨#[], #[]⟩]
  let mut sizes : Array Nat := #[1]
  let mut cache : Std.HashMap Fn Bool := {}
  -- At most about 256 MB of cached tables.
  let cacheLimit := 2 ^ 28 / (c.k * c.N / 8 + 100)
  for d in [0:maxG] do
    let t0 ← IO.monoMsNow
    let last := d + 1 == maxG
    let ds := descs c.k (nIn + d)
    let mut next : Array State := #[]
    let mut seen : Std.HashMap UInt64 (List Nat) := {}
    let mut generated := 0
    let mut threshold : UInt64 := 0xFFFFFFFFFFFFFFFF
    let mut idx := 0
    for st in level do
      idx := idx + 1
      if d + 2 == maxG && (idx - 1) % opts.parts != opts.part then continue
      let ws := c.inputs ++ st.fns
      let tgts := ws.map (xorF · c.target)
      let lows := if last then tgts.map (fun t => t.planes[0]!) else #[]
      for desc in ds do
        if last && !lows.contains (lowPlane c ws desc) then continue
        let f := evalDesc c ws desc
        if ws.contains f then continue
        -- A solution: `f ⊕ s` is a wire, and `f` is secure.
        match tgts.findIdx? (· == f) with
        | some i =>
          if secure c f then
            let gates := (st.gates.push desc).toList.map Desc.toUniform
            return { levels := sizes, best := some (d + 1),
                     solution := some ⟨c.m, gates, (ws.size, i)⟩ }
        | none => pure ()
        if last then continue
        let sec ← match cache.get? f with
          | some b => pure b
          | none => do
            let b := secure c f
            if cache.size > cacheLimit then cache := {}
            cache := cache.insert f b
            pure b
        if !sec then continue
        let fns := st.fns.push f
        generated := generated + 1
        let h := setHash fns
        if opts.beam != 0 && priority h > threshold then continue
        let old := seen.getD h []
        if old.any (fun j => sameSet next[j]!.fns fns) then continue
        seen := seen.insert h (next.size :: old)
        next := next.push ⟨fns, st.gates.push desc⟩
        -- The heuristic search: halve the sample when it is too large.
        if opts.beam != 0 && next.size > 2 * opts.beam then
          threshold := threshold / 2
          next := next.filter fun s => priority (setHash s.fns) ≤ threshold
          seen := {}
          for j in [0:next.size] do
            let hj := setHash next[j]!.fns
            seen := seen.insert hj (j :: seen.getD hj [])
    let t1 ← IO.monoMsNow
    if last then
      IO.println s!"  k={c.k} m={c.m}: no match at depth {d + 1} ({t1 - t0} ms)"
    else
      sizes := sizes.push next.size
      IO.println s!"  k={c.k} m={c.m}: no match at depth {d + 1}, \
        level {d + 1} has {next.size} sets of {generated} programs ({t1 - t0} ms)"
    level := next
  return { levels := sizes, best := none, solution := none }

/-- The text of a solution. -/
def showSolution (P : UniformA2B) : String :=
  s!"randCount := {P.randCount}, gates := {repr P.gates}, out := {P.out}"

/-- Check the builder, correctness and the single-wire condition for probing security.
A negative result can come from any one of the three checks. -/
def libCheck (k : Nat) (P : UniformA2B) : Bool :=
  let c := P.circuit k
  MaskedCircuit.buildOk 1 2 2 1 P.randCount (P.body k) &&
  decide (Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k)) (xorEncoding 2 k)
    (fun s => s)) &&
  decide (∀ (w : Option (Wire c.inputCount c.size)) (s s' : Fin 1 → BitVec k),
    SameDist (fun p : ((i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (s i)) ×
        (Fin c.randCount → BitVec k) =>
        (c.toGadget (wordInterp k)).wire w (fun i => (p.1 i).1) p.2)
      (fun p : ((i : Fin 1) → (addEncoding 2 (BitVec k)).Sharing (s' i)) ×
        (Fin c.randCount → BitVec k) =>
        (c.toGadget (wordInterp k)).wire w (fun i => (p.1 i).1) p.2))

/-- Run a search, print the result, and fail if the first match in this run differs
from `expected`. A single partition only checks its assigned parents. -/
def expect (k m maxG : Nat) (expected : Option Nat) (parts : Nat := 1) (part : Nat := 0) :
    IO Unit := do
  let t0 ← IO.monoMsNow
  let res ← search (Ctx.make k m) maxG { parts, part }
  let t1 ← IO.monoMsNow
  let what := if parts == 1 then "" else s!" (part {part} of {parts})"
  match res.solution with
  | some P =>
    IO.println s!"k={k} m={m}{what}: first match = {res.best} ({t1 - t0} ms)"
    IO.println s!"  {showSolution P}"
    -- The solution must pass the decision procedures of the library.
    unless libCheck k P do
      throw (IO.userError "the solution does not pass the check of the library")
    IO.println s!"  the solution passes the decision procedures of the library"
  | none =>
    IO.println s!"k={k} m={m}{what}: no match through {maxG} gates ({t1 - t0} ms)"
  unless res.best == expected do
    throw (IO.userError s!"unexpected result {res.best}, expected {expected}")

/-- The heuristic search: print a solution if one is found. -/
def heuristic (k m maxG beam : Nat) : IO (Option UniformA2B) := do
  let t0 ← IO.monoMsNow
  let res ← search (Ctx.make k m) maxG { beam }
  let t1 ← IO.monoMsNow
  match res.solution with
  | some P =>
    IO.println s!"k={k} m={m} beam={beam}: a solution with {res.best} gates ({t1 - t0} ms)"
    IO.println s!"  {showSolution P}"
  | none =>
    IO.println s!"k={k} m={m} beam={beam}: no solution found up to {maxG} gates ({t1 - t0} ms)"
  return res.solution

end MaskingTest.A2BSearch
