/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.A2BCost.Search
import Masking.Tools.FastCheck.Decide

/-!
# An exhaustive search for small two-share 1-PINI conversions

This file is a program for compiled evaluation. It is not a proof. It uses the bit plane engine of
`MaskingTest.Explore.A2BCost.Search` (the functions, the gates, the candidate gates).

## The search space

Parameters: the direction (A2B or B2A), the word size `k`, the number `m` of random words, and a
bound `G` on the number of gates. The circuit inputs are the shares `x₀`, `x₁` and the random words
`ρ₁, …, ρₘ`. The wire identifiers are those of `Masking.UniformA2B`: `0` is `x₀`, `1` is `x₁`,
`2, …, m + 1` are the random words, and gate `j` is `m + 2 + j`. The candidate gates are those of
`MaskingTest.A2BSearch.descs`. The two outputs are two wires.

## The method

A point is `(ρ₁, …, ρₘ, x₁, x₀)`, lowest digit first. The points of one pair `(x₀, x₁)` form a block.
A function of the points is *local for the share `j`* when the multiset of its values in a block
depends only on `xⱼ`. For two shares and the order one, `Masking.IsPINI` says:

* each wire is local for the share 0 or for the share 1 (one probe, no output index);
* the output share `j` is local for the share `j` (no probe, the output index `j`).

At depth `d` the search keeps one representative per set of `d` new local functions.
Equivalent gates can share one representative. For example, zero represents `x XOR x`.
A shortest solution has no gate with the function of an earlier wire, and its
last gate is an output. The first success is at `d + 1` when a set of the level `d` admits a new
gate `f` such that the partner of `f` (`f ⊕ target` for A2B, `target - f` for B2A) is a wire, and
the two wires are local for different shares in one of the two assignments.

The equality of two distributions uses the parities of the nonempty sets of bit positions, as in
`MaskingTest.A2BSearch.secure`.
-/

namespace MaskingTest.PINISearch

open Masking Cslib.Circuits MaskingTest.A2BSearch

/-- The direction of a conversion. -/
inductive Dir where
  /-- Arithmetic to Boolean. -/
  | a2b
  /-- Boolean to arithmetic. -/
  | b2a
  deriving Repr, BEq, Inhabited

/-- The context of a search. -/
structure PCtx where
  /-- The context of the engine. Its `target` is the secret as a function of the two shares. -/
  c : Ctx
  /-- The direction. -/
  dir : Dir
  /-- The lowest block of each group of blocks with the same `x₀`. -/
  firstMask : Nat
  /-- One bit at the start of each block of the lowest group. -/
  within : Nat
  /-- The mask of the lowest group. -/
  superMask : Nat
  /-- One bit at the start of each group. -/
  superOnes : Nat

/-- The context for a direction, the word size `k` and `m` random words. -/
def PCtx.make (dir : Dir) (k m : Nat) : PCtx :=
  let N := 2 ^ (k * (m + 2))
  let B := 2 ^ (k * m)
  let S := B * 2 ^ k
  let full := 2 ^ N - 1
  let swar := (Array.range (k * m)).map fun j =>
    let w := 2 ^ j
    (w, full / (2 ^ (2 * w) - 1) * (2 ^ w - 1))
  let x₀ := digitFn k N (m + 1)
  let x₁ := digitFn k N m
  let c₀ : Ctx :=
    { k := k, m := m, N := N, B := B, full := full, swar := swar, blockMask := 2 ^ B - 1
      blockOnes := full / (2 ^ B - 1), inputs := #[], target := x₀ }
  let inputs := #[x₀, x₁] ++ (Array.range m).map fun i => digitFn k N i
  let target := match dir with
    | .a2b => addF c₀ x₀ x₁
    | .b2a => xorF x₀ x₁
  { c := { c₀ with inputs := inputs, target := target }
    dir := dir
    firstMask := (2 ^ B - 1) * (full / (2 ^ S - 1))
    within := (2 ^ S - 1) / (2 ^ B - 1)
    superMask := 2 ^ S - 1
    superOnes := full / (2 ^ S - 1) }

/-- The number of ones of `x` in each block, at the position of the block. -/
def counts (p : PCtx) (x : Nat) : Nat := Id.run do
  let mut y := x
  for (w, M) in p.c.swar do
    y := (y &&& M) + ((y >>> w) &&& M)
  return y

/-- The class of a function: bit 0 is set when it is local for the share 0, bit 1 is set when it is
local for the share 1. -/
def locality (p : PCtx) (f : Fn) : Nat := Id.run do
  let mut l₀ := true
  let mut l₁ := true
  for T in [1:2 ^ p.c.k] do
    let mut x := 0
    for b in [0:p.c.k] do
      if T.testBit b then x := x ^^^ f.planes[b]!
    let y := counts p x
    if l₀ && y != (y &&& p.firstMask) * p.within then l₀ := false
    if l₁ && y != (y &&& p.superMask) * p.superOnes then l₁ := false
    if !l₀ && !l₁ then return 0
  return (if l₀ then 1 else 0) + (if l₁ then 2 else 0)

/-- The class of a function, computed with one histogram for each block. This is slow; it is used
to check `locality` for small parameters. -/
def localityDirect (p : PCtx) (f : Fn) : Nat :=
  let k := p.c.k
  let hist (x₀ x₁ : Nat) : Array Nat := Id.run do
    let mut h := Array.replicate (2 ^ k) 0
    let start := (x₀ * 2 ^ k + x₁) * p.c.B
    for t in [start:start + p.c.B] do
      h := h.modify (f.valueAt t) (· + 1)
    return h
  let vals := List.range (2 ^ k)
  let l₀ := vals.all fun x₀ => vals.all fun x₁ => hist x₀ x₁ == hist x₀ 0
  let l₁ := vals.all fun x₀ => vals.all fun x₁ => hist x₀ x₁ == hist 0 x₁
  (if l₀ then 1 else 0) + (if l₁ then 2 else 0)

/-- Compare `locality` with `localityDirect` for the circuit inputs and one gate on the inputs and
the secret. -/
def localityAgrees (dir : Dir) (k m : Nat) : Bool :=
  let p := PCtx.make dir k m
  let ws := p.c.inputs ++ #[p.c.target]
  ws.all (fun f => locality p f == localityDirect p f) &&
  (descs k ws.size).all fun d =>
    let f := evalDesc p.c ws d
    locality p f == localityDirect p f

/-- Compare the tables of the inputs and of the secret with pointwise evaluation. -/
def inputsAgree (dir : Dir) (k m : Nat) : Bool :=
  let p := PCtx.make dir k m
  let N := p.c.N
  let x₀ (t : Nat) := digit k t (m + 1)
  let x₁ (t : Nat) := digit k t m
  let tgt (t : Nat) := match dir with
    | .a2b => (x₀ t + x₁ t) % 2 ^ k
    | .b2a => x₀ t ^^^ x₁ t
  p.c.inputs == #[table k N x₀, table k N x₁] ++
      (Array.range m).map (fun i => table k N fun t => digit k t i) &&
    p.c.target == table k N tgt

/-- The partner of a wire: the other output share. -/
def partner (p : PCtx) (f : Fn) : Fn :=
  match p.dir with
  | .a2b => xorF f p.c.target
  | .b2a => subF p.c target f
where target := p.c.target

/-- A state: the gate functions, their classes and their gates, in program order. -/
structure PState where
  /-- The functions of the gates. -/
  fns : Array Fn
  /-- The classes of the functions. -/
  cls : Array Nat
  /-- The gates. -/
  gates : Array Desc
  deriving Inhabited

/-- The outputs `(share 0, share 1)` for two partner wires `i`, `j` with the classes `a`, `b`. -/
def roles (i j a b : Nat) : Option (Nat × Nat) :=
  if a &&& 1 == 1 && b &&& 2 == 2 then some (i, j)
  else if a &&& 2 == 2 && b &&& 1 == 1 then some (j, i)
  else none

/-- The search up to `maxG` gates. It prints one line for each level. It is exhaustive over the
search space. With `parts > 1`, only the parents with index `part` modulo `parts` generate the level
`maxG - 1`; all parts together are exhaustive. -/
def search (p : PCtx) (maxG : Nat) (parts : Nat := 1) (part : Nat := 0) : IO Result := do
  let c := p.c
  let nIn := c.inputs.size
  let inCls := c.inputs.map (locality p)
  for i in [0:nIn] do
    let q := partner p c.inputs[i]!
    if let some j := c.inputs.findIdx? (· == q) then
      if let some out := roles i j inCls[i]! inCls[j]! then
        return { levels := #[1], best := some 0, solution := some ⟨c.m, [], out⟩ }
  let mut level : Array PState := #[⟨#[], #[], #[]⟩]
  let mut sizes : Array Nat := #[1]
  let mut cache : Std.HashMap Fn Nat := {}
  let cacheLimit := 2 ^ 28 / (c.k * c.N / 8 + 100)
  for d in [0:maxG] do
    let t0 ← IO.monoMsNow
    let last := d + 1 == maxG
    let ds := descs c.k (nIn + d)
    let mut next : Array PState := #[]
    let mut seen : Std.HashMap UInt64 (List Nat) := {}
    let mut generated := 0
    let mut idx := 0
    for st in level do
      idx := idx + 1
      if d + 2 == maxG && (idx - 1) % parts != part then continue
      let ws := c.inputs ++ st.fns
      let wcls := inCls ++ st.cls
      let tgts := ws.map (partner p)
      let lows := if last then tgts.map (fun t => t.planes[0]!) else #[]
      for desc in ds do
        if last && !lows.contains (lowPlane c ws desc) then continue
        let f := evalDesc c ws desc
        if ws.contains f then continue
        let hit := tgts.findIdx? (· == f)
        if last && hit.isNone then continue
        let cl ← match cache.get? f with
          | some b => pure b
          | none => do
            let b := locality p f
            if cache.size > cacheLimit then cache := {}
            cache := cache.insert f b
            pure b
        if cl == 0 then continue
        if let some i := hit then
          if let some out := roles ws.size i cl wcls[i]! then
            let gates := (st.gates.push desc).toList.map Desc.toUniform
            return { levels := sizes, best := some (d + 1), solution := some ⟨c.m, gates, out⟩ }
        if last then continue
        let fns := st.fns.push f
        generated := generated + 1
        let h := setHash fns
        let old := seen.getD h []
        if old.any (fun j => sameSet next[j]!.fns fns) then continue
        seen := seen.insert h (next.size :: old)
        next := next.push ⟨fns, st.cls.push cl, st.gates.push desc⟩
    let t1 ← IO.monoMsNow
    if last then
      IO.println s!"  k={c.k} m={c.m}: no match at depth {d + 1} ({t1 - t0} ms)"
    else
      sizes := sizes.push next.size
      IO.println s!"  k={c.k} m={c.m}: no match at depth {d + 1}, \
        level {d + 1} has {next.size} sets of {generated} programs ({t1 - t0} ms)"
    level := next
  return { levels := sizes, best := none, solution := none }

/-- Check a solution with the decision procedures of the library: the builder, correctness, and
1-PINI (`Masking.fastIsPINI`, which is equivalent to `Masking.IsPINI` by `Masking.fastIsPINI_iff`). -/
def libCheck (dir : Dir) (k : Nat) (P : UniformA2B) : Bool :=
  let c := P.circuit k
  MaskedCircuit.buildOk 1 2 2 1 P.randCount (P.body k) &&
  (match dir with
    | .a2b => decide (Implements (c.toGadget (wordInterp k)) (addEncoding 2 (BitVec k))
        (xorEncoding 2 k) (fun s => s))
    | .b2a => decide (Implements (c.toGadget (wordInterp k)) (xorEncoding 2 k)
        (addEncoding 2 (BitVec k)) (fun s => s))) &&
  fastIsPINI c 1

/-- Run a search, print the result, and fail if the first match differs from `expected`. -/
def expect (dir : Dir) (k m maxG : Nat) (expected : Option Nat) (parts : Nat := 1)
    (part : Nat := 0) : IO Unit := do
  let t0 ← IO.monoMsNow
  let res ← search (PCtx.make dir k m) maxG parts part
  let t1 ← IO.monoMsNow
  let what := if parts == 1 then "" else s!" (part {part} of {parts})"
  match res.solution with
  | some P =>
    IO.println s!"{repr dir} k={k} m={m}{what}: first match = {res.best} ({t1 - t0} ms)"
    IO.println s!"  {showSolution P}"
    unless libCheck dir k P do
      throw (IO.userError "the solution does not pass the check of the library")
    IO.println s!"  the solution passes the decision procedures of the library"
  | none =>
    IO.println s!"{repr dir} k={k} m={m}{what}: no match through {maxG} gates ({t1 - t0} ms)"
  unless res.best == expected do
    throw (IO.userError s!"unexpected result {res.best}, expected {expected}")

end MaskingTest.PINISearch
