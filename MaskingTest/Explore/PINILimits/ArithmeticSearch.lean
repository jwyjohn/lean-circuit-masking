/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Explore.PINILimits.Search

/-!
# Binary XOR, addition and subtraction at width three

The search tests a prescribed number of gates. Every input share and every
gate must occur as an argument or as an output. Every random word must occur
at least twice. Counting these occurrences limits the remaining choices.
At bit zero all three operations are XOR. The mask of an input is its unit
vector. The mask of a gate is the XOR of the two argument masks.
Among eligible gates take the least key, ordered by the larger and then
the smaller input index. New eligible gates use the newest identifier.
The keys thus never decrease after the prescribed prefix. For five gates
and two words we start with a gate on random inputs. There is one extra
reference. Parity forces it to duplicate a gate with no share ancestors.
-/

namespace Masking.PINILimits.ArithmeticSearch

open MaskingTest.A2BSearch MaskingTest.PINISearch

private def binary (n : Nat) : Array Desc := Id.run do
  let mut out := #[]
  for i in [:n] do
    for j in [:i+1] do
      out := out.push ⟨.xor, j, i⟩
      out := out.push ⟨.add, j, i⟩
      if i != j then
        out := out.push ⟨.sub, i, j⟩
        out := out.push ⟨.sub, j, i⟩
  return out

private def consume (live : List Nat) (i j : Nat) : List Nat := (live.erase i).erase j

private def key (d : Desc) := (max d.a d.b, min d.a d.b)

private def visit (p : PCtx) (choices : Array (Array Desc))
    (ws : Array Fn) (cs masks : Array Nat) (gates : Array Desc) (live : List Nat)
    (prev : Nat × Nat) :
    Nat → Option UniformA2B
  | 0 => none
  | depth + 1 => Id.run do
    if live.length > depth + 3 then return none
    let n := ws.size
    if depth == 0 then
      for z in [2:n] do
        let needed := live.erase z
        if needed.length > 2 then continue
        let target := masks[z]! ^^^ 3
        if target == 0 || target == 3 then continue
        let y := partner p ws[z]!
        for d in choices[n]! do
          if d.a != n-1 && d.b != n-1 && z != n-1 then continue
          if masks[d.a]! ^^^ masks[d.b]! != target then continue
          if !(consume needed d.a d.b).isEmpty then continue
          let f := evalDesc p.c ws d
          if f != y then continue
          if let some out := roles n z (locality p f) cs[z]! then
            return some ⟨p.c.m, (gates.push d).toList.map Desc.toUniform, out⟩
      return none
    for d in choices[n]! do
      let curr := key d
      let first := gates.isEmpty && p.c.m == 2 && depth == 4
      if first && curr.2 < 2 then continue
      if curr.1 < prev.1 || (curr.1 == prev.1 && curr.2 < prev.2) then continue
      let low := masks[d.a]! ^^^ masks[d.b]!
      if low == 3 then continue
      let next := consume live d.a d.b
      if next.length > depth + 1 then continue
      let f := evalDesc p.c ws d
      if ws.contains f then continue
      let c := locality p f
      if c == 0 then continue
      if let some ans := visit p choices (ws.push f) (cs.push c) (masks.push low)
          (gates.push d) (n :: next) (if first then (0,0) else curr) depth then return some ans
    return none

/-- Enumerate irredundant continuations of a fixed binary prefix. -/
def find (dir : Dir) (k m size : Nat) (start : Array Desc := #[]) : Option UniformA2B := Id.run do
  let p := PCtx.make dir k m
  let n := p.c.inputs.size
  let choices := (Array.range (n + size)).map binary
  let mut ws := p.c.inputs
  let mut cs := ws.map (locality p)
  let mut masks := (Array.range n).map (fun i => 2 ^ i)
  let mut live := List.range n ++ (List.range m).map (· + 2)
  for d in start do
    let f := evalDesc p.c ws d
    let c := locality p f
    if c == 0 then return none
    live := ws.size :: consume live d.a d.b
    ws := ws.push f
    cs := cs.push c
    masks := masks.push (masks[d.a]! ^^^ masks[d.b]!)
  return visit p choices ws cs masks start live (0,0) (size - start.size)

/-- Validate a hit on the circuit with the indicated random inputs. -/
def search (dir : Dir) (m g : Nat) (start : Array Desc := #[]) : IO Unit := do
  let some sol := find dir 3 m g start | do
    IO.println s!"{repr dir}, {m} words, {g} gates, prefix {repr start}, no match"
    return
  unless libCheck dir 3 sol do
    throw (IO.userError "The circuit checks failed.")
  IO.println (showSolution sol)

#guard ((find .a2b 2 1 4).any (libCheck .a2b 2))
#guard ((find .b2a 2 1 4).any (libCheck .b2a 2))

end Masking.PINILimits.ArithmeticSearch
