/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util
import Masking.Gadgets.ModQ.Mult
import Masking.Gadgets.ModQ.B2AProgram

/-!
# A faster checker for NI and SNI over `ZMod q`

The decision procedure of the library enumerates all sets of wires. This is too slow for three
shares. The checker in this file evaluates the program once for each input and each random vector,
and it examines the probe sets up to a given size only.

The checker is a program, not a proof. It is independent of the security proofs: it reads the
gates of the circuit, and it counts the values.

## Premises

The checker writes the input shares and the random values in the standard layout, and it does not
read the field `src` of the circuit during the enumeration. Thus it has these premises:

* the circuit has the standard layout, and each output share is a wire;
* `1 ≤ dom ≤ q`, where `dom` is the number of values of an input share. With `dom = 0` there is no
  input, and each check passes without content.
* `q ≥ 2` for the checks with bits (`dom = 2`), because the two bits must have different values.

The function `premises` examines them. The functions `holds`, `fails`, `correctB2A` and
`correctB2ASampled` give `false` when a premise is not true.
-/

namespace MaskingTest.ModQ

open Masking Cslib.Circuits

/-- The gates of a program: the operation and the identifiers of its arguments. -/
def gates {q n g : ℕ} (p : Program (modSignature q) n g) : Array (ModOp q × List ℕ) :=
  p.foldl (fun acc line => acc.push (line.op, (List.ofFn line.wires).map Wire.toId)) #[]

/-- Apply an operation to numbers below `q`. -/
def apply {q : ℕ} : ModOp q → List ℕ → ℕ
  | .const c, _ => (c.cast : ZMod q).val
  | .neg, [a] => (q - a) % q
  | .add, [a, b] => (a + b) % q
  | .sub, [a, b] => (a + (q - b)) % q
  | .mul, [a, b] => (a * b) % q
  | _, _ => 0

/-- The digits of `v` in the base `q`. -/
def digits (q : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, v => v % q :: digits q m (v / q)

/-- The values of all wires for one input vector. -/
def run {q : ℕ} (gs : Array (ModOp q × List ℕ)) (inputs : List ℕ) : Array ℕ :=
  gs.foldl (fun vals (op, args) => vals.push (apply op (args.map (vals[·]!)))) inputs.toArray

/-- The subsets of a list with at most `t` elements. -/
def subsets {α : Type} : List α → ℕ → List (List α)
  | [], _ => [[]]
  | _ :: _, 0 => [[]]
  | a :: l, t + 1 => (subsets l t).map (a :: ·) ++ subsets l (t + 1)

/-- The premises of the checks: the standard layout, a wire for each output share, and
`1 ≤ dom ≤ q`. -/
def premises {q m nI nO : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) nI nO)
    (dom : ℕ) : Bool :=
  1 ≤ dom && dom ≤ q && c.inputCount == m * nI + c.randCount &&
    ((List.finRange c.inputCount).all fun a =>
      match c.src a with
      | .inl p => a.val == shareId nI p.1 p.2
      | .inr u => a.val == randId m nI u) &&
    (List.finRange nO).all fun j => (c.out 0 j).isSome

/-- The result of a check: the number of probe sets, and the probe sets that no permitted set of
input shares simulates. -/
structure Report where
  sets : ℕ
  bad : List (List ℕ × List ℕ)
  deriving Repr

/-- Check a circuit with `m` input sharings and the standard layout.
For `strong = true` the notion is SNI, and for `strong = false` the notion is NI.
The input shares have the values `0, …, dom - 1`.
This function does not examine the premises. Use `holds` or `fails`. -/
def check {q m nI nO : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) nI nO)
    (strong : Bool) (t : ℕ) (dom : ℕ := q) : Report := Id.run do
  let gs := gates c.program
  let nx := m * nI
  let nw := c.inputCount + c.size
  let outs := (List.ofFn fun j : Fin nO => c.out 0 j).filterMap fun w => w.map Wire.toId
  -- The values of all wires, for each input and each random vector.
  let table : Array (Array (Array ℕ)) := (Array.range (dom ^ nx)).map fun a =>
    (Array.range (q ^ c.randCount)).map fun b =>
      run gs (digits dom nx a ++ digits q c.randCount b)
  let shares := subsets (List.range nI) t
  let inner := (List.range nw).filter fun w => !strong || !outs.contains w
  let mut sets := 0
  let mut bad := []
  for P in subsets inner t do
    for O in (if strong then subsets outs (t - P.length) else [[]]) do
      sets := sets + 1
      let Q := P ++ O
      -- The histogram of the probed values, for each input.
      let hist := table.map fun rows => rows.foldl (fun h vals =>
        let key := Q.foldl (fun k w => k * q + vals[w]!) 0
        h.modify key (· + 1)) (Array.replicate (q ^ Q.length) 0)
      -- For each input sharing, one set of at most `|P|` shares.
      let options := shares.filter (·.length ≤ P.length)
      let rec choose : ℕ → List (List (List ℕ))
        | 0 => [[]]
        | u + 1 => (choose u).flatMap fun S => options.map fun s => s :: S
      let ok := (choose m).any fun S =>
        let idx := (S.zipIdx).flatMap fun (s, u) => s.map (nI * u + ·)
        -- Compare each input with the input that has zeros outside of `S`.
        (List.range (dom ^ nx)).all fun a =>
          let ds := digits dom nx a
          let a' := (ds.zipIdx).foldr (fun (v, i) acc =>
            acc * dom + if idx.contains i then v else 0) 0
          hist[a]! == hist[a']!
      if !ok then bad := (P, O) :: bad
  return ⟨sets, bad⟩

/-- The sum modulo `q` of the output shares for one input vector. -/
def outSum {q m nI nO : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) nI nO)
    (inputs : List ℕ) : ℕ :=
  let vals := run (gates c.program) inputs
  let outs := (List.ofFn fun j : Fin nO => c.out 0 j).filterMap fun w => w.map Wire.toId
  (outs.map (vals[·]!)).sum % q

/-- Correctness on all Boolean input tuples and all residue masks: each input share is a bit, and
each random value is an element of `ZMod q`. The check does not examine other input shares. The
expected secret is `∑ u, 2 ^ u * (XOR of the shares of input u)`. -/
def correctB2A {q m n : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) n n) : Bool :=
  premises c 2 && (List.range (2 ^ (m * n))).all fun a =>
    let bits := digits 2 (m * n) a
    let secret := ((List.range m).map fun u =>
      2 ^ u * (((bits.drop (n * u)).take n).sum % 2)).sum % q
    (List.range (q ^ c.randCount)).all fun b =>
      outSum c (bits ++ digits q c.randCount b) == secret

/-- A list of `m` pseudo-random numbers below `b`. The generator is `MaskingTest.lcg`. -/
def samples (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, s => (lcg s / 2 ^ 20) % b :: samples b m (lcg s)

/-- Correctness on `trials` pseudo-random Boolean input tuples and residue masks. -/
def correctB2ASampled {q m n : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) n n)
    (trials : ℕ) : Bool :=
  premises c 2 && (List.range trials).all fun s =>
    let bits := samples 2 (m * n) (s * 7919 + 13)
    let secret := ((List.range m).map fun u =>
      2 ^ u * (((bits.drop (n * u)).take n).sum % 2)).sum % q
    outSum c (bits ++ samples q c.randCount (s * 104729 + 5)) == secret

/-- The premises are true, and the circuit has the notion up to the order `t`. -/
def holds {q m nI nO : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) nI nO)
    (strong : Bool) (t : ℕ) (dom : ℕ := q) : Bool :=
  premises c dom && (check c strong t dom).bad.isEmpty

/-- The premises are true, and the circuit does not have the notion for the order `t`.
This is not the negation of `holds`: the two functions give `false` when a premise is not true. -/
def fails {q m nI nO : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) nI nO)
    (strong : Bool) (t : ℕ) (dom : ℕ := q) : Bool :=
  premises c dom && !(check c strong t dom).bad.isEmpty

end MaskingTest.ModQ
