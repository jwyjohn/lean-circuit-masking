/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Gadgets.ModQ.Mult
import Masking.Gadgets.ModQ.B2AProgram

/-!
# A faster checker for NI and SNI over `ZMod q`

The decision procedure of the library enumerates all sets of wires. This is too slow for three
shares. The checker in this file evaluates the program once for each input and each random vector,
and it examines the probe sets up to a given size only.

The checker is a program, not a proof. It is independent of the security proofs: it reads the
gates of the circuit, and it counts the values.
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

/-- The result of a check: the number of probe sets, and the probe sets that no permitted set of
input shares simulates. -/
structure Report where
  sets : ℕ
  bad : List (List ℕ × List ℕ)
  deriving Repr

/-- Check a circuit with `m` input sharings and the standard layout.
For `strong = true` the notion is SNI, and for `strong = false` the notion is NI.
The input shares have the values `0, …, dom - 1`. -/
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

/-- Correctness on all inputs: the input shares are bits, and the random values are all
elements of `ZMod q`. The expected secret is `∑ u, 2 ^ u * (XOR of the shares of input u)`. -/
def correctB2A {q m n : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) n n) : Bool :=
  (List.range (2 ^ (m * n))).all fun a =>
    let bits := digits 2 (m * n) a
    let secret := ((List.range m).map fun u =>
      2 ^ u * (((bits.drop (n * u)).take n).sum % 2)).sum % q
    (List.range (q ^ c.randCount)).all fun b =>
      outSum c (bits ++ digits q c.randCount b) == secret

/-- One step of a linear congruential generator. -/
def lcg (s : ℕ) : ℕ := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A list of `m` pseudo-random numbers below `b`. -/
def samples (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, s => (lcg s / 2 ^ 20) % b :: samples b m (lcg s)

/-- Correctness on `trials` pseudo-random inputs and random vectors. -/
def correctB2ASampled {q m n : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) n n)
    (trials : ℕ) : Bool :=
  (List.range trials).all fun s =>
    let bits := samples 2 (m * n) (s * 7919 + 13)
    let secret := ((List.range m).map fun u =>
      2 ^ u * (((bits.drop (n * u)).take n).sum % 2)).sum % q
    outSum c (bits ++ samples q c.randCount (s * 104729 + 5)) == secret

/-- The circuit has the notion up to the order `t`. -/
def holds {q m nI nO : ℕ} (c : MaskedCircuit (modSignature q) (Fin m) (Fin 1) nI nO)
    (strong : Bool) (t : ℕ) (dom : ℕ := q) : Bool := (check c strong t dom).bad.isEmpty

end MaskingTest.ModQ
