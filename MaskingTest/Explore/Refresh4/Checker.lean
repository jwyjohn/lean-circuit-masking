/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import MaskingTest.Util

/-!
# Two checkers for strong non-interference

This file gives two checkers for circuits over `wordSignature k` with one input sharing.

* The linear checker uses linear algebra over `GF(2)`. It is for circuits with XOR-affine gates only.
  `linViolation` examines this condition first. Its base is the theorem
  `Masking.MaskedCircuit.isSNI_iff_neededShares`: such a circuit is `t`-SNI if and only if the set of the
  needed shares has at most `|P|` elements for all permitted `P` and `O`. The library has no proof that
  the function `linDep` computes this set. The missing steps are the equivalence of the cancellation
  with a condition on the row space, and the correctness of the elimination (`insertVec`, `leak`).
* The distribution checker counts the values of the observation for each input. It is correct for
  all circuits. It is usable only for very small circuits.

For a set `Q` of wires, each checker computes the set `dep Q` of the input shares that a simulator
of `Q` needs. The observation of `Q` is simulatable from `S` if and only if `dep Q ⊆ S`.
Thus a gadget is `t`-SNI if and only if `|dep (P ∪ O)| ≤ |P|` for all permitted `P` and `O`.

These are evaluations, not proofs. The checks at the end compare the two checkers with each other
and with the generic decision procedure of the library.
-/

namespace MaskingTest.Refresh4

open Masking Cslib.Circuits MaskingTest

/-- A circuit with one input sharing and one output sharing of `n` shares. -/
abbrev Circ (k n : Nat) := MaskedCircuit (wordSignature k) (Fin 1) (Fin 1) n n

/-! ### Common functions -/

/-- The values of all wires of the program. The input shares and the random words are the parts of the
number `m`: first the shares, then the random words. The sequence of the wires is: the input wires of
the circuit, then the gates. The function `c.src` gives the source of each input wire. For a circuit in
the standard layout (`Masking.stdSrc`), the input wires are the shares and then the random words. All
circuits in these tests have the standard layout. -/
def wireValues {k n : Nat} (c : Circ k n) (m : Nat) : Array Nat :=
  let x : Fin 1 → Fin n → BitVec k := fun _ i => BitVec.ofNat k (m >>> (i.val * k))
  let r : Fin c.randCount → BitVec k := fun q => BitVec.ofNat k (m >>> ((n + q.val) * k))
  let v := c.inputVec x r
  ((List.ofFn v).map (·.toNat) ++ (c.program.evalVector (wordInterp k) v).toList.map (·.toNat)).toArray

/-- The identifiers of the output wires. The function drops an output share without a wire (`none`).
The value of such an output share is a constant. Thus it gives no information. -/
def outIds {k n : Nat} (c : Circ k n) : List Nat :=
  (List.finRange n).filterMap fun j => (c.out 0 j).map Wire.toId

/-- All sublists with exactly `t` elements. -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | t + 1, a :: l => (choose t l).map (a :: ·) ++ choose (t + 1) l

/-- All pairs `(P, O)` with `|P| + |O| ≤ t`: a set of wires of the program and a set of output wires. The
library permits also a probe on the constant wire `none`. Such a probe gives no information. -/
def probeSets (wires : Nat) (outs : List Nat) (t : Nat) : List (List Nat × List Nat) :=
  (List.range (t + 1)).flatMap fun s => (List.range (s + 1)).flatMap fun p =>
    (choose p (List.range wires)).flatMap fun P => (choose (s - p) outs).map fun O => (P, O)

/-- The first pair `(P, O)` that violates `t`-SNI for the dependency function `dep`. -/
def violation (dep : List Nat → List Nat) (wires : Nat) (outs : List Nat) (t : Nat) :
    Option (List Nat × List Nat) :=
  (probeSets wires outs t).find? fun (P, O) => decide (P.length < (dep (P ++ O)).length)

/-! ### The linear checker -/

/-- Reduce a vector with a list of vectors that have different leading bits. -/
def reduce (basis : List Nat) (v : Nat) : Nat :=
  basis.foldl (fun v b => if v.testBit b.log2 then v ^^^ b else v) v

/-- Add a vector to a basis. The leading bits stay in decreasing sequence. -/
def insertVec (basis : List Nat) (v : Nat) : List Nat :=
  let r := reduce basis v
  if r = 0 then basis else
    (basis.takeWhile (fun b => b.log2 > r.log2)) ++ r ::
      basis.dropWhile (fun b => b.log2 > r.log2)

/-- The linear form of each bit of each wire. The low `n * k` bits of a form are the coefficients of
the shares. The other bits are the coefficients of the random words. -/
def forms {k n : Nat} (c : Circ k n) : Array (List Nat) :=
  let J := List.range ((n + c.randCount) * k)
  let base := wireValues c 0
  let cols := J.map fun j => (j, wireValues c (1 <<< j))
  ((List.range base.size).map fun w => (List.range k).map fun b =>
    cols.foldl (fun acc (j, col) =>
      if (col[w]! ^^^ base[w]!).testBit b then acc ||| (1 <<< j) else acc) 0).toArray

/-- The shares that occur in the vectors of a basis without a random part. -/
def leak (n k : Nat) (basis : List Nat) : List Nat :=
  let l := basis.filter (· < 1 <<< (n * k))
  (List.range n).filter fun i => l.any fun b => (b >>> (i * k)) % 2 ^ k ≠ 0

/-- The shares that a simulator needs, with linear algebra. -/
def linDep (n k : Nat) (F : Array (List Nat)) (Q : List Nat) : List Nat :=
  leak n k (Q.foldl (fun b w => F[w]!.foldl insertVec b) [])

/-- The linear checker: the first violation of `t`-SNI. The checker is for circuits with XOR-affine gates
only. For a circuit with a different gate the result is an error. -/
def linViolation {k n : Nat} (c : Circ k n) (t : Nat) :
    Except String (Option (List Nat × List Nat)) :=
  if c.xorNonlinearCount = 0 then
    let F := forms c
    .ok (violation (linDep n k F) F.size (outIds c) t)
  else .error "the circuit has a gate that is not XOR-affine"

/-- The circuit has XOR-affine gates only, and the linear checker finds no violation of `t`-SNI. -/
def linSafe {k n : Nat} (c : Circ k n) (t : Nat) : Bool :=
  linViolation c t matches .ok none

/-- The circuit has XOR-affine gates only, and the linear checker finds a violation of `t`-SNI. -/
def linLeaks {k n : Nat} (c : Circ k n) (t : Nat) : Bool :=
  linViolation c t matches .ok (some _)

-- The checker does not accept a circuit with an AND gate.
#guard !linSafe (Netlist.circuit 2 0 1 [(.and, [0, 1])] [0, 1]) 1
#guard !linLeaks (Netlist.circuit 2 0 1 [(.and, [0, 1])] [0, 1]) 1

/-! ### The distribution checker -/

/-- The value of each wire for each input and each random value. -/
def valueTable {k n : Nat} (c : Circ k n) : Array (Array Nat) :=
  ((List.range (2 ^ ((n + c.randCount) * k))).map (wireValues c)).toArray

/-- The number of random values that give each value of the observation, for the input `x`. -/
def histogram (nx nr k : Nat) (T : Array (Array Nat)) (Q : List Nat) (x : Nat) : Array Nat :=
  (List.range (2 ^ nr)).foldl (fun h r =>
    let v := T[x + r <<< nx]!
    h.modify (Q.foldl (fun a w => a <<< k ||| v[w]!) 0) (· + 1))
    (Array.replicate (2 ^ (k * Q.length)) 0)

/-- The shares that a simulator needs, with the distributions. The share `i` is necessary if
a change of this share alone changes the distribution for some input. -/
def distDep (n m k : Nat) (T : Array (Array Nat)) (Q : List Nat) : List Nat :=
  let H := ((List.range (2 ^ (n * k))).map (histogram (n * k) (m * k) k T Q)).toArray
  (List.range n).filter fun i => (List.range (2 ^ (n * k))).any fun x =>
    (List.range (2 ^ k)).any fun v => H[x]! != H[x ^^^ v <<< (i * k)]!

/-- The distribution checker: the first violation of `t`-SNI. -/
def distViolation {k n : Nat} (c : Circ k n) (t : Nat) : Option (List Nat × List Nat) :=
  let T := valueTable c
  violation (distDep n c.randCount k T) (T[0]!.size) (outIds c) t

/-! ### Comparison of the two checkers on pseudo-random circuits -/

/-- A pseudo-random circuit with XOR gates and shifts. -/
def randomCircuit (n m k gates seed : Nat) : Circ k n :=
  let go := (List.range gates).foldl (fun (s, l) i =>
    let a := lcg s
    let b := lcg a
    let q := lcg b
    let w := n + m + i
    let x := a / 2 ^ 20 % w
    let g : Netlist.Gate k := match q / 2 ^ 20 % 8 with
      | 0 => if k = 1 then (.xor, [x, b / 2 ^ 20 % w]) else (.shl 1, [x])
      | 1 => if k = 1 then (.xor, [x, b / 2 ^ 20 % w]) else (.shr 1, [x])
      | _ => (.xor, [x, b / 2 ^ 20 % w])
    (q, l ++ [g])) (lcg (seed + 1), [])
  Netlist.circuit n m k go.2 ((List.range n).map (m + gates + ·))

/-- The number of the sets of at most `t` wires, and the number of the sets for which the two
checkers give the same dependency set. -/
def compareDeps {k n : Nat} (c : Circ k n) (t : Nat) : Nat × Nat :=
  let F := forms c
  let T := valueTable c
  let S := (List.range (t + 1)).flatMap fun p => choose p (List.range F.size)
  (S.length, (S.filter fun Q => linDep n k F Q == distDep n c.randCount k T Q).length)

/-- The comparison for the pseudo-random circuits with the numbers in the list `seeds`. -/
def compareRandom (n m k gates t : Nat) (seeds : List Nat) : Nat × Nat :=
  seeds.foldl (fun (a, b) s =>
    let (a', b') := compareDeps (randomCircuit n m k gates s) t
    (a + a', b + b')) (0, 0)

-- One-bit words, three shares, two random bits, six gates: 40 circuits, all sets of at most
-- 3 wires. The checkers agree on each of the 9280 sets.
#guard compareRandom 3 2 1 6 3 (List.range 40) == (9280, 9280)
-- Two-bit words with shifts, two shares, two random words, six gates: 12 circuits, all sets of at
-- most 2 wires.
#guard compareRandom 2 2 2 6 2 (List.range 12) == (672, 672)

/-! ### Comparison with the generic decision procedure of the library -/

/-- The generic decision procedure of the library agrees with the two checkers. -/
def agrees {k n : Nat} (c : Circ k n) (t : Nat) : Bool :=
  let d := decide (IsSNI (gadget k c) t)
  d == linSafe c t && (!d) == linLeaks c t && d == (distViolation c t).isNone

#guard (List.range 3).all (agrees (refreshMasks 2 1))
#guard (List.range 3).all (agrees (fullRefresh 2 1))
#guard (List.range 3).all (agrees (ringRefresh 2 1))
#guard (List.range 6).all fun s => agrees (randomCircuit 2 1 1 4 s) 1
#guard (List.range 6).all fun s => agrees (randomCircuit 2 1 1 4 s) 2

end MaskingTest.Refresh4
