/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.TableA2B.Signature

/-!
# Table-based arithmetic to Boolean conversions: the circuits

The secret is `x = A + R`. The result is `B` with `x = B ⊕ R`.
The words have `c * n` bits: `n` chunks with `c` bits each.
The algorithms convert one chunk after the other with a masked table.

The source of the two algorithms is Van Beirendonck, D'Anvers, Verbauwhede, *Analysis and
Comparison of Table-based Arithmetic to Boolean Masking*, TCHES 2021 ("VB21"). The pages 1 to 14 of
VB21 were read. They contain the Algorithms 3 to 6 and Section 4.2. The papers of Coron and
Tchulkine (CHES 2003) and of Debraize (CHES 2012) were not read.
VB21 writes `k` for the chunk size. This file writes `c`.

* `Masking.ctA2B c n`: Debraize's corrected and improved one-table version of the method of Coron
  and Tchulkine, as presented in VB21, Algorithms 3 and 4. The other files of this directory write
  "the one-table version" for it. The table entry `A` is `(A + (γ ‖ r)) ⊕ r`. The carry goes to the
  next chunk through an addition with the arithmetic mask `γ`.
* `Masking.debraizeA2B c n`: the "new method" of Debraize (VB21, Algorithms 5 and 6). The table has
  two halves. The carry is one bit with the Boolean mask `ρ`, and the carry selects the half.

## The differences between the circuits and the algorithms

* The algorithms use registers whose size becomes smaller in each step. The circuits use words with
  `c * n` bits. A reduction modulo `2 ^ ((n - i) * c)` is an AND gate with a constant.
  The adversary can also probe the sum before this reduction.
* In `ctA2B`, the masks `γ` with `(n - 1) * c` bits and `r` with `c` bits are the parts of one
  random word `w = γ ‖ r`.
* In `debraizeA2B`, the mask `r` is the last chunk of a random word, and `ρ` is the last bit of a
  second random word. The circuit computes the content of the table at each fixed address.
  The algorithm writes to addresses that use `ρ`. The content is the same.
* The words `r ‖ … ‖ r` and `Γ` come from a loop with shifts and additions (`Masking.tabRep`).
* The address and the entries of the table in `debraizeA2B` have `c + 1` bits. All words have
  `c * n` bits. For one chunk with `c ≥ 1` bits, a word cannot hold them. The theorems about
  `debraizeA2B` need `c ≥ 1` and `n ≥ 2`. An evaluation for `c = 1` and `n = 1` gives a result that
  is not correct. When `c * n = 0`, a word has one value only, and each circuit is correct.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits

variable {K c d N : ℕ}

/-- The constant with ones in the last `t` positions. -/
def lowMask (K t : ℕ) : BitVec K := BitVec.ofNat K (2 ^ t - 1)

/-- The loop `acc ← (acc ≪ c) + v`, with `m` steps. The start value zero gives
`v + (v ≪ c) + … + (v ≪ (m - 1) * c)`. -/
def tabRep (c : ℕ) (v : WireId) : ℕ → WireId → BuildM (tableSignature K d) N WireId
  | 0, acc => pure acc
  | m + 1, acc => do
      let t ← Tab.shl acc c
      let acc ← Tab.add t v
      tabRep c v m acc

/-! ### The one-table version of the method of Coron and Tchulkine -/

/-- One entry of the table (VB21, Algorithm 3): `(A + w) ⊕ r` with `w = γ ‖ r`. -/
def ctEntry (w r : WireId) (A : ℕ) : BuildM (tableSignature K c) N WireId := do
  let t ← Tab.const (BitVec.ofNat K A)
  let t ← Tab.add t w
  Tab.xor t r

/-- The wires of the loop state: the word `A`, the mask `R`, and the converted chunks `B`. -/
structure TabState where
  /-- The part of the arithmetic share that the loop did not convert. -/
  A : WireId
  /-- The part of the mask that belongs to `A`. -/
  R : WireId
  /-- The converted chunks. -/
  B : WireId

/-- The wires that `ctAddress` gives. -/
structure CtAddress where
  /-- The last chunk of the mask. -/
  rl : WireId
  /-- The constant that reduces a word modulo `2 ^ (c * m)`. -/
  tm : WireId
  /-- The sum of the word `A` and of the last chunk of the mask. -/
  a : WireId
  /-- The address of the table: the last chunk of this sum. -/
  al : WireId

/-- The first part of a step: add the last chunk of the mask (VB21, Algorithm 4, line 5). -/
def ctAddress (c : ℕ) (μ : WireId) (m : ℕ) (q : TabState) :
    BuildM (tableSignature K c) N CtAddress := do
  let rl ← Tab.and q.R μ
  let s ← Tab.add q.A rl
  let tm ← Tab.const (lowMask K (c * m))
  let a ← Tab.and s tm
  let al ← Tab.and a μ
  pure ⟨rl, tm, a, al⟩

/-- The second part of a step: add the table entry to the other chunks. The results are the sum
and its last chunk. -/
def ctConvert (μ : WireId) (ts : List WireId) (u : CtAddress) :
    BuildM (tableSignature K c) N (WireId × WireId) := do
  let t ← Tab.lookup u.al ts
  let ah ← Tab.xor u.a u.al
  let g ← Tab.add ah t
  let h ← Tab.and g u.tm
  let hl ← Tab.and h μ
  pure (h, hl)

/-- The last part of a step: collect the converted chunk `hl`, and remove it from the word. -/
def ctCollect (c i : ℕ) (q : TabState) (rl h hl : WireId) :
    BuildM (tableSignature K c) N TabState := do
  let b ← Tab.xor hl rl
  let b ← Tab.shl b (c * i)
  let B ← Tab.xor q.B b
  let A ← Tab.shr h c
  let R ← Tab.shr q.R c
  pure ⟨A, R, B⟩

/-- One step of the conversion (VB21, Algorithm 4, lines 5 to 9). The step number is `i`, and `m`
is the number of chunks that remain. The wire `μ` has the constant `2 ^ c - 1`. -/
def ctStep (c : ℕ) (μ : WireId) (ts : List WireId) (m i : ℕ) (q : TabState) :
    BuildM (tableSignature K c) N TabState := do
  let u ← ctAddress c μ m q
  let v ← ctConvert μ ts u
  ctCollect c i q u.rl v.1 v.2

/-- The loop of the conversion: `m` steps that start with the step number `i`. -/
def ctLoop (c : ℕ) (μ : WireId) (ts : List WireId) :
    ℕ → ℕ → TabState → BuildM (tableSignature K c) N TabState
  | 0, _, q => pure q
  | m + 1, i, q => do
      let q ← ctStep c μ ts (m + 1) i q
      ctLoop c μ ts m (i + 1) q

/-- The program of Debraize's corrected and improved one-table version of the method of Coron and
Tchulkine (VB21, Algorithms 3 and 4). The inputs are the arithmetic shares `A` and `R`. The outputs
are the Boolean shares `B` and `R`. -/
def ctA2BBody (c n : ℕ) :
    BuildM (tableSignature (c * n) c) (1 * 2 + 1) (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 0 1
  let w ← freshRand (randId 1 2 0)
  let μ ← Tab.const (lowMask (c * n) c)
  let r ← Tab.and w μ
  let g ← Tab.xor w r
  let ts ← (List.range (2 ^ c)).mapM (ctEntry w r)
  let o ← Tab.const 0
  let rr ← tabRep c r n o
  let Γ ← tabRep c g (n - 1) o
  let a₁ ← Tab.sub a rr
  let a₂ ← Tab.sub a₁ Γ
  let q ← ctLoop c μ ts n 0 ⟨a₂, b, o⟩
  let x ← Tab.xor q.B rr
  pure [[x, b]]

/-- The circuit of the one-table version of the method of Coron and Tchulkine for `n` chunks with
`c` bits. -/
def ctA2B (c n : ℕ) : MaskedCircuit (tableSignature (c * n) c) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 1 (ctA2BBody c n)

/-! ### The "new method" of Debraize -/

/-- One entry of the table with two halves (VB21, Algorithm 5). The address is
`j = β * 2 ^ c + A`. The entry is `(A + r + (β ⊕ ρ)) ⊕ (ρ ‖ r)`. -/
def debraizeEntry (c : ℕ) (r ρ ρr : WireId) (j : ℕ) :
    BuildM (tableSignature K (c + 1)) N WireId := do
  let β ← Tab.const (BitVec.ofNat K (j / 2 ^ c))
  let e ← Tab.xor β ρ
  let t ← Tab.const (BitVec.ofNat K (j % 2 ^ c))
  let t ← Tab.add t r
  let t ← Tab.add t e
  Tab.xor t ρr

/-- One step of the conversion (VB21, Algorithm 6, lines 4 to 8). The first component of the
state is the masked carry `β`. -/
def debraizeStep (c : ℕ) (μ : WireId) (ts : List WireId) (m i : ℕ) (q : WireId × TabState) :
    BuildM (tableSignature K (c + 1)) N (WireId × TabState) := do
  let rl ← Tab.and q.2.R μ
  let s ← Tab.add q.2.A rl
  let tm ← Tab.const (lowMask K (c * m))
  let a ← Tab.and s tm
  let al ← Tab.and a μ
  let β ← Tab.shl q.1 c
  let addr ← Tab.xor β al
  let t ← Tab.lookup addr ts
  let β ← Tab.shr t c
  let b ← Tab.and t μ
  let b ← Tab.xor b rl
  let b ← Tab.shl b (c * i)
  let B ← Tab.xor q.2.B b
  let A ← Tab.shr a c
  let R ← Tab.shr q.2.R c
  pure (β, ⟨A, R, B⟩)

/-- The loop of the conversion: `m` steps that start with the step number `i`. -/
def debraizeLoop (c : ℕ) (μ : WireId) (ts : List WireId) :
    ℕ → ℕ → WireId × TabState → BuildM (tableSignature K (c + 1)) N (WireId × TabState)
  | 0, _, q => pure q
  | m + 1, i, q => do
      let q ← debraizeStep c μ ts (m + 1) i q
      debraizeLoop c μ ts m (i + 1) q

/-- The program of the "new method" of Debraize (VB21, Algorithms 5 and 6). **For `c ≥ 1`
and `n ≥ 2` this circuit is not first-order probing secure.** See
`Masking.debraizeA2B_not_isProbingSecure`. For the same parameters it is a correct conversion. See
`Masking.debraizeA2B_implements`. -/
def debraizeA2BBody (c n : ℕ) :
    BuildM (tableSignature (c * n) (c + 1)) (1 * 2 + 2) (List (List WireId)) := do
  let a := shareId 2 0 0
  let b := shareId 2 0 1
  let w ← freshRand (randId 1 2 0)
  let v ← freshRand (randId 1 2 0)
  let μ ← Tab.const (lowMask (c * n) c)
  let r ← Tab.and w μ
  let e ← Tab.const 1
  let ρ ← Tab.and v e
  let ρr ← Tab.shl ρ c
  let ρr ← Tab.xor ρr r
  let ts ← (List.range (2 ^ (c + 1))).mapM (debraizeEntry c r ρ ρr)
  let o ← Tab.const 0
  let rr ← tabRep c r n o
  let a₁ ← Tab.sub a rr
  let q ← debraizeLoop c μ ts n 0 (ρ, ⟨a₁, b, o⟩)
  let x ← Tab.xor q.2.B rr
  pure [[x, b]]

/-- The circuit of the "new method" of Debraize for `n` chunks with `c` bits. -/
def debraizeA2B (c n : ℕ) : MaskedCircuit (tableSignature (c * n) (c + 1)) (Fin 1) (Fin 1) 2 2 :=
  MaskedCircuit.build 1 2 2 1 2 (debraizeA2BBody c n)

end Masking
