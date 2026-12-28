/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Gadgets.KoggeStone.Build
public import Masking.Gadgets.TableA2B.Circuit

/-!
# The cost of a circuit with table lookups

The gate count of a circuit counts a lookup as one gate. A memory read can have a different price.
This file gives a cost function with the price `L` for each lookup and the price 1 for each other
gate. It also counts the lookups of the two table-based conversions.

## Main definitions

* `Masking.TableOp.isLookup`: the operation is a table lookup.
* `Masking.tableCost L`: the cost function.

## Main statements

* `Masking.weightedSize_tableCost`: the cost from the number of gates and the number of lookups.
* `Masking.Tab.opCount_ctBody`, `Masking.Tab.opCount_debraizeBody`: each of the two programs has one
  lookup for each chunk.
-/

@[expose] public section

namespace Masking

open Cslib.Circuits
open BuildM (OpCount)

variable {K c d N : ℕ}

/-- The operation is a table lookup. -/
def TableOp.isLookup : TableOp K c → Bool
  | .word _ => false
  | .lookup => true

/-- The cost function with the price `L` for a lookup and the price 1 for each other gate. -/
def tableCost (L : ℕ) : TableOp K c → ℕ
  | .word _ => 1
  | .lookup => L

/-- The cost of a circuit with `m` lookups: replace the price 1 of each lookup by the price `L`. -/
theorem weightedSize_tableCost {ι κ : Type*} {nI nO : ℕ}
    (C : MaskedCircuit (tableSignature K c) ι κ nI nO) {m : ℕ}
    (h : C.countOps (fun op => op.isLookup) = m) (L : ℕ) :
    C.weightedSize (tableCost L) + m = C.size + L * m := by
  have e : (tableCost L : TableOp K c → ℕ) = fun op => if op.isLookup then L else 1 := by
    funext op
    cases op <;> rfl
  rw [← h, MaskedCircuit.weightedSize, e]
  exact weightedSize_add_countOps C.program (fun op => op.isLookup) L

namespace Tab

/-- The predicate of this file, for the operations of the signature. -/
private abbrev look (op : (tableSignature K d).Op) : Bool := TableOp.isLookup op

private theorem look_const (v : BitVec K) :
    OpCount look (Tab.const v : BuildM (tableSignature K d) N WireId) 0 :=
  OpCount.emitL (σ := tableSignature K d) (.word (.const v)) []

private theorem look_shl (a : WireId) (n : ℕ) :
    OpCount look (Tab.shl a n : BuildM (tableSignature K d) N WireId) 0 :=
  OpCount.emitL (σ := tableSignature K d) (.word (.shl n)) [a]

private theorem look_shr (a : WireId) (n : ℕ) :
    OpCount look (Tab.shr a n : BuildM (tableSignature K d) N WireId) 0 :=
  OpCount.emitL (σ := tableSignature K d) (.word (.shr n)) [a]

private theorem look_xor (a b : WireId) :
    OpCount look (Tab.xor a b : BuildM (tableSignature K d) N WireId) 0 :=
  OpCount.emitL (σ := tableSignature K d) (.word .xor) [a, b]

private theorem look_and (a b : WireId) :
    OpCount look (Tab.and a b : BuildM (tableSignature K d) N WireId) 0 :=
  OpCount.emitL (σ := tableSignature K d) (.word .and) [a, b]

private theorem look_add (a b : WireId) :
    OpCount look (Tab.add a b : BuildM (tableSignature K d) N WireId) 0 :=
  OpCount.emitL (σ := tableSignature K d) (.word .add) [a, b]

private theorem look_sub (a b : WireId) :
    OpCount look (Tab.sub a b : BuildM (tableSignature K d) N WireId) 0 :=
  OpCount.emitL (σ := tableSignature K d) (.word .sub) [a, b]

private theorem look_lookup (a : WireId) (ts : List WireId) :
    OpCount look (Tab.lookup a ts : BuildM (tableSignature K d) N WireId) 1 :=
  OpCount.emitL (σ := tableSignature K d) .lookup (a :: ts)

private theorem look_rep (c : ℕ) (v : WireId) (m : ℕ) (acc : WireId) :
    OpCount look (tabRep c v m acc : BuildM (tableSignature K d) N WireId) 0 := by
  induction m generalizing acc with
  | zero => exact .pure acc
  | succ m ih => exact (look_shl _ _).bind fun _ => (look_add _ _).bind fun _ => ih _

/-! ### The one-table version -/

private theorem look_ctEntry (w r : WireId) (A : ℕ) :
    OpCount look (ctEntry w r A : BuildM (tableSignature K c) N WireId) 0 :=
  (look_const _).bind fun _ => (look_add _ _).bind fun _ => look_xor _ _

private theorem look_ctStep (μ : WireId) (ts : List WireId) (m i : ℕ) (q : TabState) :
    OpCount look (ctStep c μ ts m i q : BuildM (tableSignature K c) N TabState) 1 := by
  have h₁ : OpCount look (ctAddress c μ m q : BuildM (tableSignature K c) N CtAddress) 0 :=
    (look_and _ _).bind fun _ => (look_add _ _).bind fun _ => (look_const _).bind fun _ =>
      (look_and _ _).bind fun _ => (look_and _ _).bind fun _ => .pure _
  have h₂ (u : CtAddress) :
      OpCount look (ctConvert μ ts u : BuildM (tableSignature K c) N (WireId × WireId)) 1 :=
    (look_lookup _ _).bind fun _ => (look_xor _ _).bind fun _ => (look_add _ _).bind fun _ =>
      (look_and _ _).bind fun _ => (look_and _ _).bind fun _ => .pure _
  have h₃ (rl h hl : WireId) :
      OpCount look (ctCollect c i q rl h hl : BuildM (tableSignature K c) N TabState) 0 :=
    (look_xor _ _).bind fun _ => (look_shl _ _).bind fun _ => (look_xor _ _).bind fun _ =>
      (look_shr _ _).bind fun _ => (look_shr _ _).bind fun _ => .pure _
  exact h₁.bind fun u => (h₂ u).bind fun v => h₃ u.rl v.1 v.2

private theorem look_ctLoop (μ : WireId) (ts : List WireId) (m i : ℕ) (q : TabState) :
    OpCount look (ctLoop c μ ts m i q : BuildM (tableSignature K c) N TabState) m := by
  induction m generalizing i q with
  | zero => exact .pure q
  | succ m ih =>
    exact ((look_ctStep μ ts (m + 1) i q).bind fun _ => ih _ _).cast (Nat.add_comm 1 m)

/-- The program of the one-table version has one lookup for each chunk. -/
theorem opCount_ctBody (c n : ℕ) :
    OpCount (fun op : TableOp (c * n) c => op.isLookup) (ctA2BBody c n) n :=
  ((OpCount.freshRand _).bind fun _ => (look_const _).bind fun _ => (look_and _ _).bind fun _ =>
    (look_xor _ _).bind fun _ => (OpCount.mapM (look_ctEntry _ _) _).bind fun _ =>
    (look_const _).bind fun _ => (look_rep _ _ _ _).bind fun _ => (look_rep _ _ _ _).bind fun _ =>
    (look_sub _ _).bind fun _ => (look_sub _ _).bind fun _ => (look_ctLoop _ _ _ _ _).bind fun _ =>
    (look_xor _ _).bind fun _ => .pure _).cast (by simp)

/-! ### The "new method" of Debraize -/

private theorem look_debraizeEntry (c : ℕ) (r ρ ρr : WireId) (j : ℕ) :
    OpCount look (debraizeEntry c r ρ ρr j : BuildM (tableSignature K (c + 1)) N WireId) 0 :=
  (look_const _).bind fun _ => (look_xor _ _).bind fun _ => (look_const _).bind fun _ =>
    (look_add _ _).bind fun _ => (look_add _ _).bind fun _ => look_xor _ _

private theorem look_debraizeStep (c : ℕ) (μ : WireId) (ts : List WireId) (m i : ℕ)
    (q : WireId × TabState) :
    OpCount look (debraizeStep c μ ts m i q :
      BuildM (tableSignature K (c + 1)) N (WireId × TabState)) 1 :=
  (look_and _ _).bind fun _ => (look_add _ _).bind fun _ => (look_const _).bind fun _ =>
    (look_and _ _).bind fun _ => (look_and _ _).bind fun _ => (look_shl _ _).bind fun _ =>
    (look_xor _ _).bind fun _ => (look_lookup _ _).bind fun _ => (look_shr _ _).bind fun _ =>
    (look_and _ _).bind fun _ => (look_xor _ _).bind fun _ => (look_shl _ _).bind fun _ =>
    (look_xor _ _).bind fun _ => (look_shr _ _).bind fun _ => (look_shr _ _).bind fun _ => .pure _

private theorem look_debraizeLoop (c : ℕ) (μ : WireId) (ts : List WireId) (m i : ℕ)
    (q : WireId × TabState) :
    OpCount look (debraizeLoop c μ ts m i q :
      BuildM (tableSignature K (c + 1)) N (WireId × TabState)) m := by
  induction m generalizing i q with
  | zero => exact .pure q
  | succ m ih =>
    exact ((look_debraizeStep c μ ts (m + 1) i q).bind fun _ => ih _ _).cast (Nat.add_comm 1 m)

/-- The program of the "new method" has one lookup for each chunk. -/
theorem opCount_debraizeBody (c n : ℕ) :
    OpCount (fun op : TableOp (c * n) (c + 1) => op.isLookup) (debraizeA2BBody c n) n :=
  ((OpCount.freshRand _).bind fun _ => (OpCount.freshRand _).bind fun _ =>
    (look_const _).bind fun _ => (look_and _ _).bind fun _ => (look_const _).bind fun _ =>
    (look_and _ _).bind fun _ => (look_shl _ _).bind fun _ => (look_xor _ _).bind fun _ =>
    (OpCount.mapM (look_debraizeEntry _ _ _ _) _).bind fun _ => (look_const _).bind fun _ =>
    (look_rep _ _ _ _).bind fun _ => (look_sub _ _).bind fun _ =>
    (look_debraizeLoop _ _ _ _ _ _).bind fun _ => (look_xor _ _).bind fun _ => .pure _).cast
      (by simp)

end Tab

end Masking
