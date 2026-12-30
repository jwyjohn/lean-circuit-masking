/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Lookup
public import Masking.Explore.PINIModQ.Parity
public import Masking.Explore.PINIModQ.Stable

/-!
# One uniform word for two arithmetic shares

For each possible first input, evaluate the function on the second
input locally and mask the result with the same random word. Register
each candidate before selection. Register each selected term before
the XOR. The output cones then see at most one nonzero term.
-/

@[expose] public section

namespace Masking.PINIModQ
open PINIMixed PINIMixed.Pipeline

namespace OneWord
open Registered (Run Val Scope Matches localY matchY)

variable {k : ℕ} (f : BitVec k → BitVec k → BitVec k)

/-- A single mask suffices for the selector and one masked function value. -/
def view : Scope k 1 := fun u v =>
  u.x = v.x ∧ f u.x u.y ^^^ u.ρ 0 = f v.x v.y ^^^ v.ρ 0

/-- The tape permutation translates the common mask by the XOR of the two values. -/
theorem matched : Matches (view f) 0 := by
  intro x y x' y' hx
  obtain ⟨e,he⟩ := Registered.matchMask (r := 1) f 0 x y x' y' hx
  exact ⟨e,fun m => ⟨hx,(he m).2.1⟩⟩

/-- The first output is the masked result. -/
def value : Val k 1 := fun u => f u.x u.y ^^^ u.ρ 0

/-- One table row includes a local lookup and both register boundaries. -/
def candidate (p : Pipeline.Block (Table.ctx k 1 2)) (i : Fin (2^k))
    (a : Pin p Run.x 1 (Registered.same Run.x)) :
    Step p (Lookup.cost k + 11) 2 (fun b => Pin b
      (fun u => if i = u.x.toFin then value f u else 0) 2 (view f)) := by
  let v := BitVec.ofFin i
  have hs : Safe (Table.ctx k 1 2) localY := Table.safe Registered.safeY
  let t := Lookup.unary (f v) hs ((Table.y p).use fun _ _ h => h.1)
  let u := binary .xor hs t.result ((Table.word t.next 0).use fun _ _ h => congrFun h.2 0)
  let w := reg u.result (by exact Nat.le_succ _)
  let b := (t.follow u).follow w
  have hr : Safe (Table.ctx k 1 2) (view (fun _ => f v)) :=
    Table.safe ⟨0,matched (fun _ => f v)⟩
  let l := Table.select hr ((b.keep a).use fun _ _ h => h.1) v (w.result.use fun _ _ h => h.2)
  let z := reg l.result (by exact le_rfl)
  have eq (s : Run k 1) :
      (if s.x = v then f v s.y ^^^ s.ρ 0 else 0) =
        if i = s.x.toFin then value f s else 0 := by
    simp only [← Table.index_eq]
    by_cases h : s.x = v
    · simp [value, h, v]
    · simp [h, show s.x ≠ BitVec.ofFin i from h]
  refine ((b.follow l).follow z).give ((z.result.cast eq rfl).use ?_)
  intro s t he
  have same : value f s = value f t := he.2
  exact (eq s).trans (by rw [he.1,same]; exact (eq t).symm)

/-- Apply a function of two raw words and return an XOR sharing in two stages. -/
@[irreducible] def apply :
    Registered.Design k 1 (1+2^k*(Lookup.cost k+11)+(2^k-1)+2) (1+2^k*2+2) 2
      (value f) Table.pad := by
  let a := reg (Table.x (Table.start k 1 2)) (by exact Nat.le_succ _)
  let t := tabulate (C := Table.ctx k 1 2) (m := 2^k)
    (f := fun i u => if i = u.x.toFin then value f u else 0)
    (s := fun _ => view f) a.next (Lookup.cost k+11) 2 2 fun b keep i =>
      candidate f b i (keep a.result)
  let u := Table.collect (C := Table.ctx k 1 2) (a := fun s : Run k 1 => s.x.toFin)
    (v := value f) (Nat.two_pow_pos k) (Table.safe ⟨0,matched f⟩) t.result
  let l := reg (Table.word u.next 0) (by exact Nat.le_succ _)
  let z := reg l.result (by exact le_rfl)
  let all := (((a.follow t).follow u).follow l).follow z
  exact Table.design all (z.keep (l.keep u.result))
    (z.result.use (T := localY) fun _ _ h => congrFun h.2 0) (matched f) matchY

/-- Compute the natural remainder before taking the low bits. -/
def residue (q : ℕ) (x y : BitVec k) := BitVec.ofNat k ((x.toNat + y.toNat) % q)

end OneWord

/-- A registered table returns the XOR of the selected rows and a
registered mask. It uses one uniform word. -/
abbrev oneRandRobustA2BQ (k q : ℕ) : RegConversion k :=
  (OneWord.apply (k := k) (OneWord.residue q)).circuit

/-- Valid output wires, complete ports and register marks from the actual program. -/
theorem oneRandRobustA2BQ_valid (k q : ℕ) :
    let c := oneRandRobustA2BQ k q
    c.WellFormed ∧ c.Complete ∧ c.isReg = isRegGate c.program :=
  let a := OneWord.apply (k := k) (OneWord.residue q)
  ⟨a.wellFormed, a.complete, rfl⟩

/-- The Boolean output decodes to the low bits of the remainder on all inputs. -/
theorem oneRandRobustA2BQ_implements (k q : ℕ) :
    Implements ((oneRandRobustA2BQ k q).toGadget (regInterp (wordInterp k)))
      (residueEncoding 2 k q) (xorEncoding 2 k) (fun s => s) := by
  intro x r i
  change Fin 1 → BitVec k at r
  rw [Subsingleton.elim i 0,(OneWord.apply (k := k) (OneWord.residue q)).output]
  simp [OneWord.value, OneWord.residue, Table.pad, residueEncoding, xorEncoding,
    xorSum_two, Fin.sum_univ_two, BitVec.xor_assoc]

/-- All word tuples give the natural remainder when the modulus fits. -/
theorem oneRandRobustA2BQ_toNat (k q : ℕ) (hq : 0 < q) (hk : q ≤ 2^k)
    (x : Fin 1 → BCZ.Words 2 k) (r : BCZ.Words 1 k) (i : Fin 1) :
    (xorSum (((oneRandRobustA2BQ k q).toGadget (regInterp (wordInterp k))).output x r i)).toNat =
      (∑ j, (x 0 j).toNat) % q := by
  rw [Subsingleton.elim i 0]
  exact (congrArg BitVec.toNat (oneRandRobustA2BQ_implements k q x r 0)).trans
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt ((Nat.mod_lt _ hq).trans_le hk)))

/-- The selected rows share one mask and satisfy robust PINI at every order. -/
theorem oneRandRobustA2BQ_isRobustPINI (k q t : ℕ) :
    IsRobustPINI ((oneRandRobustA2BQ k q).toGadget (regInterp (wordInterp k)))
      (oneRandRobustA2BQ k q).glitchExt t :=
  (OneWord.apply (k := k) (OneWord.residue q)).secure t

/-- Exact costs of the two-level table, including both registers per row. -/
theorem oneRandRobustA2BQ_cost (k q : ℕ) :
    let c := oneRandRobustA2BQ k q
    c.size = 2^k * (Lookup.cost k + 12) + 2 ∧ c.regCount = 2*2^k+3 ∧
    c.randCount = 1 ∧ c.depth regCost = 2 := by
  let a := OneWord.apply (k := k) (OneWord.residue q)
  refine ⟨?_,a.regCount.trans (by ring),rfl,a.latency_eq⟩
  change 1+2^k*(Lookup.cost k+11)+(2^k-1)+2 = _
  have := Nat.two_pow_pos k
  rw [Nat.mul_add, Nat.mul_add]
  omega

end Masking.PINIModQ
