/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.TableSelect

/-!
# The least random word count for registered A2B

All candidates use the same mask. The circuit registers each masked
candidate separately, selects one with the first share, and registers
the selected rows before combining them. Only the selected row can be nonzero.
-/

@[expose] public section

namespace Masking.PINIMixed
namespace Pipeline.Table

open Registered (Run Val Scope Matches localY matchY)
variable {k : ℕ}

/-- An index encodes a word without reduction. -/
theorem index_eq (z : BitVec k) (i : Fin (2^k)) :
    z = BitVec.ofFin i ↔ i = z.toFin := by
  constructor
  · rintro rfl
    rfl
  · rintro rfl
    rfl

/-- The first output is the sum under the common XOR mask. -/
def sum : Val k 1 := fun u => (u.x + u.y) ^^^ u.ρ 0

/-- The other output is the mask itself. -/
def pad : Val k 1 := fun u => u.ρ 0

/-- The selector and one candidate. -/
def row (v : BitVec k) : Scope k 1 := fun u w =>
  u.x = w.x ∧ (v + u.y) ^^^ u.ρ 0 = (v + w.y) ^^^ w.ρ 0

/-- When the first shares agree, a tape permutation matches the selector
and this masked candidate together. -/
theorem rowMatch (v : BitVec k) : Matches (row v) 0 := by
  intro x y x' y' h
  obtain ⟨e,he⟩ := Registered.matchMask (r := 1) (fun _ y => v+y) 0 x y x' y' h
  exact ⟨e,fun m => ⟨h,(he m).2.1⟩⟩

/-- The selector and the full masked sum determine all selected rows. -/
def selected : Scope k 1 := fun u w => u.x = w.x ∧ sum u = sum w

/-- One permutation matches every selected row at once. -/
theorem selectedMatch : Matches (selected : Scope k 1) 0 := by
  intro x y x' y' h
  obtain ⟨e,he⟩ := Registered.matchMask (r := 1) (· + ·) 0 x y x' y' h
  exact ⟨e,fun m => ⟨h,(he m).2.1⟩⟩

/-- One masked candidate and its selected value have separate registers. -/
def candidate (p : Block (ctx k 1 2)) (i : Fin (2^k))
    (a : Pin p Run.x 1 (Registered.same Run.x)) :
    Step p 13 2 (fun b => Pin b
      (fun u => if i = u.x.toFin then sum u else 0) 2 selected) := by
  let v := BitVec.ofFin i
  have hs : Safe (ctx k 1 2) localY := safe Registered.safeY
  let c := lit p hs v
  let t := binary .add hs c.result ((y c.next).use fun _ _ h => h.1)
  let u := binary .xor hs t.result ((word t.next 0).use fun _ _ h => congrFun h.2 0)
  let w := reg u.result (by exact Nat.le_succ _)
  let b := ((c.follow t).follow u).follow w
  have hr : Safe (ctx k 1 2) (row v) := safe ⟨0,rowMatch v⟩
  let l := select hr ((b.keep a).use fun _ _ h => h.1) v (w.result.use fun _ _ h => h.2)
  let z := reg l.result (by exact le_rfl)
  let eq (s : Run k 1) :
      (if s.x = v then (v + s.y) ^^^ s.ρ 0 else 0) =
        if i = s.x.toFin then sum s else 0 := by
    simp only [← index_eq]
    by_cases e : s.x = v
    · simp [sum,e,v]
    · simp [e,show s.x ≠ BitVec.ofFin i from e]
  refine ((b.follow l).follow z).give ((z.result.cast eq rfl).use ?_)
  intro s t he
  exact (eq s).trans (by rw [he.1,he.2]; exact (eq t).symm)

/-- Register the selector once and delay the second output by two stages. -/
@[irreducible] def single (k : ℕ) :
    Registered.Design k 1 (1+2^k*13+(2^k-1)+2) (1+2^k*2+2) 2 sum pad := by
  let p := start k 1 2
  let a := reg (x p) (by exact Nat.le_succ _)
  let t := tabulate (C := ctx k 1 2) (m := 2^k) (f := fun i u => if i = u.x.toFin then sum u else 0)
    (s := fun _ => selected) a.next 13 2 2 fun b keep i => candidate b i (keep a.result)
  let u := collect (C := ctx k 1 2) (a := fun u : Run k 1 => u.x.toFin) (v := sum)
    (Nat.pow_pos (by decide))
    (safe ⟨0,selectedMatch⟩) t.result
  let l := reg (word u.next 0) (by exact Nat.le_succ _)
  let z := reg l.result (by exact le_rfl)
  let all := (((a.follow t).follow u).follow l).follow z
  exact design all (z.keep (l.keep u.result))
    (z.result.use (T := localY) fun _ _ h => congrFun h.2 0) selectedMatch matchY

end Pipeline.Table

open Pipeline.Table

/-- A two-share conversion with one random word at every width. -/
abbrev oneRandRobustA2B (k : ℕ) : RegConversion k := (single k).circuit

/-- Every input and both output wires exist. -/
theorem oneRandRobustA2B_valid (k : ℕ) :
    (oneRandRobustA2B k).WellFormed ∧ (oneRandRobustA2B k).Complete :=
  ⟨(single k).wellFormed,(single k).complete⟩

/-- The common mask cancels at the Boolean decoder. -/
theorem oneRandRobustA2B_implements (k : ℕ) :
    Implements ((oneRandRobustA2B k).toGadget (regInterp (wordInterp k)))
      (addEncoding 2 (BitVec k)) (xorEncoding 2 k) (fun s => s) := by
  intro x ρ i
  change Fin 1 → BitVec k at ρ
  rw [Subsingleton.elim i 0,(single k).output]
  simp [sum,pad,addEncoding,xorEncoding,xorSum_two,Fin.sum_univ_two,BitVec.xor_assoc]

/-- The reuse of a single mask preserves robust PINI at every order. -/
theorem oneRandRobustA2B_isRobustPINI (k t : ℕ) :
    IsRobustPINI ((oneRandRobustA2B k).toGadget (regInterp (wordInterp k)))
      (oneRandRobustA2B k).glitchExt t :=
  (single k).secure t

/-- One row per possible address. Both output paths have depth two. -/
theorem oneRandRobustA2B_cost (k : ℕ) :
    (oneRandRobustA2B k).size = 14*2^k+2 ∧
    (oneRandRobustA2B k).regCount = 2*2^k+3 ∧
    latency (oneRandRobustA2B k) = 2 ∧ (oneRandRobustA2B k).randCount = 1 := by
  refine ⟨?_,(single k).regCount.trans (by ring),(single k).latency_eq,rfl⟩
  change 1+2^k*13+(2^k-1)+2 = _
  have : 0 < 2^k := Nat.pow_pos (by decide)
  omega

/-- Exact minimum over word circuits with explicit register marks at positive order. -/
theorem isLeast_randCount_isRobustPINI_a2b (k t : ℕ) (ht : 1 ≤ t) :
    IsLeast {w | ∃ c : RegConversion k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
      Implements (c.toGadget (regInterp (wordInterp k))) (addEncoding 2 (BitVec k))
        (xorEncoding 2 k) (fun s => s) ∧
      IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t ∧ c.randCount = w}
      (if k ≤ 1 then 0 else 1) := by
  split
  · let w := Registered.A2B.direct k
    refine ⟨⟨w.circuit,w.wellFormed,rfl,?_,w.secure t,rfl⟩,fun _ _ => Nat.zero_le _⟩
    intro x ρ i
    change Fin 0 → BitVec k at ρ
    rw [Subsingleton.elim i 0,w.output]
    simp [addEncoding,xorEncoding,xorSum_two,Fin.sum_univ_two,
      add_eq_xor_goubinU (x 0 0) (x 0 1) 0 (by omega),goubinU]
  · refine ⟨⟨oneRandRobustA2B k,(oneRandRobustA2B_valid k).1,rfl,
      oneRandRobustA2B_implements k,oneRandRobustA2B_isRobustPINI k t,rfl⟩,?_⟩
    rintro _ ⟨c,_,_,hi,hp,rfl⟩
    by_contra hw
    have : IsEmpty (Fin c.randCount) := Fin.isEmpty_iff.mpr (by omega)
    exact not_isPINI_a2b_of_subsingleton (by omega) hi
      ((hp.mono ht).isPINI (c.isExtension_glitchExt _))

end Masking.PINIMixed
