/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RegisteredBit
public import Masking.Explore.PINIModQ.BlockBounds
public import Masking.Explore.PINIModQ.Stable

/-!
# Three trits in two-bit words

An equal pair of nonzero trits contributes the other nonzero trit.
A pair of opposite nonzero trits cancels. Two parallel products detect
the equal bits and the crossed bits. The first addition uses two shares.
The second addition uses three.
-/

@[expose] public section

namespace Masking.PINIModQ
open BCZ PINIConv PINIMixed PINIMixed.Pipeline

namespace Trit

/-- Interchange the two bits. -/
def swap (a : BitVec 2) := (a <<< 1) ^^^ (a >>> 1)

/-- Addition on the canonical trits 0, 1 and 2. -/
def plus (a b : BitVec 2) :=
  let c := a &&& swap b
  (a ^^^ b) ^^^ (swap (a &&& b) ^^^ (c ^^^ swap c))

/-- The value fits in two bits even at the wrap. -/
theorem plus_val : ∀ a b : BitVec 2, a.toNat < 3 → b.toNat < 3 →
    (plus a b).toNat = (a.toNat+b.toNat)%3 := by decide

private theorem triple (v : Words 3 2) (hv : ResidueShares 3 v) :
    (plus (plus (v 0) (v 1)) (v 2)).toNat = (∑ j, (v j).toNat) % 3 := by
  have l := plus_val _ _ (hv 0) (hv 1)
  have lt : (plus (v 0) (v 1)).toNat < 3 := by rw [l]; omega
  rw [plus_val _ _ lt (hv 2),l,Nat.mod_add_mod]
  simp [Fin.sum_univ_succ,add_assoc]

/-- The bit permutation acts on each share. -/
def flip (n : ℕ) : Op n 2 1 1 (fun x _ => swap (x 0)) (3*n) 0 0 0 :=
  (((Box.shift n 2 (0 : Fin 1) 1).pair (RegBit.extract n 2)).seq (Box.xor n 2)).change
    (fun _ _ => rfl) (by ring) rfl rfl rfl

/-- Two products in parallel and the linear terms of ternary addition. -/
def adder (n : ℕ) :
    Op n 2 2 1 (fun x _ => plus (x 0) (x 1))
      (2*(n*(5+9*(n-1)))+15*n) (2*(n*(3+4*(n-1)))+2*n) (2*Product.pairs n) 2 := by
  let p := Box.product n 2
  let id1 := Box.delay n 2 (0 : Fin 1) 0
  let rev := (Box.delay n 2 (1 : Fin 2) 0).seq (flip n)
  let crossed := ((Box.delay n 2 (0 : Fin 2) 0).pair rev).seq p
  let both : Op n 2 1 1 (fun x _ => x 0 ^^^ swap (x 0)) (n*0+3*n+n) (n*0+0+0) 0 0 :=
    (id1.pair (flip n)).seq (Box.xor n 2)
  let correction := ((p.seq (flip n)).pair (crossed.seq both)).seq (Box.xor n 2)
  let linear := (Box.xor n 2).seq (Box.delay n 2 (0 : Fin 1) 2)
  exact ((linear.pair correction).seq (Box.xor n 2)).change (fun _ _ => rfl)
    (by ring) (by ring) (by ring) rfl

/-- Add the trits held by adjacent share intervals. -/
def merge (l r : ℕ) :
    Box (l+r) 2 1 1 (fun x _ => plus (Merge.halves l r x 0) (Merge.halves l r x 1))
      (2*((l+r)*(5+9*(l+r-1)))+16*(l+r)) (2*((l+r)*(3+4*(l+r-1)))+2*(l+r))
      (2*Product.pairs (l+r)) 2 := by
  let pad : Box (l+r) 2 1 2 (Merge.halves l r) (l+r) 0 0 0 :=
    ⟨Merge.expand _ 2 l,fun x _ i => Merge.decode x i,rfl,rfl,rfl,rfl⟩
  exact (pad.seq (adder (l+r))).change (fun _ _ => rfl) (by ring) (zero_add _) (zero_add _) rfl

/-- The pair can run next to the delay even for a saturated request. -/
theorem first_refl : (merge 1 1).stage.Reflexive := by
  repeat' first
    | apply Stage.seq_refl
    | apply Stage.fork_refl
    | exact fun _ _ _ => trivial
    | exact Product.model_refl _ _
    | rfl

/-- Run a pair merge beside the third input and merge their results. -/
def assemble (L : Box 2 2 1 1
    (fun x _ => plus (Merge.halves 1 1 x 0) (Merge.halves 1 1 x 1)) 88 32 2 2)
    (hl : L.stage.Reflexive)
    (B : Box 3 2 1 1
      (fun x _ => plus (Merge.halves 2 1 x 0) (Merge.halves 2 1 x 1)) 186 72 6 2) :
    Box 3 2 1 1
    (fun x _ => plus (plus (x 0 0) (x 0 1)) (x 0 2)) 276 106 8 4 := by
  let R := Box.delay 1 2 (0 : Fin 1) 2
  let A := L.stage.adjacent R.stage hl (fun _ _ _ => trivial) (L.depth.trans R.depth.symm)
  refine ⟨A.seq B.stage,?_,?_,?_,?_,?_⟩
  · intro x a i
    let u := splitTape A.r B.stage.r a
    let s := splitTape L.stage.r R.stage.r u.1
    refine (B.correct (A.run x u.1) u.2 i).trans ?_
    simp only [A,Merge.halves, Matrix.cons_val_zero, Matrix.cons_val_one,
      Stage.adjacent, Stage.adjacentModel, Fin.append_left, Fin.append_right]
    have l := L.correct (Stage.restrict (Fin.castAdd 1) x) s.1 0
    have r := R.correct (Stage.restrict (Fin.natAdd 2) x) s.2 0
    refine (congrArg₂ plus l r).trans ?_
    simp [Merge.halves,dec,Stage.restrict,xorSum_succ]
  · change L.stage.g + R.stage.g + B.stage.g = _
    rw [L.gates,R.gates,B.gates]
  · change L.stage.q + R.stage.q + B.stage.q = _
    rw [L.regs,R.regs,B.regs]
  · change L.stage.r + R.stage.r + B.stage.r = _
    rw [L.words,R.words,B.words]
  · change L.stage.d + B.stage.d = _
    rw [L.depth,B.depth]

/-- The two-bit ternary conversion with a delay for the unpaired share. -/
@[irreducible] def three : Box 3 2 1 1
    (fun x _ => plus (plus (x 0 0) (x 0 1)) (x 0 2)) 276 106 8 4 :=
  assemble (merge 1 1) first_refl (merge 2 1)

end Trit

/-- One circuit for three trits on two-bit wires. -/
def threeTrits : Rec.Circuit 3 2 := stable Trit.three.stage.circuit

private theorem cert (t : ℕ) (B : Box 3 2 1 1
    (fun x _ => Trit.plus (Trit.plus (x 0 0) (x 0 1)) (x 0 2)) 276 106 8 4) :
    let c := stable B.stage.circuit
    c.WellFormed ∧ c.Complete ∧ CorrectA2BQ 3 (c.toGadget (wordInterp 2)) ∧
      IsPINI (c.toGadget (wordInterp 2)) t ∧ c.size = 276 ∧ c.randCount = 8 := by
  obtain ⟨wf,cp⟩ := B.stage.valid
  obtain ⟨g,_,w,_⟩ := B.cost (by decide) (by decide)
  refine ⟨wf,cp,?_,stable_isPINI _ (B.stage.secure t),g,w⟩
  rw [stable_gadget]
  intro x r hx
  have h := (congrArg xorSum (B.stage.output x r 0)).trans (B.correct x r 0)
  exact (congrArg BitVec.toNat h).trans (Trit.triple _ hx)

/-- Every canonical triple gives its remainder on every tape.
The circuit has eight random words and satisfies PINI at each order. -/
theorem threeTrits_spec (t : ℕ) :
    threeTrits.WellFormed ∧ threeTrits.Complete ∧
      CorrectA2BQ 3 (threeTrits.toGadget (wordInterp 2)) ∧
      IsPINI (threeTrits.toGadget (wordInterp 2)) t ∧
      threeTrits.size = 276 ∧ threeTrits.randCount = 8 :=
  cert t Trit.three

/-- At order two the minimum number of two-bit words for three trits
lies between two and eight, inclusive. -/
theorem three_trit_interval :
    ∃ w, IsLeast (wordCostsQ 2 2 3 2) w ∧ 2 ≤ w ∧ w ≤ 8 := by
  classical
  obtain ⟨wf,_,hc,hs,_,hw⟩ := threeTrits_spec 2
  have upper : 8 ∈ wordCostsQ 2 2 3 2 := ⟨_,wf,hc,hs,hw⟩
  have ne : ∃ w, w ∈ wordCostsQ 2 2 3 2 := ⟨_,upper⟩
  refine ⟨Nat.find ne, ⟨Nat.find_spec ne,fun _ h => Nat.find_min' ne h⟩,?_,Nat.find_min' ne upper⟩
  obtain ⟨c,_,v,s,e⟩ := Nat.find_spec ne
  have lo := blocks_bits_of_isPINI_a2bQ (m := 2) (by decide) (by decide)
    (by decide) (by decide) c v s
  rw [show blockBits 3 = 2 by decide, e] at lo
  omega

end Masking.PINIModQ
