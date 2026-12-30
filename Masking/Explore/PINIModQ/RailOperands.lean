/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Small

/-!
# Register insertion in the one-word sum

The first sum of both nontrivial branches of `smallA2BQ` uses
`goubinA2BOneRandBody`. Its ninth gate combines two intermediate
words. A glitch probe there determines both stable operands, even
when registers separate all gates.
-/

@[expose] public section

namespace Masking.PINIModQ.Rail
open BCZ PINIMixed

variable {k : ℕ}

/-- Values of gates six and seven, numbered from zero, in the first sum. -/
def operands (x : Input k) (r : BitVec k) : BitVec k × BitVec k :=
  let a := x 0 0
  let b := x 0 1
  let t := r <<< 1
  ((r &&& (r ^^^ b)) ^^^ ((r ^^^ (t ^^^ a)) &&& b), t &&& a)

private theorem bits (hk : 2 ≤ k) (x : Input k) (r : BitVec k) :
    (operands x r).1.getLsbD 0 =
      (r.getLsbD 0 ^^ ((x 0 0).getLsbD 0 && (x 0 1).getLsbD 0)) ∧
    (operands x r).2.getLsbD 1 = (r.getLsbD 0 && (x 0 0).getLsbD 1) := by
  simp [operands,show 0 < k by omega,show 1 < k by omega]
  cases (x 0 0)[0] <;> cases (x 0 1)[0] <;> cases r[0] <;> rfl

private theorem missing (hk : 2 ≤ k) (B : Finset (Fin 2)) (h : B.card ≤ 1) :
    ∃ x y : Input k, AgreeOn (fun _ => B) x y ∧
      ∀ r, operands y r ≠ operands x (BitVec.allOnes k) := by
  let u := BitVec.allOnes k
  let x : Input k := fun _ => ![u,0]
  have v : u.getLsbD 0 = true := by simp [u,show 0 < k by omega]
  have w : u.getLsbD 1 = true := by simp [u,show 1 < k by omega]
  by_cases hb : 0 ∈ B
  · let y : Input k := fun _ => ![u,u]
    refine ⟨x,y,fun i j hj => ?_,fun r e => ?_⟩
    · rw [Finset.card_le_one.mp h j hj _ hb]
      rfl
    have a := bits hk y r
    rw [e] at a
    change (operands x u).1.getLsbD 0 = _ ∧ (operands x u).2.getLsbD 1 = _ at a
    rw [(bits hk x u).1,(bits hk x u).2] at a
    simp [x,y,v,w] at a
  · let y : Input k := fun _ => ![0,0]
    refine ⟨x,y,fun i j hj => ?_,fun r e => ?_⟩
    · fin_cases j
      · exact (hb hj).elim
      rfl
    have a := (bits hk y r).2
    rw [e] at a
    change (operands x u).2.getLsbD 1 = _ at a
    rw [(bits hk x u).2] at a
    simp [x,y,v,w] at a

/-- Exact width limit for a joint observation of the two operands. -/
theorem operands_iff (k : ℕ) :
    (∃ B : Finset (Fin 2), B.card ≤ 1 ∧
      Simulatable (operands (k := k)) (fun _ => B)) ↔ k ≤ 1 := by
  constructor
  · rintro ⟨B,h,hs⟩
    by_contra! hk
    obtain ⟨x,y,e,p⟩ := missing hk B h
    obtain ⟨f,hf⟩ := (hs x y e).exists_equiv
    exact p _ (hf _)
  · intro hk
    refine ⟨∅,by simp,?_⟩
    interval_cases k <;> decide

/-- The register circuit keeps a combinational gate with these two operands
on one common random port. Any other wires and delays are unrestricted. -/
def KeepsOperands (c : RegConversion k) : Prop :=
  ∃ (j : Fin c.size) (p : Fin c.randCount), c.isReg j = false ∧
    ∃ i l, ∀ (x : Input k) (r : Words c.randCount k),
      let val := fun a => (c.toGadget (regInterp (wordInterp k))).wire
        (some ((c.program.lines j).wires a)) x r
      (val i,val l) = operands x (r p)

/-- No amount of register insertion retaining that gate can give
order-one robust PINI at a width of two or more. -/
theorem KeepsOperands.excludes {c : RegConversion k} (h : KeepsOperands c) (hk : 2 ≤ k) :
    ¬ IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt 1 := by
  intro hp
  obtain ⟨j,p,hj,i,l,hv⟩ := h
  obtain ⟨B,hB,hs⟩ := (isRobustPINI_one_iff.mp hp).1 (some (.gate j))
  obtain ⟨x,y,e,ne⟩ := missing hk B hB
  obtain ⟨f,hf⟩ := (hs x y e).exists_equiv
  let r : Words c.randCount k := fun _ => BitVec.allOnes k
  have eq (a) :
      let w := some ((c.program.lines j).wires a)
      let g := c.toGadget (regInterp (wordInterp k))
      g.wire w y (f r) = g.wire w x r := by
    refine c.isExtension_glitchExt (regInterp (wordInterp k))
      (some ((c.program.lines j).wires a)) y x (f r) r (fun z hz => ?_) _ (Finset.mem_singleton_self _)
    have hz' : z ∈ c.glitchExt (some (.gate j)) := by
      rw [c.glitchExt_of_not_isReg j hj]
      exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hz⟩
    exact congrFun (hf r) ⟨z,hz'⟩
  apply ne (f r p)
  exact (hv y (f r)).symm.trans ((congrArg₂ Prod.mk (eq i) (eq l)).trans (hv x r))

end Masking.PINIModQ.Rail
