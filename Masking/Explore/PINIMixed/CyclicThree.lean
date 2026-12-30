/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.CyclicRows

/-!
# Three registers suffice for three shares at order one

The least register count equals the number of shares in both directions
at width two. A single cycle realizes both conversions.
-/

@[expose] public section

namespace Masking.PINIMixed
open Pipeline Cyclic RegisterCover Cslib.Circuits

namespace Pipeline.Cyclic

/-- A program that supplies the specified value and view at each row. -/
abbrev Rows := Step start 24 3 (fun b =>
  ∀ i, Pin b (fun u => result (u.1 0) u.2 i) 1 (view i))

variable (L : Rows)

/-- Select the three certified outputs. -/
abbrev realize : RegisteredConversion 3 2 :=
  MaskedCircuit.withRegs {
    inputCount := 6
    randCount := 3
    size := L.next.g
    program := L.next.prog
    src := stdSrc 1 3 3
    out := fun _ i => some (L.result i).w }

end Pipeline.Cyclic

/-- Three cyclic rows with exactly one register per row. -/
abbrev cyclicThree : RegisteredConversion 3 2 := realize layout

/-- The circuit uses all declared ports and marks its register instructions. -/
theorem cyclicThree_valid :
    cyclicThree.WellFormed ∧ cyclicThree.Complete ∧
    cyclicThree.isReg = isRegGate cyclicThree.program := by
  refine ⟨fun _ _ => rfl,?_,rfl⟩
  change Function.Surjective (stdSrc 1 3 3)
  rintro (ij | j)
  · obtain ⟨a,b⟩ := ij
    exact ⟨Fin.castAdd 3 (finProdFinEquiv (a,b)), by fin_cases a; fin_cases b <;> rfl⟩
  · exact ⟨Fin.natAdd (1*3) j, by fin_cases j <;> rfl⟩

namespace Pipeline.Cyclic

variable (L : Rows)

private theorem wire (u : Run) (w : Wire ctx.N L.next.g) :
    (gadget (realize L)).wire (some w) u.1 u.2 =
      L.next.prog.trace (regInterp (wordInterp 2)) (ctx.vec u) w := by
  have h : (realize L).inputVec u.1 u.2 = ctx.vec u := by
    funext i
    change Fin 6 at i
    fin_cases i <;> rfl
  exact congrArg (fun v => L.next.prog.trace (regInterp (wordInterp 2)) v w) h

/-- Each output is the corrected local word. -/
theorem output (x : Data 3 2 (Fin 1)) (r : Tape 2 3) :
    (gadget (realize L)).output x r 0 = result (x 0) r :=
  funext fun j => (wire L (x,r) (L.result j).w).trans ((L.result j).val (x,r))

private theorem cover (i : Fin 3) (w : Wire ctx.N L.next.g)
    (h : ∀ u v, view i u v → cone ctx L.next.prog w u v) :
    Simulatable ((gadget (realize L)).obs ((realize L).glitchExt (some w))) (fun _ => {i}) := by
  intro x y hx
  obtain ⟨e,he⟩ := couple i x y (hx 0 i (Finset.mem_singleton_self _))
  refine sameDist_of_equiv e fun r => funext fun z => Eq.symm ?_
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp z.2
  simp only [Gadget.obs_apply,← eq]
  exact (wire L (x,r) a).trans ((h _ _ (he r) a ha).trans (wire L (y,e r) a).symm)

/-- Matching two row views also fixes the remaining share. -/
theorem two_views {u v : Run} (a : view 0 u v) (b : view 2 u v) :
    u.1 0 1 = v.1 0 1 := by
  have hr : u.2 1 = v.2 1 := b.2.2.1
  have he : u.1 0 1 ^^^ u.2 1 = v.1 0 1 ^^^ v.2 1 := a.2.2.2
  rw [hr] at he
  simpa [BitVec.xor_assoc] using congrArg (· ^^^ v.2 1) he

private theorem impl :
    Implements (gadget (realize L)) (addEncoding 3 (BitVec 2)) (xorEncoding 3 2) id ∧
    Implements (gadget (realize L)) (xorEncoding 3 2) (addEncoding 3 (BitVec 2)) id := by
  constructor <;> intro x r i <;> rw [Subsingleton.elim i 0]
  · exact (congrArg xorSum (output L x r)).trans (correct (x 0) r).1
  · exact (congrArg (addEncoding 3 (BitVec 2)).decode (output L x r)).trans (correct (x 0) r).2

end Pipeline.Cyclic

/-- The cycle works in each direction for every assignment of the three masks. -/
theorem cyclicThree_implements :
    Implements (gadget cyclicThree) (addEncoding 3 (BitVec 2)) (xorEncoding 3 2) id ∧
    Implements (gadget cyclicThree) (xorEncoding 3 2) (addEncoding 3 (BitVec 2)) id :=
  Cyclic.impl layout

private theorem secure (L : Rows) :
    IsRobustPINI (gadget (realize L)) (realize L).glitchExt 1 := by
  apply isRobustPINI_one_iff.mpr
  constructor
  · rintro (_ | w)
    · refine ⟨∅,by simp,simulatable_of_pointwise fun x y _ r => funext fun z => ?_⟩
      have hz : z.val = none := Finset.mem_singleton.mp z.property
      simp only [Gadget.obs_apply,hz,MaskedCircuit.toGadget_wire_none]
    obtain ⟨i,h⟩ := L.next.cover w
    exact ⟨{i},by simp,Cyclic.cover L i w h⟩
  · intro i
    rw [Gadget.outWiresAt,Gadget.outWires,show (Finset.univ : Finset (Fin 1)) = {0} by decide,
      Finset.singleton_product_singleton,Finset.image_singleton,Finset.singleton_biUnion]
    exact Cyclic.cover L i (L.result i).w (L.result i).see

/-- Each internal or output probe has one simulatable row view. -/
theorem cyclicThree_isRobustPINI :
    IsRobustPINI (gadget cyclicThree) cyclicThree.glitchExt 1 :=
  secure layout

/-- The 24 gates include three registers at depth one. -/
theorem cyclicThree_cost :
    cyclicThree.size = 24 ∧ cyclicThree.regCount = 3 ∧ cyclicThree.randCount = 3 ∧
    cyclicThree.depth regCost = 1 := by
  refine ⟨layout.size,layout.count.trans ?_,rfl,le_antisymm ?_ ?_⟩
  · have h : start.regs = 0 := by
      simp [Block.regs,start]
      ext i
      exact i.elim0
    rw [h]
  · change weightedDepth layout.next.prog regCost ≤ 1
    apply Finset.sup_le
    exact fun j _ => layout.next.bound (.gate j)
  · exact one_le_depth_of_isRobustPINI cyclicThree cyclicThree_valid.2.2
      (by decide) (by decide) le_rfl (.inr cyclicThree_implements.1) cyclicThree_isRobustPINI

/-- Attainable register counts with explicit marks and robust PINI. -/
def conversionRegisters {n k : ℕ} (t : ℕ) (E F : Encoding n (BitVec k)) : Set ℕ :=
  {r | ∃ c : RegisteredConversion n k, c.WellFormed ∧ c.isReg = isRegGate c.program ∧
    Implements (gadget c) E F id ∧ IsRobustPINI (gadget c) c.glitchExt t ∧ c.regCount = r}

/-- At order one and width two the three-share lower bound is exact both ways. -/
theorem cyclicThree_minima :
    IsLeast (conversionRegisters 1 (addEncoding 3 (BitVec 2)) (xorEncoding 3 2)) 3 ∧
    IsLeast (conversionRegisters 1 (xorEncoding 3 2) (addEncoding 3 (BitVec 2))) 3 := by
  obtain ⟨v,_,m⟩ := cyclicThree_valid
  have p := cyclicThree_isRobustPINI
  have r := cyclicThree_cost.2.1
  constructor
  · refine ⟨⟨_,v,m,cyclicThree_implements.1,p,r⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact le_regCount_of_isRobustPINI_a2b c hm (by decide) le_rfl le_rfl hi hp
  · refine ⟨⟨_,v,m,cyclicThree_implements.2,p,r⟩,?_⟩
    rintro _ ⟨c,_,hm,hi,hp,rfl⟩
    exact le_regCount_of_isRobustPINI_b2a c hm (by decide) le_rfl le_rfl hi hp

end Masking.PINIMixed
