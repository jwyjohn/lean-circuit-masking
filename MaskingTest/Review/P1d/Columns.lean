/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Masking.Explore.PINILimits.Columns
import Masking.Explore.PINILimits.OverflowProof
import Masking.Explore.PINIJoined.Direct

/-! Attainment of the three-word column bound at width four. -/

namespace MaskingTest.Review.P1d

open Masking Masking.PINILimits Masking.PINIConv

private abbrev B := BitVec 4
private abbrev C := MaskedCircuit (wordSignature 4) (Fin 1) (Fin 1) 3 3

private def pads (v : BitVec 2) (r : B) : Fin 3 → BitVec 2 :=
  let x := r.setWidth 2
  let y := (r >>> 2).setWidth 2
  ![x,y,x ^^^ y ^^^ v]

private theorem decode : ∀ v r, xorSum (pads v r) = v := by decide +kernel

private theorem match_pads : ∀ (i : Fin 3) v w r, ∃ s, ∀ l, l ≠ i →
    pads w s l = pads v r l := by decide +kernel

private def extra : C where
  inputCount := 4
  randCount := 1
  size := 0
  program := .empty
  src := Fin.cases (.inr 0) (fun i => .inl (0,i))
  out _ i := some (.input i.succ)

private theorem extra_out (x : Fin 1 → Fin 3 → B) (r : Fin 1 → B) :
    (extra.toGadget (wordInterp 4)).output x r = x := by
  funext i j
  rw [Subsingleton.elim i 0]
  exact extra.toGadget_wire_input_share _ _ _ j.succ (0,j) (by simp [extra])

private theorem secure : IsPINI (extra.toGadget (wordInterp 4)) 2 := by
  let idx : Option (Cslib.Circuits.Wire 4 0) → Fin 3
    | some (.input i) => Fin.cases 0 id i
    | _ => 0
  refine isPINI_of_index_local _ idx ?_ ?_ 2
  · rintro (_ | i | j) x y h r
    · rfl
    · change Fin 4 at i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        have he := h 0
        change x 0 (Fin.cases 0 id i.succ) = y 0 (Fin.cases 0 id i.succ) at he
        simp only [Fin.cases_succ] at he
        exact ((congrFun (congrFun (extra_out x r) 0) i).trans he).trans
          (congrFun (congrFun (extra_out y r) 0) i).symm
    · exact j.elim0
  · intro _ j
    change Fin.cases 0 id j.succ = j
    simp

private theorem with_extra (c : C) (hw : c.WellFormed)
    (hp : IsPINI (c.toGadget (wordInterp 4)) 2) :
    WithColumns ((seqCircuit extra c hw).toGadget (wordInterp 4)) := by
  let e := seqRand (V := B) extra c
  let G := (seqCircuit extra c hw).toGadget (wordInterp 4)
  have out (x r j) : G.output x r 0 j = (c.toGadget (wordInterp 4)).output x (e r).1 0 j := by
    have he := seqMap_wire (c₁ := c) (c₂ := extra) (h := hw) (wordInterp 4) x r
      (.inr (extra.out 0 j))
    exact he.trans (congrFun (congrFun
      (extra_out ((c.toGadget (wordInterp 4)).output x (e r).1) (e r).2) 0) j)
  refine ⟨fun x r => pads (columns x) ((e r).2 (0 : Fin 1)),fun x r => decode _ _,?_⟩
  intro i x y h r
  let S := Finset.univ.erase i
  have hs : S.card ≤ 2 := by simp [S, Finset.card_erase_of_mem]
  obtain ⟨p,hp'⟩ := (simulatable_outputs_of_isPINI hp S hs (fun _ => x) (fun _ => y)
    (fun _ j hj => h j (Finset.mem_erase.mp hj).1)).exists_equiv
  obtain ⟨u,hu⟩ := match_pads i (columns x) (columns y) ((e r).2 (0 : Fin 1))
  let s := e.symm (p (e r).1,fun _ => u)
  have es : e s = (p (e r).1,fun _ => u) := e.apply_symm_apply _
  refine ⟨s,fun j hj => Prod.ext ?_ ?_⟩
  · change G.output (fun _ => y) s 0 j = G.output (fun _ => x) r 0 j
    refine (out _ s j).trans (Eq.trans ?_ (out _ r j).symm)
    rw [es]
    exact congrFun (hp' (e r).1) (0,⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩)
  · change pads (columns y) ((e s).2 (0 : Fin 1)) j = _
    rw [es]
    exact hu j hj

private theorem attainable {I O : Encoding 3 B} (c : C) (hw : c.WellFormed) (hl : c.Complete)
    (hc : Implements (c.toGadget (wordInterp 4)) I O id) (hp : IsPINI (c.toGadget (wordInterp 4)) 2)
    (h₂ : c.randCount = 2) :
    ∃ a : C, a.WellFormed ∧ a.Complete ∧ Implements (a.toGadget (wordInterp 4)) I O id ∧
      IsPINI (a.toGadget (wordInterp 4)) 2 ∧ WithColumns (a.toGadget (wordInterp 4)) ∧
      a.randCount = 3 := by
  have hi : Implements (extra.toGadget (wordInterp 4)) O O id :=
    fun x r i => congrArg (fun v => O.decode (v i)) (extra_out x r)
  have hr : ReadsRands extra := by
    intro q
    change Fin 1 at q
    rw [Subsingleton.elim q 0]
    exact ⟨(0 : Fin 4),rfl⟩
  refine ⟨seqCircuit extra c hw, seqCircuit_wellFormed _ _ _ (fun _ _ => rfl),
    PINIJoined.seqCircuit_complete _ _ _ hl, seqCircuit_implements (wordInterp 4) hi hc,
    seqCircuit_isPINI (wordInterp 4) hr secure hp, with_extra _ hw hp,?_⟩
  rw [seqCircuit_randCount,h₂]
  rfl

/-- Both directions attain the bound with one observable word for the auxiliary sharing. -/
theorem column_minimum (d : Bool) :
    let I := if d then addEncoding 3 B else xorEncoding 3 4
    let O := if d then xorEncoding 3 4 else addEncoding 3 B
    (¬ WithColumns ((cycleFour d).toGadget (wordInterp 4))) ∧
    IsLeast {m : ℕ | ∃ c : C, c.WellFormed ∧ c.Complete ∧
      Implements (c.toGadget (wordInterp 4)) I O id ∧ IsPINI (c.toGadget (wordInterp 4)) 2 ∧
      WithColumns (c.toGadget (wordInterp 4)) ∧ c.randCount = m} 3 := by
  intro I O
  have hc : Implements ((cycleFour d).toGadget (wordInterp 4)) I O id := by
    cases d
    · exact cycleFour_implements_b2a
    · exact cycleFour_implements_a2b
  have bound (c : C) (h : Implements (c.toGadget (wordInterp 4)) I O id)
      (hw : WithColumns (c.toGadget (wordInterp 4))) : 3 ≤ c.randCount := by
    apply three_le_randCount_of_columns (by decide) c hw
    cases d
    · exact Or.inr h
    · exact Or.inl h
  have hl : (cycleFour d).Complete := MaskedCircuit.complete_build 1 3 3 1 2 (Overflow.body d)
  refine ⟨fun h => (by decide : ¬ 3 ≤ 2) (bound _ hc h),
    ⟨attainable (cycleFour d) (cycleFour_wellFormed d) hl hc (cycleFour_isPINI d)
      (cycleFour_randCount d),?_⟩⟩
  rintro _ ⟨c,_,_,h,_,hw',rfl⟩
  exact bound c h hw'

end MaskingTest.Review.P1d
