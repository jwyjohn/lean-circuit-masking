/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.RegisterCover

/-!
# At least one register per share for nontrivial conversions

The conversion bounds use n,k ≥ 2, correct decoding, matching marks
and robust PINI for the circuit's own glitch extension at positive order.

If all register values ignore an index j on each fixed tape, changing
that share can affect only output j. Couple its entire cone for a change
of a different input i. The same coupling works at both values of j.
This gives a rectangle identity on every output coordinate.
-/

@[expose] public section

namespace Masking.PINIMixed
open Cslib.Circuits
variable {n k t : ℕ} (c : RegisteredConversion n k)

namespace RegisterCover

private def view (j : Fin n) := ((gadget c).outWiresAt {j}).biUnion c.glitchExt

private theorem in_view (j : Fin n) :
    c.glitchExt ((gadget c).out 0 j) ⊆ view c j :=
  fun _ hw => Finset.mem_biUnion.mpr ⟨_,(gadget c).out_mem_outWires
    (Finset.mem_product.mpr ⟨Finset.mem_univ 0,by simp⟩),hw⟩

variable [Nontrivial (BitVec k)]

private theorem fixed (hp : IsRobustPINI (gadget c) c.glitchExt 1) (j : Fin n)
    {x y : Pipeline.Data n k (Fin 1)} {r : Pipeline.Tape k c.randCount}
    (he : AgreeOn (fun _ => {j}) x y) (hr : Same c x y r) :
    (gadget c).output x r 0 j = (gadget c).output y r 0 j := by
  refine c.isExtension_glitchExt (regInterp (wordInterp k)) ((gadget c).out 0 j)
    x y r r (fun w hw => ?_) _ (Finset.mem_singleton_self _)
  rcases w with _ | (i | a)
  · rfl
  · exact raw c ((isRobustPINI_one_iff.mp hp).2 j) (in_view c j hw) he r
  · exact hr a (marked c hw)

private theorem transfer (hp : IsRobustPINI (gadget c) c.glitchExt 1) (j : Fin n)
    {x y u v : Pipeline.Data n k (Fin 1)} {r s : Pipeline.Tape k c.randCount}
    (he : AgreeOn (fun _ => {j}) u v)
    (obs : (gadget c).obs (view c j) x r = (gadget c).obs (view c j) y s)
    (hx : Same c x u r) (hy : Same c y v s) :
    (gadget c).output u r 0 j = (gadget c).output v s 0 j := by
  refine c.isExtension_glitchExt (regInterp (wordInterp k)) ((gadget c).out 0 j)
    u v r s (fun w hw => ?_) _ (Finset.mem_singleton_self _)
  have eq : (gadget c).wire w x r = (gadget c).wire w y s := congrFun obs ⟨w,in_view c j hw⟩
  rcases w with _ | (i | a)
  · rfl
  · cases e : c.src i with
    | inl p =>
      have hu := raw c ((isRobustPINI_one_iff.mp hp).2 j) (in_view c j hw) he r
      exact hu.trans ((c.toGadget_wire_input_share _ _ _ _ p e).trans
        (c.toGadget_wire_input_share _ _ _ _ p e).symm)
    | inr q =>
      have w (z : Pipeline.Data n k (Fin 1)) (t : Pipeline.Tape k c.randCount) :
          (gadget c).wire (some (.input i)) z t = t q := c.toGadget_wire_input_rand _ _ _ _ q e
      rw [w,w] at eq ⊢
      exact eq
  · exact (hx a (marked c hw)).symm.trans (eq.trans (hy a (marked c hw)))

/-- For nontrivial words, matching marks and order-one robust PINI on the
actual cones, fewer registers than n ≥ 2 shares force the same two tapes
to give the rectangle identity at every output. -/
theorem rectangle (hm : c.isReg = isRegGate c.program) (hn : 2 ≤ n) (h : c.regCount < n)
    (hp : IsRobustPINI (gadget c) c.glitchExt 1)
    (op : BitVec k → BitVec k → BitVec k) (comm : ∀ a b, op a b = op b a) :
    ∃ i j : Fin n, i ≠ j ∧ ∃ r s : Pipeline.Tape k c.randCount, ∀ l,
      op ((gadget c).output (twoWords i j 1 1) s 0 l) ((gadget c).output (twoWords i j 0 0) r 0 l) =
      op ((gadget c).output (twoWords i j 1 0) s 0 l) ((gadget c).output (twoWords i j 0 1) r 0 l) := by
  obtain ⟨S,hs,matchReg⟩ := cover c hm hp
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by
    rw [Finset.card_compl,Fintype.card_fin]; omega)
  have hj' := Finset.mem_compl.mp hj
  let : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp [Fin.ext_iff]⟩⟩
  obtain ⟨i,ne⟩ := exists_ne j
  let X := fun a b : BitVec k => twoWords i j a b
  have reg (a b b' : BitVec k) (r : Pipeline.Tape k c.randCount) :
      Same c (X a b) (X a b') r := by
    refine matchReg _ _ _ (fun _ l hl => ?_)
    have hlj : l ≠ j := fun e => hj' (e ▸ hl)
    simp [X,twoWords,hlj]
  have agree (b) : AgreeOn (fun _ => {j}) (X 0 b) (X 1 b) := by
    intro _ l hl
    rw [Finset.mem_singleton.mp hl]
    simp [X,twoWords,ne.symm]
  obtain ⟨e,he⟩ := (((isRobustPINI_one_iff.mp hp).2 j) _ _ (agree 0)).exists_equiv
  let r : Pipeline.Tape k c.randCount := fun _ => 0
  have eq (b : BitVec k) :
      (gadget c).output (X 0 b) r 0 j = (gadget c).output (X 1 b) (e r) 0 j :=
    transfer c hp j (agree b) (he r).symm (reg 0 0 b r) (reg 1 0 b (e r))
  refine ⟨i,j,ne,r,e r,fun l => ?_⟩
  by_cases hl : l = j
  · subst l
    exact (congrArg₂ op (eq 1).symm (eq 0)).trans (comm _ _)
  have row (a b b' : BitVec k) (u : Pipeline.Tape k c.randCount) :
      (gadget c).output (X a b) u 0 l = (gadget c).output (X a b') u 0 l := by
    refine fixed c hp l ?_ (reg a b b' u)
    intro _ z hz
    rw [Finset.mem_singleton.mp hz]
    simp [X,twoWords,hl]
  exact congrArg₂ op (row _ _ _ _) (row _ _ _ _)

end RegisterCover
open RegisterCover

/-- For n,k ≥ 2, correct B2A with matching marks and robust PINI for
`c.glitchExt` at t ≥ 1 needs at least n registers. -/
theorem le_regCount_of_isRobustPINI_b2a
    (hm : c.isReg = isRegGate c.program) (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hi : Implements (gadget c) (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s))
    (hp : IsRobustPINI (gadget c) c.glitchExt t) : n ≤ c.regCount := by
  by_contra! h
  let : Nontrivial (BitVec k) := ⟨⟨_,_,one_add_one_ne_zero hk⟩⟩
  obtain ⟨i,j,ne,r,s,e⟩ := rectangle c hm hn h (hp.mono ht) (· + ·) add_comm
  have hd (a b : BitVec k) (u : Pipeline.Tape k c.randCount) :
      ∑ l, (gadget c).output (twoWords i j a b) u 0 l = a ^^^ b :=
    (hi _ _ 0).trans (twoWords_xor ne a b)
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => e l)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hd,hd,hd,hd] at he
  exact one_add_one_ne_zero hk (by simpa using he.symm)

/-- For n,k ≥ 2, correct A2B with matching marks and robust PINI for
`c.glitchExt` at t ≥ 1 needs at least n registers. -/
theorem le_regCount_of_isRobustPINI_a2b
    (hm : c.isReg = isRegGate c.program) (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hi : Implements (gadget c) (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s))
    (hp : IsRobustPINI (gadget c) c.glitchExt t) : n ≤ c.regCount := by
  by_contra! h
  let : Nontrivial (BitVec k) := ⟨⟨_,_,one_add_one_ne_zero hk⟩⟩
  obtain ⟨i,j,ne,r,s,e⟩ := rectangle c hm hn h (hp.mono ht) (· ^^^ ·) BitVec.xor_comm
  have hd (a b : BitVec k) (u : Pipeline.Tape k c.randCount) :
      xorSum ((gadget c).output (twoWords i j a b) u 0) = a+b :=
    (hi _ _ 0).trans (twoWords_sum ne a b)
  have he := congrArg xorSum (funext e)
  rw [xorSum_xor,xorSum_xor,hd,hd,hd,hd] at he
  exact one_add_one_ne_zero hk (by simpa using he)

/-- For n,k ≥ 2, correctness in either direction, matching marks and
robust PINI for `c.glitchExt` at t ≥ 1 imply at least one register stage. -/
theorem one_le_depth_of_isRobustPINI
    (hm : c.isReg = isRegGate c.program) (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hi : Implements (gadget c) (xorEncoding n k) (addEncoding n (BitVec k)) (fun s => s) ∨
      Implements (gadget c) (addEncoding n (BitVec k)) (xorEncoding n k) (fun s => s))
    (hp : IsRobustPINI (gadget c) c.glitchExt t) : 1 ≤ c.depth regCost := by
  have h : n ≤ c.regCount := hi.elim
    (fun e => le_regCount_of_isRobustPINI_b2a c hm hn hk ht e hp)
    (fun e => le_regCount_of_isRobustPINI_a2b c hm hn hk ht e hp)
  have h1 : 0 < c.regCount := by omega
  rw [RegisterCircuit.regCount,hm] at h1
  obtain ⟨i,hi⟩ := Finset.card_pos.mp h1
  have he := (Finset.mem_filter.mp hi).2
  rw [isRegGate_eq] at he
  refine le_trans ?_ (Finset.le_sup (f := gateDepths c.program regCost) (Finset.mem_univ i))
  rw [gateDepths,← Program.lines_eval]
  have hc : regCost (c.program.lines i).op = 1 := ite_eq_left he
  exact hc.ge.trans (Nat.le_add_left _ _)

end Masking.PINIMixed
