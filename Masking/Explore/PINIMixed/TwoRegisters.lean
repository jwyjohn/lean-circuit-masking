/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Latency

/-!
# Two registers are necessary for two-share conversions

A correct two-share conversion at width `k ≥ 2` with robust PINI at
order `t ≥ 1` and `c.isReg = isRegGate c.program` needs at least two
registers. With a sole register, program order restricts its input
cone to primary inputs. Simulation of that cone restricts the share
inputs to at most one index. Couple the opposite output for two values
of that share. The same tapes match it after changing the other share.
The resulting rectangle contradicts either conversion identity.
-/

@[expose] public section

namespace Masking.PINIMixed

open Cslib.Circuits
namespace TwoRegisters

variable {σ : Signature.{0}} {n g k : ℕ}

/-- Every gate in a glitch cone is a register. -/
theorem marked (p : Program σ n g) (m : Fin g → Bool) (w : Wire n g)
    (j : Fin g) (h : .gate j ∈ glitchWire p m w) : m j = true := by
  induction p with
  | empty => exact j.elim0
  | gate p l ih =>
    have old (u : Wire n _) (hu : .gate j ∈ glitchWire (p.gate l) m u.castSucc) :
        m j = true := by
      rw [glitchWire_castSucc] at hu
      obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hu
      cases a with
      | input i => cases e
      | gate i =>
        cases e
        exact ih _ _ _ ha
    cases w with
    | input a => cases Finset.mem_singleton.mp h
    | gate i =>
      cases i using Fin.lastCases with
      | cast i => exact old (.gate i) h
      | last =>
        rw [glitchWire_gate,glitchCone_last] at h
        split at h
        · cases Finset.mem_singleton.mp h
          assumption
        · obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
          exact old (l.wires a) (by rw [glitchWire_castSucc]; exact ha)

/-- The input cone of the sole register consists of primary inputs. -/
theorem primary (p : Program σ n g) (m : Fin g → Bool) (j : Fin g)
    (h : ∀ i, m i = true → i = j) (a : Fin (σ.Arity (p.lines j).op)) (w : Wire n g)
    (hw : w ∈ glitchWire p m ((p.lines j).wires a)) :
    ∃ i, w = .input i := by
  induction p with
  | empty => exact j.elim0
  | gate p l ih =>
    cases j using Fin.lastCases with
    | last =>
      revert a w
      rw [Program.lines_gate_last]
      intro w a hw
      change w ∈ glitchWire _ _ (l.wires a).castSucc at hw
      rw [glitchWire_castSucc] at hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      have no (i : Fin _) : m i.castSucc = false :=
        Bool.eq_false_iff.mpr (fun he => Fin.castSucc_ne_last i (h _ he))
      obtain ⟨i,rfl⟩ := mem_glitchWire_of_no_reg p _ no hv
      exact ⟨i,rfl⟩
    | cast j =>
      revert a w
      rw [Program.lines_gate_castSucc]
      intro w a hw
      change w ∈ glitchWire _ _ ((p.lines j).wires a).castSucc at hw
      rw [glitchWire_castSucc] at hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨i,rfl⟩ := ih (fun i => m i.castSucc) j
        (fun i he => Fin.castSucc_injective _ (h _ he)) _ _ hv
      exact ⟨i,rfl⟩

variable (c : RegConversion k)

/-- Stable word gadget of the circuit. -/
abbrev G := c.toGadget (regInterp (wordInterp k))

/-- The extended probe on one output. -/
def atOut (j : Fin 2) := ((G c).outWiresAt {j}).biUnion c.glitchExt

private theorem inOut (j : Fin 2) :
    c.glitchExt ((G c).out 0 j) ⊆ atOut c j := by
  intro w hw
  exact Finset.mem_biUnion.mpr ⟨_,(G c).out_mem_outWires
    (Finset.mem_product.mpr ⟨Finset.mem_univ 0,by simp⟩),hw⟩

private theorem reg_in {w} {i : Fin c.size} (h : some (.gate i) ∈ c.glitchExt w) :
    c.isReg i = true := by
  cases w with
  | none => cases Finset.mem_singleton.mp h
  | some v =>
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp h
    cases e
    exact marked _ _ _ _ hu

variable [Nontrivial (BitVec k)]

private theorem raw {Q} {B : Finset (Fin 2)}
    (hs : Simulatable ((G c).obs Q) (fun _ => B)) {i : Fin c.inputCount}
    (hi : some (.input i) ∈ Q) {x y : Fin 1 → Fin 2 → BitVec k}
    (he : AgreeOn (fun _ => B) x y) (r : Fin c.randCount → BitVec k) :
    (G c).wire (some (.input i)) x r = (G c).wire (some (.input i)) y r := by
  cases e : c.src i with
  | inl p =>
    have hp := Simulatable.mem_of_input (c.isInputMap_inputSrc (regInterp (wordInterp k)))
      hs hi (show c.inputSrc (some (.input i)) = some (p.1,p.2) by
        simp [RegisterCircuit.inputSrc,e])
    exact (c.toGadget_wire_input_share _ _ _ _ p e).trans
      ((he p.1 p.2 hp).trans (c.toGadget_wire_input_share _ _ _ _ p e).symm)
  | inr q =>
    exact (c.toGadget_wire_input_rand _ _ _ _ q e).trans
      (c.toGadget_wire_input_rand _ _ _ _ q e).symm

/-- With explicit marks and robust PINI at order one, a sole register
depends on at most one input share and the tape. -/
theorem localReg (hm : c.isReg = isRegGate c.program) (h : c.regCount = 1)
    (hp : IsRobustPINI (G c) c.glitchExt 1) :
    ∃ i : Fin 2, ∀ j, c.isReg j = true → ∀ x y r,
      AgreeOn (fun _ => {i}) x y →
      (G c).wire (some (.gate j)) x r = (G c).wire (some (.gate j)) y r := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
  have uniq (l) : c.isReg l = true ↔ l = j := by
    have := Finset.ext_iff.mp hj l
    simpa using this
  obtain ⟨a,ha⟩ := c.toMaskedCircuit.withRegs_register (wordInterp k) j
    ((congrFun hm j).symm.trans ((uniq j).mpr rfl))
  let w := (c.program.lines j).wires a
  obtain ⟨B,hB,hs⟩ := (isRobustPINI_one_iff.mp hp).1 (some w)
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, ∀ l ∈ B, l = i := by
    by_cases e : B.Nonempty
    · obtain ⟨i,hi⟩ := e
      exact ⟨i,fun l hl => Finset.card_le_one.mp hB l hl i hi⟩
    · exact ⟨0,fun l hl => (e ⟨l,hl⟩).elim⟩
  refine ⟨i,fun l hl x y r he => ?_⟩
  rw [(uniq l).mp hl]
  refine (ha x r).trans (Eq.trans ?_ (ha y r).symm)
  refine c.isExtension_glitchExt (regInterp (wordInterp k)) (some w) x y r r
    (fun z hz => ?_) _ (Finset.mem_singleton_self _)
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨l,rfl⟩ := primary c.program c.isReg j (fun l => (uniq l).mp) a v hv
  exact raw c hs (Finset.mem_image_of_mem some hv)
    (fun a l hl => he a l (Finset.mem_singleton.mpr (hi l hl))) r

private theorem fixed (j : Fin 2) (hp : IsRobustPINI (G c) c.glitchExt 1)
    {x y : Fin 1 → Fin 2 → BitVec k} (he : AgreeOn (fun _ => {j}) x y)
    (r : Fin c.randCount → BitVec k)
    (hr : ∀ a, c.isReg a = true → (G c).wire (some (.gate a)) x r =
      (G c).wire (some (.gate a)) y r) :
    (G c).output x r 0 j = (G c).output y r 0 j := by
  refine c.isExtension_glitchExt (regInterp (wordInterp k)) ((G c).out 0 j)
    x y r r (fun w hw => ?_) _ (Finset.mem_singleton_self _)
  rcases w with _ | (i | a)
  · rfl
  · exact raw c ((isRobustPINI_one_iff.mp hp).2 j) (inOut c j hw) he r
  · exact hr a (reg_in c hw)

private theorem transfer (j : Fin 2) (hp : IsRobustPINI (G c) c.glitchExt 1)
    {x y x' y' : Fin 1 → Fin 2 → BitVec k} {r s : Fin c.randCount → BitVec k}
    (he : AgreeOn (fun _ => {j}) x' y')
    (matchObs : (G c).obs (atOut c j) x r = (G c).obs (atOut c j) y s)
    (hr : ∀ a, c.isReg a = true →
      (G c).wire (some (.gate a)) x r = (G c).wire (some (.gate a)) x' r ∧
      (G c).wire (some (.gate a)) y s = (G c).wire (some (.gate a)) y' s) :
    (G c).output x' r 0 j = (G c).output y' s 0 j := by
  refine c.isExtension_glitchExt (regInterp (wordInterp k)) ((G c).out 0 j)
    x' y' r s (fun w hw => ?_) _ (Finset.mem_singleton_self _)
  have eq : (G c).wire w x r = (G c).wire w y s := congrFun matchObs ⟨w,inOut c j hw⟩
  rcases w with _ | (i | a)
  · rfl
  · cases e : c.src i with
    | inl p =>
      have ht := raw c ((isRobustPINI_one_iff.mp hp).2 j) (inOut c j hw) he r
      exact ht.trans ((c.toGadget_wire_input_share _ _ _ _ p e).trans
        (c.toGadget_wire_input_share _ _ _ _ p e).symm)
    | inr q =>
      have p (u : Fin 1 → Fin 2 → BitVec k) (a : Fin c.randCount → BitVec k) :
          (G c).wire (some (.input i)) u a = a q := c.toGadget_wire_input_rand _ _ _ _ q e
      rw [p,p] at eq ⊢
      exact eq
  · obtain ⟨hx,hy⟩ := hr a (reg_in c hw)
    exact hx.symm.trans (eq.trans hy)

/-- With one explicit register and robust PINI at order one, each
commutative combination of shares satisfies a rectangle identity. -/
theorem rectangle (hm : c.isReg = isRegGate c.program) (h : c.regCount = 1)
    (hp : IsRobustPINI (G c) c.glitchExt 1)
    (op : BitVec k → BitVec k → BitVec k) (comm : ∀ a b, op a b = op b a) :
    ∃ i j : Fin 2, i ≠ j ∧ ∃ r s : Fin c.randCount → BitVec k, ∀ l,
      op ((G c).output (twoWords i j 1 1) s 0 l) ((G c).output (twoWords i j 0 0) r 0 l) =
      op ((G c).output (twoWords i j 1 0) s 0 l) ((G c).output (twoWords i j 0 1) r 0 l) := by
  obtain ⟨i,hr⟩ := localReg c hm h hp
  obtain ⟨j,ne⟩ := exists_ne i
  let X := fun a b : BitVec k => twoWords i j a b
  have fst (a b b') : AgreeOn (fun _ => {i}) (X a b) (X a b') := by
    intro _ l hl
    rw [Finset.mem_singleton.mp hl]
    simp [X,twoWords]
  have snd (b) : AgreeOn (fun _ => {j}) (X 0 b) (X 1 b) := by
    intro _ l hl
    rw [Finset.mem_singleton.mp hl]
    simp [X,twoWords,ne]
  have hs := (isRobustPINI_one_iff.mp hp).2 j
  obtain ⟨e,he⟩ := (hs _ _ (snd 0)).exists_equiv
  let r : Fin c.randCount → BitVec k := fun _ => 0
  have eq (b : BitVec k) : (G c).output (X 0 b) r 0 j = (G c).output (X 1 b) (e r) 0 j :=
    transfer c j hp (snd b) (he r).symm (fun a ha =>
      ⟨hr a ha _ _ _ (fst 0 0 b),hr a ha _ _ _ (fst 1 0 b)⟩)
  have row (a b b' : BitVec k) (t : Fin c.randCount → BitVec k) :
      (G c).output (X a b) t 0 i = (G c).output (X a b') t 0 i :=
    fixed c i hp (fst a b b') t (fun l hl => hr l hl _ _ _ (fst a b b'))
  refine ⟨i,j,ne.symm,r,e r,fun l => ?_⟩
  by_cases hli : l = i
  · subst l
    exact congrArg₂ op (row _ _ _ _) (row _ _ _ _)
  · have hlj : l = j := by omega
    subst l
    exact (congrArg₂ op (eq 1).symm (eq 0)).trans (comm _ _)

end TwoRegisters

open TwoRegisters

/-- Every explicit two-share robust B2A of positive order needs at least two registers
at widths of at least two bits. -/
theorem two_le_regCount_of_isRobustPINI_b2a {k t : ℕ} (c : RegConversion k)
    (hm : c.isReg = isRegGate c.program) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hi : Implements (c.toGadget (regInterp (wordInterp k))) (xorEncoding 2 k)
      (addEncoding 2 (BitVec k)) (fun s => s))
    (hp : IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) :
    2 ≤ c.regCount := by
  by_contra! h
  have := one_le_regCount_of_isRobustPINI_b2a c _ le_rfl hk hi (hp.mono ht)
  let : Nontrivial (BitVec k) := ⟨⟨_,_,one_add_one_ne_zero hk⟩⟩
  obtain ⟨i,j,ne,r,s,e⟩ := rectangle c hm (by omega) (hp.mono ht) (· + ·) add_comm
  have hd (a b : BitVec k) (u : Fin c.randCount → BitVec k) :
      ∑ l, (G c).output (twoWords i j a b) u 0 l = a ^^^ b :=
    (hi _ _ 0).trans (twoWords_xor ne a b)
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => e l)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hd,hd,hd,hd] at he
  exact one_add_one_ne_zero hk (by simpa using he.symm)

/-- Every explicit two-share robust A2B of positive order needs at least two registers
at widths of at least two bits. -/
theorem two_le_regCount_of_isRobustPINI_a2b {k t : ℕ} (c : RegConversion k)
    (hm : c.isReg = isRegGate c.program) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hi : Implements (c.toGadget (regInterp (wordInterp k))) (addEncoding 2 (BitVec k))
      (xorEncoding 2 k) (fun s => s))
    (hp : IsRobustPINI (c.toGadget (regInterp (wordInterp k))) c.glitchExt t) :
    2 ≤ c.regCount := by
  by_contra! h
  have := one_le_regCount_of_isRobustPINI_a2b c _ le_rfl hk hi (hp.mono ht)
  let : Nontrivial (BitVec k) := ⟨⟨_,_,one_add_one_ne_zero hk⟩⟩
  obtain ⟨i,j,ne,r,s,e⟩ := rectangle c hm (by omega) (hp.mono ht) (· ^^^ ·) BitVec.xor_comm
  have hd (a b : BitVec k) (u : Fin c.randCount → BitVec k) :
      xorSum ((G c).output (twoWords i j a b) u 0) = a+b :=
    (hi _ _ 0).trans (twoWords_sum ne a b)
  have he := congrArg xorSum (funext e)
  rw [xorSum_xor,xorSum_xor,hd,hd,hd,hd] at he
  exact one_add_one_ne_zero hk (by simpa using he)

end Masking.PINIMixed
