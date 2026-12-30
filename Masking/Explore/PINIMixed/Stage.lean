/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Pipeline

/-!
# Stages of a register circuit

Each label can follow the input cones at one index. The simulator must include
that index in its request. The builder takes certified data at depth
`d` and tape words at depth zero. It requires `d + M.d ≤ C.limit` and
a safety certificate for each label. The top level starts at zero.
`valid` and `output` hold for any output type. `secure` uses a finite
output type. `cost` uses a nonempty output type and `n = 0 → F.g = 0`.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline

open Cslib.Circuits

/-- Several sharings of the same width and share count. -/
abbrev Data (n k : ℕ) (I : Type) := I → Fin n → BitVec k

/-- The independent word inputs of a stage. -/
abbrev Tape (k r : ℕ) := Fin r → BitVec k

/-- Simulation and execution data for a stage. -/
structure Model (n k : ℕ) (I O : Type) where
  /-- Number of random words. -/
  r : ℕ
  /-- Number of gates including registers. -/
  g : ℕ
  /-- Register count. -/
  q : ℕ
  /-- Register stages to each output. -/
  d : ℕ
  /-- Output sharing values. -/
  run : Data n k I → Tape k r → Data n k O
  /-- Labels for extended probes. -/
  Lab : Type
  /-- Index whose incoming cones the probe can read. -/
  need : Lab → Fin n
  /-- Label for all outputs at an index. -/
  out : Fin n → Lab
  /-- Outputs preserve their incoming index. -/
  index : ∀ i, need (out i) = i
  /-- Additional stable signals of a label. -/
  view : Lab → Data n k I → Tape k r → Data n k I → Tape k r → Prop
  /-- Each tape input also has a label. -/
  raw : ∀ j, ∃ l, ∀ x a y b, view l x a y b → a j = b j

variable {n k m : ℕ} {I O : Type}

/-- Joint coupling of internal labels and all requested output indices. -/
def Model.Sim (M : Model n k I O) : Prop :=
  ∀ (P : Finset M.Lab) (A : Finset (Fin n)), P.card + A.card < n →
    ∃ B : Finset (Fin n), B.card ≤ P.card ∧ (∀ l ∈ P, M.need l ∈ A ∪ B) ∧
    ∀ x y : Data n k I, (∀ i j, j ∈ A ∪ B → x i j = y i j) →
      ∃ e : Equiv.Perm (Tape k M.r), ∀ a,
        (∀ l ∈ P, M.view l x a y (e a)) ∧ (∀ j ∈ A, M.view (M.out j) x a y (e a))

/-- Given the depth budget, data and tape pins and safe labels, return
the output pins at depth `d + M.d` with the specified resource increments. -/
def Model.Build (M : Model n k I O) :=
  ∀ {C : Context k} (p : Block C) (d : ℕ) (x : C.Run → Data n k I)
    (a : C.Run → Tape k M.r) (s : Fin n → Rel C),
    d + M.d ≤ C.limit →
    (∀ i j, Pin p (fun u => x u i j) d (s j)) →
    (∀ j, Pin p (fun u => a u j) 0 (fun u v => a u j = a v j)) →
    (∀ l, Safe C (fun u v => s (M.need l) u v ∧ M.view l (x u) (a u) (x v) (a v))) →
    Step p M.g M.q (fun b => ∀ i j, Pin b (fun u => M.run (x u) (a u) i j) (d + M.d)
      (fun u v => s j u v ∧ M.view (M.out j) (x u) (a u) (x v) (a v)))

/-- A stage with a proof of simulation and a gate implementation. -/
structure Stage (n k : ℕ) (I O : Type) extends Model n k I O where
  /-- Coupling for all admissible probe sets. -/
  sim : toModel.Sim
  /-- Gate implementation with cone and depth certificates. -/
  build : toModel.Build

namespace Stage

variable (F : Stage n k (Fin m) O)

/-- Port assignment for the standard layout. -/
def input (u : Data n k (Fin m) × Tape k F.r) (j : Fin (m*n + F.r)) : BitVec k :=
  match stdSrc m n F.r j with
  | .inl a => u.1 a.1 a.2
  | .inr q => u.2 q

/-- One top-level assignment can be observed at the indicated share index. -/
def localView (u v : Data n k (Fin m) × Tape k F.r) (j : Fin n) : Prop :=
  ∀ i, u.1 i j = v.1 i j

/-- Top-level labels include raw share inputs. -/
def ctx : Context k where
  Run := Data n k (Fin m) × Tape k F.r
  Lab := Fin n ⊕ F.Lab
  sees := Sum.elim (fun j u v => F.localView u v j)
    (fun l u v => F.localView u v (F.need l) ∧ F.view l u.1 u.2 v.1 v.2)
  N := m*n + F.r
  vec := F.input
  limit := F.d

/-- Empty program with every declared source available. -/
def start : Block F.ctx where
  g := 0
  prog := .empty
  bound := by rintro (i | j); exact Nat.zero_le _; exact j.elim0
  cover := by
    rintro (a | j)
    · change Fin (m*n + F.r) at a
      have h (l : F.ctx.Lab) (e : ∀ u v, F.ctx.sees l u v → F.input u a = F.input v a) :
          Safe F.ctx (cone F.ctx .empty (.input a)) := by
        refine ⟨l, fun u v he z hz => ?_⟩
        rw [Finset.mem_singleton.mp hz]
        exact e u v he
      cases hs : stdSrc m n F.r a with
      | inl ij =>
        apply h (.inl ij.2)
        intro u v he
        simp only [input, hs]
        exact he ij.1
      | inr j =>
        obtain ⟨l,hl⟩ := F.raw j
        apply h (.inr l)
        intro u v he
        simp only [input, hs]
        exact hl _ _ _ _ he.2
    · exact j.elim0

/-- Run the gate implementation at level zero. -/
def layout : Step F.start F.g F.q (fun b => ∀ i j,
    Pin b (fun u => F.run u.1 u.2 i j) (0 + F.d)
      (fun u v => F.localView u v j ∧ F.view (F.out j) u.1 u.2 v.1 v.2)) := by
  refine F.build F.start 0 (fun u => u.1) (fun u => u.2)
    (fun j u v => F.localView u v j) (Nat.zero_add F.d).le (fun i j => ?_)
    (fun j => ?_) (fun l => ⟨.inr l, fun _ _ h => h⟩)
  · let a : Fin (m*n+F.r) := Fin.castAdd F.r (finProdFinEquiv (i,j))
    exact (port (f := fun u : F.ctx.Run => u.1 i j) F.start a
      (by intro u; simp [ctx, input, a, stdSrc])).use (fun _ _ h => h i)
  · exact port F.start (Fin.natAdd (m*n) j) (by intro u; simp [ctx, input, stdSrc])

/-- One concrete circuit with explicit register operations. -/
def circuit : RegisterCircuit (regSignature (wordSignature k)) (Fin m) O n n :=
  MaskedCircuit.withRegs {
    inputCount := m*n+F.r
    randCount := F.r
    size := F.layout.next.g
    program := F.layout.next.prog
    src := stdSrc m n F.r
    out := fun i j => some (F.layout.result i j).w }

/-- All output wires exist and all declared inputs occur. -/
theorem valid : F.circuit.WellFormed ∧ F.circuit.Complete := by
  refine ⟨fun _ _ => rfl, ?_⟩
  change Function.Surjective (stdSrc m n F.r)
  rintro (ij | j)
  · exact ⟨Fin.castAdd F.r (finProdFinEquiv ij), by simp [stdSrc]⟩
  · exact ⟨Fin.natAdd (m*n) j, by simp [stdSrc]⟩

private theorem wire (u : F.ctx.Run) (w : Wire F.ctx.N F.layout.next.g) :
    (F.circuit.toGadget (regInterp (wordInterp k))).wire (some w) u.1 u.2 =
      F.layout.next.prog.trace (regInterp (wordInterp k)) (F.ctx.vec u) w := by
  have h : F.circuit.inputVec u.1 u.2 = F.ctx.vec u := by
    funext i
    change Fin (m*n+F.r) at i
    simp only [MaskedCircuit.inputVec, circuit, MaskedCircuit.withRegs, ctx, input]
    cases stdSrc m n F.r i <;> rfl
  exact congrArg (fun v => F.layout.next.prog.trace (regInterp (wordInterp k)) v w) h

/-- The program computes the specified shares for every input and tape. -/
theorem output (x : Data n k (Fin m)) (r : Tape k F.r) (i : O) :
    (F.circuit.toGadget (regInterp (wordInterp k))).output x r i = F.run x r i :=
  funext fun j => (F.wire (x,r) (F.layout.result i j).w).trans ((F.layout.result i j).val (x,r))

/-- Exact counts and depth for a nonempty output type, assuming zero
gates at zero shares. For positive share counts an output witnesses the depth. -/
theorem cost [Nonempty O] (h : n = 0 → F.g = 0) :
    F.circuit.size = F.g ∧ F.circuit.regCount = F.q ∧ F.circuit.randCount = F.r ∧
    F.circuit.depth regCost = if n = 0 then 0 else F.d := by
  have size : F.layout.next.g = F.g := F.layout.size.trans (Nat.zero_add _)
  refine ⟨size, F.layout.count.trans ?_, rfl, ?_⟩
  · have e : F.start.regs = 0 := by
      simp [Block.regs, start]
      ext i
      exact i.elim0
    rw [e, Nat.zero_add]
  change weightedDepth F.layout.next.prog regCost = _
  split
  · rename_i hn
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun i _ => ?_
    have := i.isLt
    have := size.trans (h hn)
    omega
  · rename_i hn
    refine le_antisymm (Finset.sup_le fun j _ => F.layout.next.bound (.gate j)) ?_
    obtain ⟨i⟩ := ‹Nonempty O›
    let z := F.layout.result i ⟨0,Nat.pos_of_ne_zero hn⟩
    have e := z.dep.trans (Nat.zero_add _)
    cases hw : z.w with
    | input a => rw [hw] at e; exact e.symm.le.trans (Nat.zero_le _)
    | gate j =>
      rw [hw] at e
      exact e.symm.le.trans (Finset.le_sup (f := gateDepths F.layout.next.prog regCost)
        (Finset.mem_univ j))

/-- For a finite output type, simulation covers the circuit's own
extension map and all requested output cones at every order. -/
theorem secure [Fintype O] (t : ℕ) :
    IsRobustPINI (F.circuit.toGadget (regInterp (wordInterp k))) F.circuit.glitchExt t := by
  classical
  apply IsRobustPINI.all_orders _ t
  intro P A ht
  by_cases hn : n = 0
  · refine ⟨∅, Nat.zero_le _, ?_⟩
    rw [show (fun _ : Fin m => A ∪ ∅) = fun _ => Finset.univ from
      funext fun _ => Finset.ext fun i => by have := i.isLt; omega]
    exact simulatable_univ _
  let W := Option (Wire F.ctx.N F.layout.next.g)
  let G := F.circuit.toGadget (regInterp (wordInterp k))
  have handles (w : W) : ∃ l : Fin n ⊕ F.Lab, ∀ u v, F.ctx.sees l u v →
      ∀ z ∈ F.circuit.glitchExt w, G.wire z u.1 u.2 = G.wire z v.1 v.2 := by
    cases w with
    | none =>
      refine ⟨.inl ⟨0, Nat.pos_of_ne_zero hn⟩, fun u v _ z hz => ?_⟩
      rw [Finset.mem_singleton.mp hz]
      rfl
    | some w =>
      obtain ⟨l,h⟩ := F.layout.next.cover w
      refine ⟨l, fun u v e z hz => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact (F.wire u a).trans ((h u v e a ha).trans (F.wire v a).symm)
  choose lab hl using handles
  let Q := P.image lab
  have hq : Q.card ≤ P.card := Finset.card_image_le
  have hc := Finset.card_toLeft_add_card_toRight (u := Q)
  have hu := Finset.card_union_le A Q.toLeft
  obtain ⟨B,hB,need,solve⟩ := F.sim Q.toRight (A ∪ Q.toLeft) (by omega)
  refine ⟨Q.toLeft ∪ B, (Finset.card_union_le _ _).trans (by omega), fun x y h => ?_⟩
  rw [← Finset.union_assoc] at h
  obtain ⟨e,he⟩ := solve x y h
  refine sameDist_of_equiv e fun r => funext fun z => Eq.symm ?_
  obtain ⟨w,hw,hz⟩ := Finset.mem_biUnion.mp z.2
  rcases Finset.mem_union.mp hw with hw | hw
  · refine hl w (x,r) (y,e r) ?_ z.1 hz
    have mem : lab w ∈ Q := Finset.mem_image_of_mem lab hw
    cases el : lab w with
    | inl j =>
      rw [el] at mem
      exact fun i => h i j (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_toLeft.mpr mem)))
    | inr l =>
      rw [el] at mem
      have hm := Finset.mem_toRight.mpr mem
      exact ⟨fun i => h i _ (need _ hm), (he r).1 l hm⟩
  · obtain ⟨⟨i,j⟩,hj,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hz
    have hj' := Finset.mem_union_left Q.toLeft (Finset.mem_product.mp hj).2
    change G.wire z.val x r = G.wire z.val y (e r)
    rw [← eq]
    exact (F.wire (x,r) v).trans (((F.layout.result i j).see (x,r) (y,e r)
      ⟨fun a => h a _ (Finset.mem_union_left _ hj'), (he r).2 j hj'⟩ v hv).trans
        (F.wire (y,e r) v).symm)

end Stage
end Masking.PINIMixed.Pipeline
