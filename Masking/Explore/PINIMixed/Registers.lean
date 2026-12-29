/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Robust
public import Masking.Complexity.Measures

/-!
# Certified programs for two shares with explicit registers

Each wire has a stable value and a register depth. A relation between runs specifies
when the whole glitch cone agrees. For each probe, a permutation of the tape establishes
that relation when one input share agrees. A combinational gate requires one common
relation for all arguments. A register starts a new cone with just its stable value.
-/

@[expose] public section

namespace Masking.PINIMixed

open Cslib.Circuits

/-- A word conversion with two shares and explicit register operations. -/
abbrev RegConversion (k : ℕ) :=
  RegisterCircuit (regSignature (wordSignature k)) (Fin 1) (Fin 1) 2 2

/-- Give each register unit cost and every combinational operation zero cost. -/
def regCost {k : ℕ} (op : RegOp (WordOp k)) : ℕ := if op.isReg then 1 else 0

/-- The largest number of `RegOp.reg` operations on a path to any gate.
`withRegs` makes the circuit's register marks agree with these operations. -/
def latency {k : ℕ} (c : RegConversion k) : ℕ := c.depth regCost

namespace Registered

variable {k r g q D d : ℕ}

/-- Input shares and the independent uniform tape for one run. -/
structure Run (k r : ℕ) where
  /-- First share. -/
  x : BitVec k
  /-- Second share. -/
  y : BitVec k
  /-- Random words. -/
  ρ : Fin r → BitVec k

/-- An expression for a stable value. -/
abbrev Val (k r : ℕ) := Run k r → BitVec k

/-- A sufficient condition for agreement of the stable signals in a cone. -/
abbrev Scope (k r : ℕ) := Run k r → Run k r → Prop

/-- Equality of one stable signal. -/
def same (f : Val k r) : Scope k r := fun u v => f u = f v

/-- One tape permutation couples the two observations if input share `j` agrees. -/
def Matches (S : Scope k r) (j : Fin 2) : Prop :=
  ∀ x y x' y' : BitVec k, (if j = 0 then x = x' else y = y') →
    ∃ e : Equiv.Perm (Fin r → BitVec k), ∀ ρ, S ⟨x,y,ρ⟩ ⟨x',y',e ρ⟩

/-- A condition that one share suffices to establish. -/
def Safe (S : Scope k r) : Prop := ∃ j, Matches S j

/-- The two input wires precede the random words. -/
def Run.vec (u : Run k r) : Fin (2 + r) → BitVec k := Fin.append ![u.x, u.y] u.ρ

/-- Programs over word operations and explicit registers. -/
abbrev Prog (k r g : ℕ) := Program (regSignature (wordSignature k)) (2 + r) g

/-- Equality of every stable signal in the specified glitch cone. -/
def agree (p : Prog k r g) (w : Wire (2 + r) g) : Scope k r :=
  fun u v => ∀ z ∈ glitchWire p (isRegGate p) w,
    p.trace (regInterp (wordInterp k)) u.vec z = p.trace (regInterp (wordInterp k)) v.vec z

/-- The depth of a wire, counting only register stages. -/
def level (p : Prog k r g) (w : Wire (2 + r) g) : ℕ :=
  p.trace (depthInterpretation regCost) (fun _ => 0) w

/-- A program with a certificate for each probe and a depth bound. -/
structure Block (k r g q D : ℕ) where
  /-- The straight-line program. -/
  prog : Prog k r g
  /-- The number of register gates. -/
  regs : (Finset.univ.filter fun i => isRegGate prog i = true).card = q
  /-- Bound for the number of register stages. -/
  limit : ∀ w, level prog w ≤ D
  /-- Every extended probe can be coupled. -/
  secure : ∀ w, Safe (agree prog w)

/-- A wire with a formula, an exact depth and a condition for cone agreement. -/
structure Pin (p : Block k r g q D) (f : Val k r) (d : ℕ) (S : Scope k r) where
  /-- Index of the wire. -/
  w : Wire (2 + r) g
  /-- Its value on each run. -/
  val : ∀ u, p.prog.trace (regInterp (wordInterp k)) u.vec w = f u
  /-- Exact register depth. -/
  dep : level p.prog w = d
  /-- Agreement of the whole cone. -/
  cone : ∀ u v, S u v → agree p.prog w u v

variable {p : Block k r g q D} {f f' : Val k r} {S T : Scope k r}

/-- Use a stronger condition to share a permutation with other arguments. -/
def Pin.see (a : Pin p f d S) (h : ∀ u v, T u v → S u v) : Pin p f d T :=
  { a with cone := fun u v e => a.cone u v (h u v e) }

/-- Rewrite a stable value, its depth and the condition on its cone. -/
def Pin.change {d' : ℕ} (a : Pin p f d S) (hf : ∀ u, f u = f' u) (hd : d = d')
    (h : ∀ u v, T u v → S u v) : Pin p f' d' T :=
  ⟨a.w, fun u => (a.val u).trans (hf u), a.dep.trans hd, fun u v e => a.cone u v (h u v e)⟩

/-- The empty program. All input wires are available for probing. -/
def start (k r D : ℕ) : Block k r 0 0 D where
  prog := .empty
  regs := by simp
  limit := by rintro (a | j); exact Nat.zero_le _; exact j.elim0
  secure := by
    rintro (i | j)
    · have h (j : Fin 2) (i : Fin (2 + r))
          (he : ∀ (x y x' y' : BitVec k) (ρ : Fin r → BitVec k),
            (if j = 0 then x = x' else y = y') →
            (Run.mk x y ρ).vec i = (Run.mk x' y' ρ).vec i) :
          Safe (agree (.empty : Prog k r 0) (.input i)) := by
        refine ⟨j, fun x y x' y' h => ⟨Equiv.refl _, fun ρ w hw => ?_⟩⟩
        rw [Finset.mem_singleton.mp hw]
        exact he x y x' y' ρ h
      refine Fin.addCases (fun j => h j _ ?_) (fun a => h 0 _ ?_) i
      · intro x y x' y' ρ he
        fin_cases j <;> simp_all only [Run.vec, Fin.append_left, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
      · intros
        simp [Run.vec]
    · exact j.elim0

/-- An input with a specified value. -/
def input (p : Block k r g q D) (i : Fin (2 + r)) (f : Val k r)
    (h : ∀ u, u.vec i = f u) : Pin p f 0 (same f) where
  w := .input i
  val := h
  dep := rfl
  cone u v he w hw := by
    rw [Finset.mem_singleton.mp hw]
    exact (h u).trans (he.trans (h v).symm)

/-- Input share 0. -/
def X (p : Block k r g q D) : Pin p Run.x 0 (same Run.x) :=
  input p (Fin.castAdd r (0 : Fin 2)) Run.x (by intro u; simp [Run.vec])

/-- Input share 1. -/
def Y (p : Block k r g q D) : Pin p Run.y 0 (same Run.y) :=
  input p (Fin.castAdd r (1 : Fin 2)) Run.y (by intro u; simp [Run.vec])

/-- A declared random input. -/
def R (p : Block k r g q D) (i : Fin r) : Pin p (fun u => u.ρ i) 0 (same fun u => u.ρ i) :=
  input p (Fin.natAdd 2 i) _ (by intro u; simp [Run.vec])

/-- Extending the program preserves the stable signals of old cones. -/
theorem liftAgree (p : Prog k r g) (l : Line (regSignature (wordSignature k)) (2+r) g)
    (w : Wire (2+r) g) (u v : Run k r) (h : agree p w u v) :
    agree (p.gate l) w.castSucc u v := by
  intro z hz
  rw [glitchWire_castSucc, show (fun i => isRegGate (p.gate l) i.castSucc) = isRegGate p by
    funext i; simp [isRegGate]] at hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
  exact h a ha

/-- Adding a gate preserves all previous wire certificates. -/
structure Step (p : Block k r g q D) (q' : ℕ) (f : Val k r) (d : ℕ) (S : Scope k r) where
  /-- Extended program. -/
  next : Block k r (g + 1) q' D
  /-- Result of the operation. -/
  last : Pin next f d S
  /-- Any previous wire remains available. -/
  keep : ∀ {v : Val k r} {e : ℕ} {T : Scope k r}, Pin p v e T → Pin next v e T

/-- Append a line with proofs of its formula, depth and cone. -/
def extend (l : Line (regSignature (wordSignature k)) (2+r) g)
    (hs : Safe S) (hd : d ≤ D)
    (hv : ∀ u, l.eval (regInterp (wordInterp k)) u.vec
      (p.prog.eval (regInterp (wordInterp k)) u.vec) = f u)
    (he : l.eval (depthInterpretation regCost) (fun _ => 0)
      (gateDepths p.prog regCost) = d)
    (hc : ∀ u v, S u v → agree (p.prog.gate l) (.gate (Fin.last _)) u v) :
    Step p (q + regCost l.op) f d S := by
  have depth : level (p.prog.gate l) (.gate (Fin.last _)) = d :=
    (Program.eval_gate_last ..).trans he
  have prev (w : Wire (2+r) g) : level (p.prog.gate l) w.castSucc = level p.prog w :=
    Program.trace_gate_castSucc ..
  let b : Block k r (g + 1) (q + regCost l.op) D := {
    prog := p.prog.gate l
    regs := by
      refine Eq.trans ?_ (congrArg (· + regCost l.op) p.regs)
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, regCost]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by simp [isRegGate]
      · simp [isRegGate]
    limit := Wire.lastCases (depth.le.trans hd) (fun w => (prev w).le.trans (p.limit w))
    secure := by
      intro w
      induction w using Wire.lastCases with
      | last =>
        obtain ⟨j,h⟩ := hs
        refine ⟨j, fun x y a b e => ?_⟩
        obtain ⟨E,hE⟩ := h x y a b e
        exact ⟨E, fun ρ => hc _ _ (hE ρ)⟩
      | castSucc w =>
        obtain ⟨j,h⟩ := p.secure w
        refine ⟨j, fun x y a b e => ?_⟩
        obtain ⟨E,hE⟩ := h x y a b e
        exact ⟨E, fun ρ => liftAgree p.prog l w _ _ (hE ρ)⟩ }
  exact ⟨b, ⟨.gate (Fin.last _), fun u => (Program.eval_gate_last ..).trans (hv u), depth, hc⟩,
    fun a => ⟨a.w.castSucc, fun u => (Program.trace_gate_castSucc ..).trans (a.val u),
      (prev a.w).trans a.dep, fun u v h => liftAgree _ l a.w u v (a.cone u v h)⟩⟩

/-- Agreement at every argument suffices for a combinational gate. -/
theorem comb (l : Line (regSignature (wordSignature k)) (2+r) g)
    (hl : l.op.isReg = false) (u v : Run k r)
    (h : ∀ i, agree p.prog (l.wires i) u v) :
    agree (p.prog.gate l) (.gate (Fin.last _)) u v := by
  intro w hw
  rw [glitchWire_gate, glitchCone_last] at hw
  simp only [show isRegGate (p.prog.gate l) (Fin.last _) = false by simp [isRegGate, hl],
    Bool.false_eq_true, ↓reduceIte] at hw
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hw
  refine liftAgree p.prog l (l.wires i) u v (h i) w ?_
  rw [glitchWire_castSucc]
  exact hi

/-- Use a binary word operation when the same coupling protects both arguments. -/
def binary {e : ℕ} (op : Bin) (hs : Safe S) (a : Pin p f d S) (b : Pin p f' e S) :
    Step p q (fun u => op.eval (f u) (f' u)) (max d e) S := by
  let l : Line (regSignature (wordSignature k)) (2+r) g :=
    ⟨.gate (op.toOp k), fun i => if i.val = 0 then a.w else b.w⟩
  refine extend l hs (max_le (a.dep ▸ p.limit a.w) (b.dep ▸ p.limit b.w)) ?_ ?_ ?_
  · intro u
    rw [← a.val u, ← b.val u]
    cases op <;> rfl
  · rw [← a.dep, ← b.dep, ← Nat.zero_max (level _ a.w)]
    cases op <;> rfl
  · intro u v h
    apply comb l rfl u v
    intro i
    dsimp only [l]
    split
    · exact a.cone u v h
    · exact b.cone u v h

/-- Shift left by one position inside the same cone. -/
def twice (hs : Safe S) (a : Pin p f d S) :
    Step p q (fun u => f u <<< 1) d S := by
  let l : Line (regSignature (wordSignature k)) (2+r) g :=
    ⟨.gate (.shl 1), fun _ => a.w⟩
  refine extend l hs (a.dep ▸ p.limit a.w) ?_ ?_
    (fun u v h => comb l rfl u v fun _ => a.cone u v h)
  · intro u
    rw [← a.val u]
    rfl
  · rw [← a.dep, ← Nat.zero_max (level _ a.w)]
    rfl

/-- Add a register. Its input remains a probe position. -/
def register (a : Pin p f d S) (hd : d + 1 ≤ D) :
    Step p (q + 1) f (d + 1) (same f) := by
  let l : Line (regSignature (wordSignature k)) (2+r) g := ⟨.reg, fun _ => a.w⟩
  have hs : Safe (same f) := by
    obtain ⟨j,h⟩ := p.secure a.w
    refine ⟨j, fun x y x' y' hj => ?_⟩
    obtain ⟨E,hE⟩ := h x y x' y' hj
    refine ⟨E, fun ρ => ?_⟩
    unfold same
    rw [← a.val, ← a.val]
    exact trace_eq_of_glitchWire _ _ _ _ _ _ (hE ρ)
  refine extend l hs hd (fun u => a.val u) ?_ ?_
  · rw [← a.dep, ← Nat.zero_max (level _ a.w)]
    rfl
  · intro u v h z hz
    rw [glitchWire_gate, glitchCone_of_isReg _ _ _ (by simp [isRegGate, l, RegOp.isReg])] at hz
    rw [Finset.mem_singleton.mp hz]
    have he (u : Run k r) : (p.prog.gate l).eval (regInterp (wordInterp k)) u.vec
        (Fin.last g) = f u := (Program.eval_gate_last ..).trans (a.val u)
    exact (he u).trans (h.trans (he v).symm)

/-- The conversion and both output certificates. The first output attains the depth bound. -/
structure Design (k r g q D : ℕ) (a b : Val k r) where
  /-- Program with certificates for all wires. -/
  block : Block k r g q D
  /-- Sufficient agreement for the first output. -/
  left : Scope k r
  /-- Sufficient agreement for the second output. -/
  right : Scope k r
  /-- Depth of the second output. -/
  depth : ℕ
  /-- First output wire. -/
  fst : Pin block a D left
  /-- Second output wire. -/
  snd : Pin block b depth right
  /-- The first output cone uses share 0. -/
  sim₀ : Matches left 0
  /-- The second output cone uses share 1. -/
  sim₁ : Matches right 1

namespace Design

variable {a b : Val k r} (s : Design k r g q D a b)

/-- The program as a library circuit. Register positions come from the operation symbols. -/
def circuit : RegConversion k :=
  MaskedCircuit.withRegs {
    inputCount := 2 + r
    size := g
    randCount := r
    src := Fin.append (fun i => .inl (0,i)) Sum.inr
    program := s.block.prog
    out := fun _ j => some (if j = 0 then s.fst.w else s.snd.w) }

/-- Both outputs are actual program wires. -/
theorem wellFormed : s.circuit.WellFormed := fun _ _ => rfl

/-- Each share and each random word has an input wire. -/
theorem complete : s.circuit.Complete := by
  rintro (⟨i,j⟩ | u)
  · exact ⟨Fin.castAdd r j, by simp [circuit, MaskedCircuit.withRegs, Subsingleton.elim i 0]⟩
  · exact ⟨Fin.natAdd 2 u, Fin.append_right (fun i : Fin 2 => Sum.inl ((0 : Fin 1),i))
      Sum.inr u⟩

/-- The number of explicit registers. -/
theorem regCount : s.circuit.regCount = q := s.block.regs

/-- The number of register stages on the longest path. -/
theorem latency_eq : latency s.circuit = D := by
  change weightedDepth s.block.prog regCost = D
  refine le_antisymm (Finset.sup_le (fun i _ => s.block.limit (.gate i))) ?_
  have h := s.fst.dep
  cases hw : s.fst.w with
  | input i => rw [hw] at h; exact h.symm.le.trans (Nat.zero_le _)
  | gate i =>
    rw [hw] at h
    exact h.symm.le.trans (Finset.le_sup (f := gateDepths s.block.prog regCost)
      (Finset.mem_univ i))

private theorem vector (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin r → BitVec k) :
    s.circuit.inputVec x ρ = (Run.mk (x 0 0) (x 0 1) ρ).vec := by
  funext i
  induction i using Fin.addCases with
  | left j => fin_cases j <;> simp [MaskedCircuit.inputVec, circuit, MaskedCircuit.withRegs, Run.vec]
  | right i => simp [MaskedCircuit.inputVec, circuit, MaskedCircuit.withRegs, Run.vec]

/-- The circuit has the specified two output values for each tape. -/
theorem output (x : Fin 1 → Fin 2 → BitVec k) (ρ : Fin r → BitVec k) :
    (s.circuit.toGadget (regInterp (wordInterp k))).output x ρ 0 =
      ![a ⟨x 0 0,x 0 1,ρ⟩, b ⟨x 0 0,x 0 1,ρ⟩] := by
  funext j
  change s.block.prog.trace _ (s.circuit.inputVec x ρ)
    (if j = 0 then s.fst.w else s.snd.w) = _
  rw [s.vector]
  fin_cases j
  · exact s.fst.val _
  · exact s.snd.val _

private theorem sim (w : Wire (2+r) g) (j : Fin 2)
    (h : Matches (agree s.block.prog w) j) :
    Simulatable ((s.circuit.toGadget (regInterp (wordInterp k))).obs
      (s.circuit.glitchExt (some w))) (fun _ => {j}) := by
  intro x x' hh
  obtain ⟨E,e⟩ := h (x 0 0) (x 0 1) (x' 0 0) (x' 0 1) (by
    have h' := hh 0 j (Finset.mem_singleton_self j)
    fin_cases j <;> exact h')
  refine sameDist_of_equiv E fun ρ => funext fun z => ?_
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp z.property
  simp only [Gadget.obs_apply, ← he, MaskedCircuit.toGadget_wire_some]
  let F := fun z => s.block.prog.trace (regInterp (wordInterp k)) z v
  exact (congrArg F (s.vector x' (E ρ))).trans
    ((e ρ v hv).symm.trans (congrArg F (s.vector x ρ)).symm)

/-- The certificates imply glitch-robust PINI. For two shares order one gives every order. -/
theorem secure (t : ℕ) :
    IsRobustPINI (s.circuit.toGadget (regInterp (wordInterp k))) s.circuit.glitchExt t := by
  apply IsRobustPINI.all_orders _ t
  apply isRobustPINI_one_iff.mpr
  constructor
  · rintro (_ | w)
    · refine ⟨∅, by simp, simulatable_of_pointwise fun x x' _ ρ => funext fun z => ?_⟩
      have hz : z.val = none := Finset.mem_singleton.mp z.property
      simp only [Gadget.obs_apply, hz, MaskedCircuit.toGadget_wire_none]
    · obtain ⟨j,hj⟩ := s.block.secure w
      exact ⟨{j}, by simp, s.sim w j hj⟩
  · intro j
    have h (i : Fin 2) (w : Wire (2+r) g) (S : Scope k r) (hs : Matches S i)
        (hc : ∀ u v, S u v → agree s.block.prog w u v) :
        Matches (agree s.block.prog w) i := by
      intro x y x' y' e
      obtain ⟨E,hE⟩ := hs x y x' y' e
      exact ⟨E, fun ρ => hc _ _ (hE ρ)⟩
    rw [Gadget.outWiresAt, Gadget.outWires, show (Finset.univ : Finset (Fin 1)) = {0} by decide,
      Finset.singleton_product_singleton, Finset.image_singleton, Finset.singleton_biUnion]
    fin_cases j
    · exact s.sim _ 0 (h _ _ _ s.sim₀ s.fst.cone)
    · exact s.sim _ 1 (h _ _ _ s.sim₁ s.snd.cone)

end Design

end Registered
end Masking.PINIMixed
