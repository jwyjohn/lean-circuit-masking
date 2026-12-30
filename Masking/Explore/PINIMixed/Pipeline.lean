/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIMixed.Registers
public import Masking.Robust.HPC2
public import Masking.Gadgets.Mult

/-!
# Register programs with certified probes

A context fixes the inputs of the entire program. Each label gives a condition
on two runs. Each wire has a label that implies equality on its glitch cone.
Appending a gate preserves all previous wire certificates. Registers change
the condition to equality of the stored word.
-/

@[expose] public section

namespace Masking.PINIMixed.Pipeline

open Cslib.Circuits

/-- The runs, input ports, depth bound and available probe labels. -/
structure Context (k : ℕ) where
  /-- An assignment of shares and tape words. -/
  Run : Type
  /-- Labels for internal observations. -/
  Lab : Type
  /-- Condition that suffices for each label. -/
  sees : Lab → Run → Run → Prop
  /-- Input port count. -/
  N : ℕ
  /-- Value at each input port. -/
  vec : Run → Fin N → BitVec k
  /-- Bound on the depth of every gate. -/
  limit : ℕ

variable {k : ℕ} {C : Context k}

/-- A condition on two executions. -/
abbrev Rel (C : Context k) := C.Run → C.Run → Prop

/-- One label suffices to establish this condition. -/
def Safe (C : Context k) (S : Rel C) : Prop := ∃ l, ∀ u v, C.sees l u v → S u v

/-- A weaker condition needs the same label. -/
theorem Safe.weaken {S T : Rel C} (h : Safe C S) (f : ∀ u v, S u v → T u v) : Safe C T :=
  h.imp fun _ e u v a => f u v (e u v a)

/-- Stable equality throughout a combinational cone. -/
def cone (C : Context k) {g : ℕ} (p : Program (regSignature (wordSignature k)) C.N g)
    (w : Wire C.N g) : Rel C := fun u v => ∀ z ∈ glitchWire p (isRegGate p) w,
  p.trace (regInterp (wordInterp k)) (C.vec u) z = p.trace (regInterp (wordInterp k)) (C.vec v) z

/-- A program prefix with a certificate at every wire. -/
structure Block (C : Context k) where
  /-- Number of gates so far. -/
  g : ℕ
  /-- Program in dependency order. -/
  prog : Program (regSignature (wordSignature k)) C.N g
  /-- No path exceeds the stated limit. -/
  bound : ∀ w, prog.trace (depthInterpretation regCost) (fun _ => 0) w ≤ C.limit
  /-- Coverage includes every input. -/
  cover : ∀ w, Safe C (cone C prog w)

/-- Count the actual register operations. -/
def Block.regs (p : Block C) : ℕ :=
  (Finset.univ.filter fun i => isRegGate p.prog i = true).card

/-- A wire with a known stable value, depth and sufficient probe condition. -/
structure Pin (p : Block C) (f : C.Run → BitVec k) (d : ℕ) (S : Rel C) where
  /-- Wire in the program. -/
  w : Wire C.N p.g
  /-- Formula for the stable word. -/
  val : ∀ u, p.prog.trace (regInterp (wordInterp k)) (C.vec u) w = f u
  /-- Exact number of register stages. -/
  dep : p.prog.trace (depthInterpretation regCost) (fun _ => 0) w = d
  /-- The condition covers all stable words in this cone. -/
  see : ∀ u v, S u v → cone C p.prog w u v

variable {p : Block C} {f f' : C.Run → BitVec k} {d e g q a b : ℕ} {S T : Rel C}

/-- Strengthen the condition at a port. -/
def Pin.use (x : Pin p f d S) (h : ∀ u v, T u v → S u v) : Pin p f d T :=
  { x with see := fun u v he => x.see u v (h u v he) }

/-- Replace the formula and the level by equal ones. -/
def Pin.cast (x : Pin p f d S) (h : ∀ u, f u = f' u) (hd : d = e) : Pin p f' e S :=
  ⟨x.w, fun u => (x.val u).trans (h u), x.dep.trans hd, x.see⟩

/-- Equality on the cone determines the stable word. -/
theorem Pin.same (x : Pin p f d S) (u v : C.Run) (h : S u v) : f u = f v :=
  (x.val u).symm.trans ((trace_eq_of_glitchWire _ _ _ _ _ _ (x.see u v h)).trans (x.val v))

/-- An input at a known position. -/
def port (p : Block C) (j : Fin C.N) (h : ∀ u, C.vec u j = f u) :
    Pin p f 0 (fun u v => f u = f v) :=
  ⟨.input j, h, rfl, fun u v he z hz => by
    rw [Finset.mem_singleton.mp hz]
    exact (h u).trans (he.trans (h v).symm)⟩

/-- Transport each pin certificate to another block with the same context. -/
abbrev Lift (p p' : Block C) :=
  ∀ {f : C.Run → BitVec k} {d : ℕ} {S : Rel C}, Pin p f d S → Pin p' f d S

/-- A block with a result, transport of every previous pin certificate
and exact increments for gates and registers. -/
structure Step (p : Block C) (g q : ℕ) (F : Block C → Type) where
  /-- Block containing the result. -/
  next : Block C
  /-- Result in the new block. -/
  result : F next
  /-- Transport of all old certificates. -/
  keep : Lift p next
  /-- Gate increment. -/
  size : next.g = p.g + g
  /-- Register increment. -/
  count : next.regs = p.regs + q

variable {F G : Block C → Type}

/-- Return an existing collection of wires. -/
def stay (p : Block C) (x : F p) : Step p 0 0 F := ⟨p, x, fun x => x, rfl, rfl⟩

/-- Retain the earlier certificates and add the two increments. -/
def Step.follow (x : Step p g q F) (y : Step x.next a b G) : Step p (g+a) (q+b) G :=
  ⟨y.next, y.result, fun z => y.keep (x.keep z), by rw [y.size, x.size, Nat.add_assoc],
    by rw [y.count, x.count, Nat.add_assoc]⟩

/-- Select a different result in the extended prefix. -/
def Step.give (x : Step p g q F) (y : G x.next) : Step p g q G :=
  ⟨x.next, y, x.keep, x.size, x.count⟩

/-- Use equivalent cost expressions. -/
def Step.cost (x : Step p g q F) (hg : g = a) (hq : q = b) : Step p a b F :=
  ⟨x.next, x.result, x.keep, by rw [x.size, hg], by rw [x.count, hq]⟩

/-- Emit one wire for each index, with the same cost at each index. -/
def tabulate {m : ℕ} {f : Fin m → C.Run → BitVec k} {s : Fin m → Rel C}
    (p : Block C) (g q d : ℕ)
    (row : ∀ (p' : Block C), Lift p p' → ∀ i, Step p' g q (fun b => Pin b (f i) d (s i))) :
    Step p (m*g) (m*q) (fun b => ∀ i, Pin b (f i) d (s i)) := by
  induction m generalizing p with
  | zero =>
    exact (stay (F := fun b => ∀ i, Pin b (f i) d (s i)) p fun i => i.elim0).cost
      (Nat.zero_mul _).symm (Nat.zero_mul _).symm
  | succ m ih =>
    let a := row p (fun x => x) 0
    let t := ih (f := fun i => f i.succ) (s := fun i => s i.succ) a.next
      (fun p' keep i => row p' (fun x => keep (a.keep x)) i.succ)
    let r : ∀ i, Pin t.next (f i) d (s i) := Fin.cases (t.keep a.result) t.result
    exact ((a.follow t).give (G := fun b => ∀ i, Pin b (f i) d (s i)) r).cost
      (by rw [Nat.succ_mul, Nat.add_comm]) (by rw [Nat.succ_mul, Nat.add_comm])

/-- Appending a gate preserves agreement on each old cone. -/
theorem old (p : Block C) (l : Line (regSignature (wordSignature k)) C.N p.g)
    (w : Wire C.N p.g) (u v : C.Run) (h : cone C p.prog w u v) :
    cone C (p.prog.gate l) w.castSucc u v := by
  intro z hz
  rw [glitchWire_castSucc, show (fun i => isRegGate (p.prog.gate l) i.castSucc) =
    isRegGate p.prog by funext i; simp [isRegGate]] at hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
  exact h a ha

/-- Extend a prefix by a line with a proof for the new probe. -/
def addLine (l : Line (regSignature (wordSignature k)) C.N p.g) (hs : Safe C S)
    (hd : d ≤ C.limit)
    (hv : ∀ u, l.eval (regInterp (wordInterp k)) (C.vec u)
      (p.prog.eval (regInterp (wordInterp k)) (C.vec u)) = f u)
    (he : l.eval (depthInterpretation regCost) (fun _ => 0) (gateDepths p.prog regCost) = d)
    (hc : ∀ u v, S u v → cone C (p.prog.gate l) (.gate (Fin.last _)) u v) :
    Step p 1 (regCost l.op) (fun b => Pin b f d S) := by
  have depth : (p.prog.gate l).trace (depthInterpretation regCost) (fun _ => 0)
      (.gate (Fin.last _)) = d := (Program.eval_gate_last ..).trans he
  let b : Block C := {
    g := p.g + 1
    prog := p.prog.gate l
    bound := Wire.lastCases (depth.le.trans hd)
      (fun w => (Program.trace_gate_castSucc ..).le.trans (p.bound w))
    cover := Wire.lastCases (hs.weaken hc) (fun w => (p.cover w).weaken (old p l w)) }
  refine ⟨b, ⟨.gate (Fin.last _), fun u => (Program.eval_gate_last ..).trans (hv u), depth, hc⟩,
    fun x => ⟨x.w.castSucc, fun u => (Program.trace_gate_castSucc ..).trans (x.val u),
      (Program.trace_gate_castSucc ..).trans x.dep, fun u v h => old p l _ u v (x.see u v h)⟩,
    rfl, ?_⟩
  simp only [Block.regs, b, Finset.card_filter, Fin.sum_univ_castSucc, regCost]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by simp [isRegGate]
  · simp [isRegGate]

/-- Combinational gates join the cones of their arguments. -/
theorem comb (l : Line (regSignature (wordSignature k)) C.N p.g)
    (hl : l.op.isReg = false) (u v : C.Run)
    (h : ∀ i, cone C p.prog (l.wires i) u v) :
    cone C (p.prog.gate l) (.gate (Fin.last _)) u v := by
  intro w hw
  rw [glitchWire_gate, glitchCone_last] at hw
  simp only [show isRegGate (p.prog.gate l) (Fin.last _) = false by simp [isRegGate, hl],
    Bool.false_eq_true, ↓reduceIte] at hw
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hw
  refine old p l (l.wires i) u v (h i) w ?_
  rw [glitchWire_castSucc]
  exact hi

/-- A binary gate uses a common condition for both cones. -/
def binary (op : Bin) (hs : Safe C S) (x : Pin p f d S) (y : Pin p f' e S) :
    Step p 1 0 (fun b => Pin b (fun u => op.eval (f u) (f' u)) (max d e) S) := by
  let l : Line (regSignature (wordSignature k)) C.N p.g :=
    ⟨.gate (op.toOp k), fun i => if i.val = 0 then x.w else y.w⟩
  refine addLine (p := p) l hs (max_le (x.dep ▸ p.bound x.w) (y.dep ▸ p.bound y.w)) ?_ ?_ ?_
  · intro u
    rw [← x.val u, ← y.val u]
    cases op <;> rfl
  · rw [← x.dep, ← y.dep, ← Nat.zero_max (p.prog.trace _ _ x.w)]
    cases op <;> rfl
  · intro u v h
    apply comb (p := p) l rfl u v
    intro i
    dsimp only [l]
    split
    · exact x.see u v h
    · exact y.see u v h

/-- A complement preserves the cone. -/
def inv (hs : Safe C S) (x : Pin p f d S) :
    Step p 1 0 (fun b => Pin b (fun u => ~~~(f u)) d S) := by
  let l : Line (regSignature (wordSignature k)) C.N p.g := ⟨.gate .not, fun _ => x.w⟩
  refine addLine (p := p) l hs (x.dep ▸ p.bound x.w) ?_ ?_
    (fun u v h => comb (p := p) l rfl u v fun _ => x.see u v h)
  · intro u
    rw [← x.val u]
    rfl
  · rw [← x.dep, ← Nat.zero_max (p.prog.trace _ _ x.w)]
    rfl

/-- A constant left shift preserves the cone. -/
def shl (m : ℕ) (hs : Safe C S) (x : Pin p f d S) :
    Step p 1 0 (fun b => Pin b (fun u => f u <<< m) d S) := by
  let l : Line (regSignature (wordSignature k)) C.N p.g := ⟨.gate (.shl m), fun _ => x.w⟩
  refine addLine (p := p) l hs (x.dep ▸ p.bound x.w) ?_ ?_
    (fun u v h => comb (p := p) l rfl u v fun _ => x.see u v h)
  · intro u
    rw [← x.val u]
    rfl
  · rw [← x.dep, ← Nat.zero_max (p.prog.trace _ _ x.w)]
    rfl

/-- A register starts a new cone. Its input is still a probe position. -/
def reg (x : Pin p f d S) (hd : d + 1 ≤ C.limit) :
    Step p 1 1 (fun b => Pin b f (d+1) (fun u v => f u = f v)) := by
  let l : Line (regSignature (wordSignature k)) C.N p.g := ⟨.reg, fun _ => x.w⟩
  have hs : Safe C (fun u v => f u = f v) := (p.cover x.w).weaken fun u v h =>
    (x.val u).symm.trans ((trace_eq_of_glitchWire _ _ _ _ _ _ h).trans (x.val v))
  refine addLine (p := p) l hs hd (fun u => x.val u) ?_ ?_
  · rw [← x.dep, ← Nat.zero_max (p.prog.trace _ _ x.w)]
    rfl
  · intro u v h z hz
    rw [glitchWire_gate, glitchCone_of_isReg _ _ _ (by simp [isRegGate, l, RegOp.isReg])] at hz
    rw [Finset.mem_singleton.mp hz]
    have hv (u : C.Run) : (p.prog.gate l).eval (regInterp (wordInterp k)) (C.vec u)
        (Fin.last p.g) = f u := (Program.eval_gate_last ..).trans (x.val u)
    exact (hv u).trans (h.trans (hv v).symm)

end Masking.PINIMixed.Pipeline
