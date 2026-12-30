/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIConv.UnitPair

/-!
# Heights of stable signals in the interval compiler

Evaluate each register as a direct wire. A step keeps the earlier
heights and preserves a bound on all wires of the program.
-/

@[expose] public section

namespace Masking.PINIConv.Heights

open Cslib.Circuits PINIMixed PINIMixed.Pipeline

variable {k d e g q a b u : ℕ} {C : Context k} {p p' : Block C}
  {f f' : C.Run → BitVec k} {S T : Rel C} {F G : Block C → Type}

/-- Height of a pin after register erasure. -/
def ht (x : Pin p f d S) :=
  p.prog.trace (regInterp (depthInterpretation (fun _ => 1))) (fun _ => 0) x.w

/-- Bound every wire of the prefix. -/
def Bound (p : Block C) (u : ℕ) :=
  ∀ w, p.prog.trace (regInterp (depthInterpretation (fun _ => 1))) (fun _ => 0) w ≤ u

/-- The map on pins keeps their heights. -/
def Same (l : Lift p p') :=
  ∀ {f d S} (x : Pin p f d S), ht (l x) = ht x

/-- A step leaves a common bound valid. -/
structure Track (z : Step p g q F) (u : ℕ) : Prop where
  /-- The transport map keeps the old heights. -/
  old : Same z.keep
  /-- The extended program respects the bound. -/
  bound : Bound p u → Bound z.next u

/-- Compose the two lifts and the bounds. -/
theorem Track.follow {x : Step p g q F} {y : Step x.next a b G} (h : Track x u)
    (i : Track y u) : Track (x.follow y) u :=
  ⟨fun z => (i.old _).trans (h.old z),i.bound ∘ h.bound⟩

/-- A change to the result leaves the program intact. -/
theorem Track.give {x : Step p g q F} (h : Track x u) (y : G x.next) :
    Track (x.give y) u := ⟨h.old,h.bound⟩

/-- A change to the cost annotations leaves the program intact. -/
theorem Track.cost {x : Step p g q F} (h : Track x u) (hg : g = a) (hq : q = b) :
    Track (x.cost hg hq) u := ⟨h.old,h.bound⟩

/-- Reuse the current program. -/
theorem stay_ok (p : Block C) (x : F p) : Track (stay p x) u :=
  ⟨fun _ => rfl,id⟩

/-- A change to the label does not affect the wire. -/
theorem use_ht (x : Pin p f d S) (h : ∀ u v, T u v → S u v) : ht (x.use h) = ht x := rfl

/-- A change to the register count or word formula does not affect the wire. -/
theorem cast_ht (x : Pin p f d S) (h : ∀ u, f u = f' u) (hd : d = e) :
    ht (x.cast h hd) = ht x := rfl

private theorem line (l : Line (regSignature (wordSignature k)) C.N p.g) (hs : Safe C S)
    (hd : d ≤ C.limit)
    (hv : ∀ u, l.eval (regInterp (wordInterp k)) (C.vec u)
      (p.prog.eval (regInterp (wordInterp k)) (C.vec u)) = f u)
    (he : l.eval (depthInterpretation regCost) (fun _ => 0) (gateDepths p.prog regCost) = d)
    (hc : ∀ u v, S u v → cone C (p.prog.gate l) (.gate (Fin.last _)) u v)
    (h : ht (addLine (p := p) l hs hd hv he hc).result ≤ u) :
    Track (addLine (p := p) l hs hd hv he hc) u := by
  refine ⟨fun x => Program.trace_gate_castSucc ..,fun b => ?_⟩
  exact Wire.lastCases h (fun w => (Program.trace_gate_castSucc ..).le.trans (b w))

/-- A register aliases its input. -/
theorem reg_ht (x : Pin p f d S) (h : d+1 ≤ C.limit) : ht (reg x h).result = ht x :=
  Program.eval_gate_last ..

/-- A binary gate adds one to the maximum height. -/
theorem binary_ht (op : Bin) (s : Safe C S) (x : Pin p f d S) (y : Pin p f' e S) :
    ht (binary op s x y).result = max (ht x) (ht y) + 1 := by
  unfold binary ht
  simp only [addLine]
  rw [show (p.prog.gate _).trace _ _ (.gate (Fin.last _)) = _ from Program.eval_gate_last ..]
  have eq : max 0 (ht x) = ht x := Nat.zero_max _
  cases op <;> exact congrArg (fun z => max z (ht y)+1) eq

/-- A complement adds a unit. -/
theorem inv_ht (s : Safe C S) (x : Pin p f d S) : ht (inv s x).result = ht x + 1 :=
  (Program.eval_gate_last ..).trans (congrArg (· + 1) (Nat.zero_max _))

/-- A shift adds a unit. -/
theorem shl_ht (i : ℕ) (s : Safe C S) (x : Pin p f d S) : ht (shl i s x).result = ht x + 1 :=
  (Program.eval_gate_last ..).trans (congrArg (· + 1) (Nat.zero_max _))

/-- Bound a register. -/
theorem reg_ok (x : Pin p f d S) (h : d+1 ≤ C.limit) (hx : ht x ≤ u) : Track (reg x h) u := by
  have v := (reg_ht x h).le.trans hx
  unfold reg at v ⊢
  exact line _ _ _ _ _ _ v

/-- Bound a binary operation. -/
theorem binary_ok (op : Bin) (s : Safe C S) (x : Pin p f d S) (y : Pin p f' e S)
    (h : max (ht x) (ht y)+1 ≤ u) : Track (binary op s x y) u := by
  have v := (binary_ht op s x y).le.trans h
  unfold binary at v ⊢
  exact line _ _ _ _ _ _ v

/-- Bound a complement. -/
theorem inv_ok (s : Safe C S) (x : Pin p f d S) (h : ht x+1 ≤ u) : Track (inv s x) u := by
  have v := (inv_ht s x).le.trans h
  unfold inv at v ⊢
  exact line _ _ _ _ _ _ v

/-- Bound a shift. -/
theorem shl_ok (i : ℕ) (s : Safe C S) (x : Pin p f d S) (h : ht x+1 ≤ u) :
    Track (shl i s x) u := by
  have v := (shl_ht i s x).le.trans h
  unfold shl at v ⊢
  exact line _ _ _ _ _ _ v

end Masking.PINIConv.Heights
