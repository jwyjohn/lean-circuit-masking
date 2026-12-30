/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.Rail
public import Masking.Explore.PINIConv.Seq

/-!
# Single probes on a program with a shared random port

Attach the one-probe simulation to each program wire. A line needs a
simulation only for its own result. Both calls to the word conversion
can therefore share the same random input.
-/

@[expose] public section

namespace Masking.PINIModQ.Rail
open BCZ PINIConv Cslib.Circuits

variable {k a b : ℕ} {f g : Value k}

/-- The input vector in the library's standard order. -/
def vec (x : Input k) (r : Words 1 k) : Fin 3 → BitVec k := (goubinA2BOneRand k).inputVec x r

/-- At most one input share simulates the wire. -/
def Single (v : Value k) : Prop :=
  ∃ S : Fin 1 → Finset (Fin 2), (∀ i, (S i).card ≤ 1) ∧ Simulatable v S

/-- Input independence suffices for a single probe. -/
theorem single (h : Free f) : Single f := ⟨_,by simp,h⟩

/-- A program with a simulation for every wire. -/
structure Code (k : ℕ) where
  /-- Number of gates. -/
  n : ℕ
  /-- Two shares and one random input. -/
  prog : Program (wordSignature k) 3 n
  /-- All probes including input probes. -/
  safe : ∀ w, Single fun x r => prog.trace (wordInterp k) (vec x r) w

/-- A wire with its value on each input and tape. -/
structure Pin (p : Code k) (v : Value k) where
  /-- The program wire. -/
  w : Wire 3 p.n
  /-- Its value in the trace. -/
  val : ∀ x r, p.prog.trace (wordInterp k) (vec x r) w = v x r

variable {p : Code k}

/-- Change the expression on a pin. -/
def Pin.change (v : Pin p f) (h : ∀ x r, f x r = g x r) : Pin p g :=
  ⟨v.w,fun x r => (v.val x r).trans (h x r)⟩

/-- A pin inherits the simulation of its wire. -/
theorem Pin.single (v : Pin p f) : Single f := by
  have h := p.safe v.w
  simpa only [v.val] using h

/-- A program extension with one distinguished result. -/
structure Step (p : Code k) (a : ℕ) (f : Value k) where
  /-- The extended program. -/
  next : Code k
  /-- The new result. -/
  out : Pin next f
  /-- A pin for each previously certified value in the extended program. -/
  keep : ∀ {v : Value k}, Pin p v → Pin next v
  /-- Gate count. -/
  size : next.n = p.n + a

/-- Concatenate two extensions. -/
def Step.thenDo (u : Step p a f) (v : Step u.next b g) : Step p (a+b) g :=
  ⟨v.next,v.out,fun w => v.keep (u.keep w),by rw [v.size,u.size,add_assoc]⟩

/-- Append a gate whose output has a one-probe simulation. -/
def gate (p : Code k) (l : Line (wordSignature k) 3 p.n)
    (h : ∀ x r, l.eval (wordInterp k) (vec x r) (p.prog.eval (wordInterp k) (vec x r)) = f x r)
    (hs : Single f) : Step p 1 f := by
  have hv (x : Input k) (r : Words 1 k) :
      (p.prog.gate l).trace (wordInterp k) (vec x r) (.gate (Fin.last _)) = f x r :=
    (Program.eval_gate_last ..).trans (h x r)
  let q : Code k := ⟨_,p.prog.gate l,by
    intro w
    cases w using Wire.lastCases
    · simpa only [hv] using hs
    · simp only [Program.trace_gate_castSucc]
      apply p.safe⟩
  exact ⟨q,⟨.gate (Fin.last _),hv⟩,fun u => ⟨u.w.castSucc,fun x r =>
    (Program.trace_gate_castSucc ..).trans (u.val x r)⟩,rfl⟩

/-- Compute the conjunction when the result is input independent. -/
def band (u : Pin p f) (v : Pin p g) (h : Free fun x r => f x r &&& g x r) :
    Step p 1 (fun x r => f x r &&& g x r) :=
  gate p ⟨.and,![u.w,v.w]⟩ (by intro x r; rw [← u.val x r, ← v.val x r]; rfl) (single h)

/-- Compute the XOR when the result is input independent. -/
def bxor (u : Pin p f) (v : Pin p g) (h : Free fun x r => f x r ^^^ g x r) :
    Step p 1 (fun x r => f x r ^^^ g x r) :=
  gate p ⟨.xor,![u.w,v.w]⟩ (by intro x r; rw [← u.val x r, ← v.val x r]; rfl) (single h)

/-- Any unary function of one pin inherits its simulation. -/
theorem post (u : Pin p f) (φ : BitVec k → BitVec k) : Single (fun x r => φ (f x r)) := by
  obtain ⟨S,h,s⟩ := u.single
  exact ⟨S,h,s.comp φ⟩

/-- Spread the most significant bit across the word. -/
def spread (u : Pin p f) : Step p 2 (fun x r => signMask (f x r)) := by
  let s := gate p ⟨.shr (k-1),![u.w]⟩ (by intro x r; rw [← u.val x r]; rfl)
    (post u (· >>> (k-1)))
  exact s.thenDo (gate s.next ⟨.neg,![s.out.w]⟩
    (by intro x r; rw [← s.out.val x r]; rfl) (post s.out (fun w => -w)))

/-- A bitwise complement. -/
def inv (u : Pin p f) : Step p 1 (fun x r => ~~~f x r) :=
  gate p ⟨.not,![u.w]⟩ (by intro x r; rw [← u.val x r]; rfl) (post u (~~~·))

/-- A public constant. -/
def constant (p : Code k) (c : BitVec k) : Step p 1 (fun _ _ => c) :=
  gate p ⟨.const c,![]⟩ (fun _ _ => rfl) (single (fun _ _ _ => SameDist.refl _))

end Masking.PINIModQ.Rail
