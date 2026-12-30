/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINIModQ.RailSums

/-!
# A shared selector for two masked sums

The first two multiplexers use the same control wires. They return
opposite choices. The third multiplexer selects the correct orientation.
-/

@[expose] public section

namespace Masking.PINIModQ.Rail

variable {k : ℕ} {p : Code k} {D : Input k → BitVec k} {A B : Data k}

/-- Broadcast control wire. -/
def ctrl (D : Input k → BitVec k) : Value k := fun x r => signMask (flag D x r)

/-- A positive arm has an input-independent distribution. -/
theorem on_free (D : Input k → BitVec k) (A : Data k) :
    Free fun x r => ctrl D x r &&& hide A x r := by
  simp only [ctrl,signMask_eq]
  exact (joint D A).comp fun z => (if z.1 then BitVec.allOnes k else 0) &&& z.2

/-- A negative arm has an input-independent distribution. -/
theorem off_free (D : Input k → BitVec k) (A : Data k) :
    Free fun x r => (~~~ctrl D x r) &&& hide A x r := by
  simp only [ctrl,signMask_eq]
  exact (joint D A).comp fun z => (~~~(if z.1 then BitVec.allOnes k else 0)) &&& z.2

/-- Emit two conjunctions and their XOR. -/
def select (u : Pin p (ctrl D)) (v : Pin p (fun x r => ~~~ctrl D x r))
    (a : Pin p (hide A)) (b : Pin p (hide B)) : Step p 3 (hide (pick D A B)) := by
  let c := band u a (on_free D A)
  let d := band (c.keep v) (c.keep b) (off_free D B)
  have h : Free fun x r => (ctrl D x r &&& hide A x r) ^^^
      ((~~~ctrl D x r) &&& hide B x r) := by
    simp only [ctrl,mux]
    exact hidden _
  let e := bxor (d.keep c.out) d.out h
  let z := (c.thenDo d).thenDo e
  exact ⟨z.next,z.out.change (mux D A B),z.keep,z.size⟩

/-- Swap the two payloads under the masked sign and use the mask bit
to restore the desired orientation. -/
def choose (u : Pin p (flag D)) (v : Pin p (flag (fun _ => 0)))
    (a : Pin p (hide A)) (b : Pin p (hide B)) :
    Step p 15 (hide (fun x t => if (D x).msb then A x t else B x t)) := by
  let s := spread u
  let i := inv s.out
  let h := s.thenDo i
  let yes : Pin h.next (ctrl D) := i.keep s.out
  let no : Pin h.next (fun x r => ~~~ctrl D x r) := i.out
  let x := select yes no (h.keep a) (h.keep b)
  let y := select (x.keep yes) (x.keep no) (x.keep (h.keep b)) (x.keep (h.keep a))
  let z := (h.thenDo x).thenDo y
  let t := spread (z.keep v)
  let j := inv t.out
  let m := t.thenDo j
  let w := select (D := fun _ => 0) (j.keep t.out) j.out
    (m.keep y.out) (m.keep (y.keep x.out))
  let f := (z.thenDo m).thenDo w
  exact ⟨f.next,f.out.change (by rw [pick_twice]; intros; rfl),f.keep,f.size⟩

/-- Remove the control bit of a masked word. -/
def trim (cap : Pin p (fun _ _ => ~~~(BitVec.twoPow k (k-1)))) (w : Pin p (flag D)) :
    Step p 1 (hide (fun x _ => D x)) :=
  band w cap (hidden (fun x _ => D x))

/-- The full conditional subtraction before `hide` removes the high bit. -/
def payload (k q : ℕ) : Data k := fun x _ => conditionalSub q (total x)

/-- The final mask hides zero. -/
def pad (k : ℕ) : Data k := fun _ _ => 0

/-- Both result pins and the total program size. -/
structure Pair (k q n : ℕ) where
  /-- The whole program. -/
  code : Code k
  /-- The masked reduced sum. -/
  first : Pin code (hide (payload k q))
  /-- The low part of the common mask. -/
  last : Pin code (hide (pad k))
  /-- Exact gate count. -/
  gates : code.n = n

/-- Use one constant and three conjunctions to separate the data bits.
The control and selection logic costs fifteen further gates. -/
def finish (q : ℕ) (a : Pin p (flag total)) (b : Pin p (flag (diff q)))
    (v : Pin p (flag (fun _ => 0))) : Pair k q (p.n + 19) := by
  let c := constant p (~~~(BitVec.twoPow k (k-1)))
  let x := trim c.out (c.keep a)
  let y := trim (x.keep c.out) (x.keep (c.keep b))
  let w := y.keep (x.keep c.out)
  let z := (c.thenDo x).thenDo y
  let d := choose (z.keep b) (z.keep v) (y.keep x.out) y.out
  let m := trim (d.keep w) (d.keep (z.keep v))
  exact ⟨m.next,m.keep d.out,m.out,((z.thenDo d).thenDo m).size⟩

/-- The two conversion calls use the same random port. -/
def program (k q : ℕ) : Pair k q
    ((goubinA2BOneRand k).size + (2+(goubinA2BOneRand k).size) + 19) := by
  let b := biasShare k q
  let p := b.thenDo (second b.out)
  let out := finish q (p.keep (sumPin k)) p.out (p.keep (maskPin k))
  exact ⟨out.code,out.first,out.last,out.gates.trans (congrArg (· + 19) p.size)⟩

end Masking.PINIModQ.Rail
