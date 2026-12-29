/-
Copyright (c) 2026 Jwy John. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Masking.Explore.PINILimits.Packing
public import Masking.Explore.PINILimits.Overflow

/-!
# Masked products for the four-bit cycle

Products use bits in position three. The multiplexer adds a product
to a masked accumulator. Every intermediate is a function of the
local input and one translated mask.
-/

@[expose] public section

namespace Masking.PINILimits.Overflow

open Layers Packing

/-- A word with only its top bit available. -/
abbrev H := {w : BitVec 4 // w = 0 ∨ w = 8}

/-- One bit at position three. -/
def bit (a : Bool) : H := if a then ⟨8,.inr rfl⟩ else ⟨0,.inl rfl⟩

/-- Exclusive disjunction of two top bits. -/
def plus (a b : H) : H :=
  ⟨a.val ^^^ b.val, (show ∀ x y : BitVec 4, x = 0 ∨ x = 8 → y = 0 ∨ y = 8 →
    x ^^^ y = 0 ∨ x ^^^ y = 8 by decide) _ _ a.property b.property⟩

/-- Conjunction of two top bits. -/
def times (a b : H) : H :=
  ⟨a.val &&& b.val, (show ∀ x y : BitVec 4, x = 0 ∨ x = 8 → y = 0 ∨ y = 8 →
    x &&& y = 0 ∨ x &&& y = 8 by decide) _ _ a.property b.property⟩

/-- Multiplexer step in the circuit. -/
def mux (r a b : H) : H :=
  ⟨((r.val ^^^ b.val) &&& a.val) ^^^ (r.val &&& ~~~a.val), by
    rw [show ∀ x y z : BitVec 4, ((x ^^^ z) &&& y) ^^^ (x &&& ~~~y) =
      x ^^^ (y &&& z) by decide +kernel]
    exact (plus r (times a b)).property⟩

/-- The multiplexer adds its product by XOR. -/
theorem mux_eq (r a b : H) : mux r a b = plus r (times a b) := by
  apply Subtype.ext
  exact (show ∀ x y z : BitVec 4, ((x ^^^ z) &&& y) ^^^ (x &&& ~~~y) =
    x ^^^ (y &&& z) by decide +kernel) _ _ _

/-- Each position uses one bit or the XOR of both bits. -/
def mask (i : Fin 3) (s : BitVec 2) : Bool :=
  ![s.getLsbD 0,s.getLsbD 1,s.getLsbD 0 ^^ s.getLsbD 1] i

/-- Distinct positions give independent masks. -/
theorem independent : Independent mask := by
  have h : ∀ i j : Fin 3, i ≠ j → ∀ a b : Bool, ∃ q : BitVec 2, ∀ r,
      mask i (r ^^^ q) = (mask i r ^^ a) ∧ mask j (r ^^^ q) = (mask j r ^^ b) := by
    decide +kernel
  intro i j hij a b
  obtain ⟨q,hq⟩ := h i j hij a b
  exact ⟨Function.Involutive.toPerm (fun r => r ^^^ q)
    (fun r => (show ∀ s t : BitVec 2, s ^^^ t ^^^ t = s by decide) r q),hq⟩

/-- A cell may see the local value X and a projection Y of its neighbour. -/
structure Obs (X Y : Type) where
  /-- Observed word. -/
  val : X → Y → H → BitVec 4
  /-- A translation accounts for the other position. -/
  law : ∃ (d : X → Y → H) (g : X → H → BitVec 4),
    ∀ x y r, val x y r = g x (plus r (d x y))

/-- A masked accumulator has one free top bit. -/
structure Acc (X Y : Type) where
  /-- Circuit value. -/
  val : X → Y → H → H
  /-- The value differs from the mask by a fixed bit at each input. -/
  law : ∃ d : X → Y → H, ∀ x y r, val x y r = plus r (d x y)

variable {X Y : Type}

private theorem translated (d : H) (r : Bool) :
    plus (bit r) d = bit (r ^^ (d.val == 8)) := by
  apply Subtype.ext
  rcases d with ⟨d,hd⟩
  rcases hd with rfl | rfl <;> cases r <;> rfl

/-- A value at the local index. -/
def own (g : X → BitVec 4) : Obs X Y :=
  ⟨fun x _ _ => g x,fun _ _ => bit false,fun x _ => g x,fun _ _ _ => rfl⟩

/-- Start with the mask. -/
def start : Acc X Y :=
  ⟨fun _ _ r => r,fun _ _ => bit false,fun _ _ r => by
    apply Subtype.ext
    change r.val = r.val ^^^ 0
    simp⟩

/-- Update an accumulator by a fixed correction. -/
def Acc.add (a : Acc X Y) (b : X → Y → H) : Acc X Y :=
  ⟨fun x y r => plus (a.val x y r) (b x y),by
    obtain ⟨d,h⟩ := a.law
    refine ⟨fun x y => plus (d x y) (b x y),fun x y r => ?_⟩
    rw [h]
    exact Subtype.ext (BitVec.xor_assoc _ _ _)⟩

/-- Add the product of a local bit and another bit. -/
def Acc.prod (a : Acc X Y) (b : X → H) (c : Y → H) : Acc X Y :=
  ⟨fun x y r => mux (a.val x y r) (b x) (c y),by
    obtain ⟨d,h⟩ := (a.add (fun x y => times (b x) (c y))).law
    exact ⟨d,fun x y r => (mux_eq _ _ _).trans (h x y r)⟩⟩

/-- A local function of the accumulator is an allowed observation. -/
def Acc.obs (a : Acc X Y) (g : X → H → BitVec 4) : Obs X Y :=
  ⟨fun x y r => g x (a.val x y r),by
    obtain ⟨d,h⟩ := a.law
    exact ⟨d,g,fun x y r => congrArg (g x) (h x y r)⟩⟩

/-- The five observed gates of a masked product. -/
def Acc.steps (a : Acc X Y) (b : X → H) (c : Y → H) : List (Obs X Y) :=
  let u := a.add (fun _ y => c y)
  [u.obs (fun _ v => v.val),u.obs (fun x v => v.val &&& (b x).val),
   own (fun x => ~~~(b x).val),a.obs (fun x v => v.val &&& ~~~(b x).val),
   (a.prod b c).obs (fun _ v => v.val)]

/-- Instantiate the observed function with the mask at one index. -/
def Obs.wire (a : Obs X Y) (p : X → Y) (i : Fin 3) (x : Fin 3 → X) (r : BitVec 2) :=
  a.val (x i) (p (x (i+1))) (bit (mask i r))

/-- Each observation has the single-cell property. -/
theorem Obs.cell (a : Obs X Y) (p : X → Y) (i : Fin 3) : Cell mask i (a.wire p i) := by
  obtain ⟨d,g,hg⟩ := a.law
  refine ⟨fun x y => (d x (p y)).val == 8,fun x t => g x (bit t),fun x r => ?_⟩
  rw [wire,hg,translated]

/-- Pass a new bit to the next layer. -/
def Acc.share (a : Acc X X) (i : Fin 3) (x : Fin 3 → X) (t : BitVec 2) :=
  a.val (x i) (x (i+1)) (bit (mask i t))

/-- Each correction is fresh at its own position. -/
theorem Acc.fresh (a : Acc X X) (i : Fin 3) : Fresh mask i (a.share i) := by
  obtain ⟨d,h⟩ := a.law
  refine ⟨fun x y => (d x y).val == 8,bit,fun x r => ?_⟩
  rw [share,h,translated]

end Masking.PINILimits.Overflow
